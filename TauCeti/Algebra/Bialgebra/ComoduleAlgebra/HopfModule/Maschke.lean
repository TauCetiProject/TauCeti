/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.Integral

/-!
# Maschke's theorem for relative Hopf modules

Let `H` be a commutative Hopf algebra over `R` and `A` a commutative `H`-comodule algebra, so that
the affine group scheme `G = Spec H` acts on `X = Spec A`. Let `φ : H → R` be an invariant integral
with `φ 1 = 1`; it exists when `G` is linearly reductive over a field. This file averages an
`A`-linear map `f : N → P` between relative Hopf modules to an equivariant `A`-linear map

  `n ↦ ∑ φ (f(n₀)₁ * S n₁) • f(n₀)₀`.

So a surjection of `G`-equivariant quasi-coherent modules on `X` which splits as a map of modules
has an equivariant splitting. In particular, over a linearly reductive group an equivariant vector
bundle is a direct summand of each equivariant module that maps onto it. With the surjections from
the modules `A ⊗ V`, for a representation `V` of `G`, this is the generation of equivariant vector
bundles by representations in characteristic zero.

The averaging operator is built from one map. The coaction `P → P ⊗ H` of a comodule is a morphism
to the cofree comodule on `P`, and the integral gives a retraction of it,
`p ⊗ h ↦ ∑ φ (p₁ * S h) • p₀`. For `A = R` this is the statement that every comodule is relatively
injective.

## Main definitions

* `TauCeti.Comodule.integralRetraction`: the retraction `P ⊗ H → P` of the coaction.
* `TauCeti.IsRelativeHopfModule.average`: the average of an `A`-linear map.

## Main results

* `TauCeti.Comodule.integralRetraction_coact`: it is a retraction up to the factor `φ 1`.
* `TauCeti.Comodule.coact_integralRetraction`: it is a morphism from the cofree comodule.
* `TauCeti.IsRelativeHopfModule.coact_average`: the average is equivariant.
* `TauCeti.IsRelativeHopfModule.exists_equivariant_section`: **Maschke's theorem**; an equivariant
  map with an `A`-linear section has an equivariant `A`-linear section.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_equivariant_section_of_projective`: over a linearly
  reductive group, every equivariant surjection onto an equivariant module which is projective over
  `A` has an equivariant `A`-linear section.

## References

* Y. Doi, *Algebras with total integrals*, Comm. Algebra **13** (1985), 2137–2159.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.5.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.5](https://arxiv.org/abs/2102.13459)
-/

public section

open Coalgebra HopfAlgebra
open scoped TensorProduct

universe u v

namespace TauCeti

namespace Comodule

variable {R H P Q : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid P] [Module R P] [Comodule R H P]
  [AddCommMonoid Q] [Module R Q] [Comodule R H Q] {φ : H →ₗ[R] R}

variable (P φ) in
/-- The map `p ⊗ h ↦ ∑ φ (p₁ * S h) • p₀` from the cofree comodule `P ⊗ H` to `P`. -/
noncomputable def integralRetraction : P ⊗[R] H →ₗ[R] P :=
  TensorProduct.rid R P ∘ₗ (φ ∘ₗ LinearMap.mul' R H).lTensor P ∘ₗ
    (TensorProduct.assoc R P H H).toLinearMap ∘ₗ TensorProduct.map coact (antipode R)

theorem integralRetraction_tmul (p : P) (h : H) :
    integralRetraction P φ (p ⊗ₜ h) =
      TensorProduct.rid R P
        ((φ ∘ₗ LinearMap.mulRight R (antipode R h)).lTensor P (coact (R := R) (C := H) p)) := by
  simp only [integralRetraction, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap]
  induction coact (R := R) (C := H) p with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul p x => simp

/-- The map `TauCeti.Comodule.integralRetraction` is natural for morphisms of comodules. -/
theorem integralRetraction_rTensor {g : P →ₗ[R] Q}
    (hg : ∀ p, coact (R := R) (C := H) (g p) = g.rTensor H (coact p)) (x : P ⊗[R] H) :
    integralRetraction Q φ (g.rTensor H x) = g (integralRetraction P φ x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p h =>
    rw [LinearMap.rTensor_tmul, integralRetraction_tmul, integralRetraction_tmul, hg]
    induction coact (R := R) (C := H) p with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p x => simp

/-- The composite of the coaction and `TauCeti.Comodule.integralRetraction` is the multiplication by
`φ 1`. So the second map is a retraction of the coaction when `φ 1 = 1`. -/
@[simp]
theorem integralRetraction_coact (p : P) :
    integralRetraction P φ (coact (R := R) (C := H) p) = φ 1 • p := by
  trans TensorProduct.rid R P ((φ ∘ₗ LinearMap.mul' R H).lTensor P
    (((antipode R).lTensor H).lTensor P (comul.lTensor P (coact (R := R) (C := H) p))))
  · rw [← coassoc_apply]
    induction coact (R := R) (C := H) p with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p x =>
      rw [LinearMap.rTensor_tmul, integralRetraction_tmul]
      induction coact (R := R) (C := H) p with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul p y => simp
  · trans φ 1 • TensorProduct.rid R P (counit.lTensor P (coact (R := R) (C := H) p))
    · induction coact (R := R) (C := H) p with
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]
      | tmul p x =>
        simp [mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, mul_smul,
          smul_comm (φ 1)]
    · rw [lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]

/-- Strong invariance of the integral, with the antipode on the other factor. -/
private theorem rid_lTensor_comul (hφ : φ.IsLeftInvariantIntegral) (x : H) {h : H} {ι : Type*}
    (r : Coalgebra.Repr R h ι) :
    TensorProduct.rid R H ((φ ∘ₗ LinearMap.mulRight R (antipode R h)).lTensor H (comul x)) =
      ∑ i ∈ r.index, φ (x * antipode R (r.left i)) • r.right i := by
  have hs := hφ.strong_invariance (ℛ R x) (b := antipode R h)
    { index := r.index
      left := fun i ↦ antipode R (r.right i)
      right := fun i ↦ antipode R (r.left i)
      eq := by rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← r.eq]; simp }
  rw [← (ℛ R x).eq]
  simpa [mul_comm] using hs

/-- For a left invariant integral, `TauCeti.Comodule.integralRetraction` is a morphism from the
cofree comodule on `P`, whose coaction is `p ⊗ h ↦ (p ⊗ h₁) ⊗ h₂`. -/
theorem coact_integralRetraction (hφ : φ.IsLeftInvariantIntegral) (x : P ⊗[R] H) :
    coact (R := R) (C := H) (integralRetraction P φ x) =
      (integralRetraction P φ).rTensor H
        ((TensorProduct.assoc R P H H).symm (comul.lTensor P x)) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p h =>
    let r := ℛ R h
    trans ((TensorProduct.rid R H).toLinearMap ∘ₗ
      (φ ∘ₗ LinearMap.mulRight R (antipode R h)).lTensor H).lTensor P
        (comul.lTensor P (coact (R := R) (C := H) p))
    · rw [integralRetraction_tmul, ← coassoc_apply]
      induction coact (R := R) (C := H) p with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul p x =>
        rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
        induction coact (R := R) (C := H) p with
        | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, smul_add, hy, hz]
        | tmul p y => simp [TensorProduct.tmul_smul]
    · rw [LinearMap.lTensor_tmul, ← r.eq]
      simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, integralRetraction_tmul]
      induction coact (R := R) (C := H) p with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
      | tmul p x =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, rid_lTensor_comul hφ x r, TensorProduct.tmul_sum]
        simp [TensorProduct.smul_tmul]

end Comodule

namespace IsRelativeHopfModule

open Comodule

variable {R H A N P Q : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] [Comodule R H P]
  [AddCommMonoid Q] [Module R Q] [Module A Q] [IsScalarTower R A Q] [Comodule R H Q]
  {φ : H →ₗ[R] R}

variable (R H A N) in
/-- The action `(a ⊗ h) • (n ⊗ h') = a • n ⊗ h h'` of `A ⊗[R] H` on `N ⊗[R] H`. -/
private noncomputable abbrev act : A ⊗[R] H →ₗ[R] N ⊗[R] H →ₗ[R] N ⊗[R] H :=
  TensorProduct.map₂ (Algebra.lsmul R R N).toLinearMap (LinearMap.mul R H)

private theorem coact_smul_eq_act [IsRelativeHopfModule R H A N] (a : A) (n : N) :
    coact (R := R) (C := H) (a • n) =
      act R H A N (coact (R := R) (C := H) a) (coact (R := R) (C := H) n) := by
  rw [coact_smul, Comodule.tensorCoact_tmul]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
  | tmul a h =>
    induction coact (R := R) (C := H) n with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul n h' => simp

/-- The retraction of the coaction is linear over `A`, which acts on `P ⊗ H` through the coaction
of `A`. -/
private theorem integralRetraction_act [IsRelativeHopfModule R H A P] (a : A) (x : P ⊗[R] H) :
    integralRetraction P φ (act R H A P (coact (R := R) (C := H) a) x) =
      a • integralRetraction P φ x := by
  induction x with
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul p h =>
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (coact (R := R) (C := H) p)
    have key (z : A ⊗[R] H) : integralRetraction P φ (act R H A P z (p ⊗ₜ h)) =
        ∑ i ∈ s, integralRetraction A (φ ∘ₗ LinearMap.mulRight R (i.2 * antipode R h)) z • i.1 := by
      induction z with
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
      | tmul b x =>
        rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, integralRetraction_tmul]
        simp only [AlgHom.toLinearMap_apply, Algebra.lsmul_coe, LinearMap.mul_apply',
          coact_smul_eq_act, hs, integralRetraction_tmul, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        induction coact (R := R) (C := H) b with
        | add y z hy hz => simp only [map_add, LinearMap.add_apply, add_smul, hy, hz]
        | tmul b y =>
          simp [antipode_mul_distrib, mul_assoc, mul_left_comm, mul_comm]
    rw [key, integralRetraction_tmul, hs]
    simp only [integralRetraction_coact, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_comm a]

variable (φ) in
/-- The **average** `n ↦ ∑ φ (f(n₀)₁ * S n₁) • f(n₀)₀` of an `A`-linear map `f : N → P` between
relative Hopf modules. -/
noncomputable def average [IsRelativeHopfModule R H A N] [IsRelativeHopfModule R H A P]
    (f : N →ₗ[A] P) : N →ₗ[A] P where
  toFun n := integralRetraction P φ ((f.restrictScalars R).rTensor H (coact n))
  map_add' x y := by simp only [map_add]
  map_smul' a n := by
    rw [RingHom.id_apply, ← integralRetraction_act, coact_smul_eq_act]
    congr 1
    induction coact (R := R) (C := H) a with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a h =>
      induction coact (R := R) (C := H) n with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul n h' => simp

section Average

variable [IsRelativeHopfModule R H A N] [IsRelativeHopfModule R H A P]
  [IsRelativeHopfModule R H A Q]

theorem average_apply (f : N →ₗ[A] P) (n : N) :
    average φ f n =
      integralRetraction P φ ((f.restrictScalars R).rTensor H (coact (R := R) (C := H) n)) :=
  (rfl)

/-- **The average of an `A`-linear map is equivariant.** -/
theorem coact_average (hφ : φ.IsLeftInvariantIntegral) (f : N →ₗ[A] P) (n : N) :
    coact (R := R) (C := H) (average φ f n) =
      ((average φ f).restrictScalars R).rTensor H (coact n) := by
  have h (z : N ⊗[R] H) : (TensorProduct.assoc R P H H).symm
      (comul.lTensor P ((f.restrictScalars R).rTensor H z)) =
        ((f.restrictScalars R).rTensor H).rTensor H
          ((TensorProduct.assoc R N H H).symm (comul.lTensor N z)) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n h =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      induction comul (R := R) h with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul x y => simp
  rw [average_apply, coact_integralRetraction hφ, h, Comodule.coassoc_symm_apply]
  induction coact (R := R) (C := H) n with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n h => simp [average_apply]

/-- Averaging does not change an equivariant map when `φ 1 = 1`. -/
theorem average_eq_self (h1 : φ 1 = 1) {f : N →ₗ[A] P}
    (hf : ∀ n, coact (R := R) (C := H) (f n) = (f.restrictScalars R).rTensor H (coact n)) :
    average φ f = f :=
  LinearMap.ext fun n ↦ by rw [average_apply, ← hf, integralRetraction_coact, h1, one_smul]

/-- Averaging commutes with the composition with an equivariant map. -/
theorem average_comp {g : P →ₗ[A] Q}
    (hg : ∀ p, coact (R := R) (C := H) (g p) = (g.restrictScalars R).rTensor H (coact p))
    (f : N →ₗ[A] P) : average φ (g ∘ₗ f) = g ∘ₗ average φ f :=
  LinearMap.ext fun n ↦ by
    rw [average_apply, LinearMap.restrictScalars_comp, LinearMap.rTensor_comp_apply,
      integralRetraction_rTensor hg, LinearMap.comp_apply, average_apply,
      LinearMap.restrictScalars_apply]

/-- **Maschke's theorem for relative Hopf modules.** Let `H` have a left invariant integral `φ` with
`φ 1 = 1`. An equivariant `A`-linear map which has an `A`-linear section has an equivariant
`A`-linear section. -/
theorem exists_equivariant_section (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1) {g : P →ₗ[A] N}
    (hg : ∀ p, coact (R := R) (C := H) (g p) = (g.restrictScalars R).rTensor H (coact p))
    {s : N →ₗ[A] P} (hs : g ∘ₗ s = .id) :
    ∃ t : N →ₗ[A] P, g ∘ₗ t = .id ∧
      ∀ n, coact (R := R) (C := H) (t n) = (t.restrictScalars R).rTensor H (coact n) := by
  refine ⟨average φ s, ?_, coact_average hφ s⟩
  rw [← average_comp hg, hs]
  exact average_eq_self h1 fun n ↦ by simp

end Average

end IsRelativeHopfModule

/-- Over a linearly reductive group, every equivariant surjection onto an equivariant module which
is projective over `A` has an equivariant `A`-linear section. -/
theorem Coalgebra.IsLinearlyReductive.exists_equivariant_section_of_projective
    {k : Type u} {H : Type v} {A N P : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : IsLinearlyReductive.{u, v, u} k H) [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
    [IsRelativeHopfModule k H A N] [Module.Projective A N]
    [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P] [Comodule k H P]
    [IsRelativeHopfModule k H A P] {g : P →ₗ[A] N}
    (hg : ∀ p, Comodule.coact (R := k) (C := H) (g p) =
      (g.restrictScalars k).rTensor H (Comodule.coact p)) (hsurj : Function.Surjective g) :
    ∃ t : N →ₗ[A] P, g ∘ₗ t = .id ∧ ∀ n, Comodule.coact (R := k) (C := H) (t n) =
      (t.restrictScalars k).rTensor H (Comodule.coact n) :=
  have ⟨_, hs⟩ := Module.projective_lifting_property g .id hsurj
  have h := hH.sSup_simpleCoefficientSubmodules_eq_top
  IsRelativeHopfModule.exists_equivariant_section (isLeftInvariantIntegral_sweedlerIntegral h)
    (sweedlerIntegral_one h) hg hs

end TauCeti
