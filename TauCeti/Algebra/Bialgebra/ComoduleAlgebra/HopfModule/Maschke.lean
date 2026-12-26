/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Free.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Integral
public import TauCeti.Algebra.HopfAlgebra.Integral.Sweedler

/-!
# Maschke's theorem for relative Hopf modules

Let `H` be a commutative Hopf algebra over `R` and let `A` be an `H`-comodule algebra. Let
`φ : H → R` be a left invariant integral with `φ 1 = 1`. This file averages an `A`-linear map
`f : N → P` between relative Hopf modules to an equivariant `A`-linear map

  `n ↦ ∑ φ (f(n₀)₁ * S n₁) • f(n₀)₀`.

An equivariant map with an `A`-linear right inverse has an equivariant `A`-linear right inverse, and
the same holds for left inverses.
The averaging operator is the composite of the coaction of `N`, the map `f ⊗ H` and the retraction
`TauCeti.Comodule.integralRetraction` of the coaction of `P`.

Suppose that `R` is a commutative ring and that `A` is commutative. Then the affine group scheme
`G = Spec H` acts on `X = Spec A`, and relative Hopf modules are `G`-equivariant quasi-coherent
modules on `X`. If `G` is linearly reductive over a field, `φ` exists, and an equivariant vector
bundle is a direct summand of each equivariant module that maps onto it. In particular, it is a
retract of `A ⊗[R] V`, the bundle that a finite-dimensional representation `V` of `G` induces.

## Main definitions

* `LinearMap.hopfAverage`: the average of an `A`-linear map.

## Main results

* `TauCeti.IsRelativeHopfModule.integralRetraction_tensorSMul`: the retraction of the coaction is
  linear over `A`.
* `TauCeti.IsRelativeHopfModule.coact_hopfAverage`: the average is equivariant.
* `TauCeti.IsRelativeHopfModule.exists_equivariant_rightInverse`: **Maschke's theorem**; an
  equivariant map with an `A`-linear right inverse has an equivariant `A`-linear right inverse.
* `TauCeti.IsRelativeHopfModule.exists_equivariant_leftInverse`: the same for left inverses.
* `TauCeti.IsRelativeHopfModule.exists_equivariant_rightInverse_of_surjective`: with a normalized
  left invariant integral, an equivariant surjection onto an `A`-projective module splits.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_equivariant_rightInverse_of_surjective`: over a
  linearly reductive group, every equivariant surjection onto an equivariant module that is
  projective over `A` has an equivariant `A`-linear right inverse.
* `TauCeti.IsRelativeHopfModule.exists_finite_subcomodule_equivariant_rightInverse_freeHomEquiv`:
  if `H` is projective over `R` and has a normalized left invariant integral, a finitely generated
  projective relative Hopf module is an equivariant retract of `A ⊗[R] V`, where `V` is a
  subcomodule that is finitely generated over `R`. The version with the suffix `_of_exists_mem` is
  for a flat `H` and a module in which each element lies in such a subcomodule.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_finite_subcomodule_equivariant_rightInverse`: the
  same over a linearly reductive group.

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

namespace IsRelativeHopfModule

open Comodule

variable {R H A N P Q : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] [Comodule R H P]
  [AddCommMonoid Q] [Module R Q] [Module A Q] [IsScalarTower R A Q] [Comodule R H Q]
  {φ : H →ₗ[R] R}

/-- The retraction of the coaction is linear over `A`, which acts on `P ⊗ H` through the coaction
of `A`. -/
theorem integralRetraction_tensorSMul [IsRelativeHopfModule R H A P] (a : A) (x : P ⊗[R] H) :
    integralRetraction P φ (tensorSMul R H A P (coact (R := R) (C := H) a) x) =
      a • integralRetraction P φ x := by
  induction x with
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul p h =>
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (coact (R := R) (C := H) p)
    have key (z : A ⊗[R] H) : integralRetraction P φ (tensorSMul R H A P z (p ⊗ₜ h)) =
        ∑ i ∈ s, integralRetraction A (φ ∘ₗ LinearMap.mulRight R (i.2 * antipode R h)) z • i.1 := by
      induction z with
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
      | tmul b x =>
        rw [tensorSMul_tmul_tmul, integralRetraction_tmul, coactComponent_apply]
        simp only [coact_smul_eq_tensorSMul, hs, integralRetraction_tmul, coactComponent_apply,
          map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        induction coact (R := R) (C := H) b with
        | add y z hy hz => simp only [map_add, LinearMap.add_apply, add_smul, hy, hz]
        | tmul b y =>
          simp [antipode_mul_distrib, mul_assoc, mul_left_comm, mul_comm]
    rw [key, integralRetraction_tmul, coactComponent_apply, hs]
    simp only [integralRetraction_coact, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_comm a]

/-- The **average** `n ↦ ∑ φ (f(n₀)₁ * S n₁) • f(n₀)₀` of an `A`-linear map `f : N → P` between
relative Hopf modules. -/
noncomputable def _root_.LinearMap.hopfAverage [IsRelativeHopfModule R H A N]
    [IsRelativeHopfModule R H A P] (f : N →ₗ[A] P) (φ : H →ₗ[R] R) : N →ₗ[A] P where
  toFun n := integralRetraction P φ ((f.restrictScalars R).rTensor H (coact n))
  map_add' x y := by simp only [map_add]
  map_smul' a n := by
    rw [RingHom.id_apply, ← integralRetraction_tensorSMul, coact_smul_eq_tensorSMul]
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

theorem _root_.LinearMap.hopfAverage_apply (f : N →ₗ[A] P) (φ : H →ₗ[R] R) (n : N) :
    f.hopfAverage φ n =
      integralRetraction P φ ((f.restrictScalars R).rTensor H (coact (R := R) (C := H) n)) :=
  (rfl)

/-- The underlying linear map of the average factors through the cofree lift. -/
theorem _root_.LinearMap.hopfAverage_restrictScalars (f : N →ₗ[A] P) (φ : H →ₗ[R] R) :
    (f.hopfAverage φ).restrictScalars R =
      integralRetraction P φ ∘ₗ (f.restrictScalars R).rTensor H ∘ₗ
        coact (R := R) (C := H) (M := N) := by
  ext n
  exact LinearMap.hopfAverage_apply f φ n

/-- **The average of an `A`-linear map is equivariant.** -/
theorem coact_hopfAverage (hφ : φ.IsLeftInvariantIntegral) (f : N →ₗ[A] P) (n : N) :
    coact (R := R) (C := H) (f.hopfAverage φ n) =
      ((f.hopfAverage φ).restrictScalars R).rTensor H (coact n) := by
  let := Comodule.cofree R H P
  let F := Hom.cofreeLift (C := H) (f.restrictScalars R)
  rw [LinearMap.hopfAverage_apply, coact_integralRetraction hφ,
    LinearMap.hopfAverage_restrictScalars]
  have hF := F.map_coact_apply n
  dsimp only [F] at hF
  rw [Hom.cofreeLift_apply, Comodule.cofree_coact, ← Comodule.cofreeCoact_def,
    Hom.cofreeLift_toLinearMap] at hF
  refine (congrArg ((integralRetraction P φ).rTensor H) hF.symm).trans ?_
  exact (LinearMap.rTensor_comp_apply H (integralRetraction P φ)
    ((f.restrictScalars R).rTensor H ∘ₗ coact (R := R) (C := H) (M := N)) (coact n)).symm

/-- Averaging does not change an equivariant map when `φ 1 = 1`. -/
theorem hopfAverage_eq_self (h1 : φ 1 = 1) {f : N →ₗ[A] P}
    (hf : ∀ n, coact (R := R) (C := H) (f n) = (f.restrictScalars R).rTensor H (coact n)) :
    f.hopfAverage φ = f :=
  LinearMap.ext fun n ↦ by
    rw [LinearMap.hopfAverage_apply, ← hf, integralRetraction_coact, h1, one_smul]

/-- Averaging commutes with the composition with an equivariant map. -/
theorem hopfAverage_comp {g : P →ₗ[A] Q}
    (hg : ∀ p, coact (R := R) (C := H) (g p) = (g.restrictScalars R).rTensor H (coact p))
    (f : N →ₗ[A] P) : (g ∘ₗ f).hopfAverage φ = g ∘ₗ f.hopfAverage φ :=
  LinearMap.ext fun n ↦ by
    rw [LinearMap.hopfAverage_apply, LinearMap.restrictScalars_comp, LinearMap.rTensor_comp_apply,
      integralRetraction_rTensor hg, LinearMap.comp_apply, LinearMap.hopfAverage_apply,
      LinearMap.restrictScalars_apply]

/-- Averaging commutes with the precomposition with an equivariant map. -/
theorem _root_.LinearMap.hopfAverage_comp_right (f : P →ₗ[A] Q) {g : N →ₗ[A] P}
    (hg : ∀ n, coact (R := R) (C := H) (g n) = (g.restrictScalars R).rTensor H (coact n)) :
    (f ∘ₗ g).hopfAverage φ = f.hopfAverage φ ∘ₗ g :=
  LinearMap.ext fun n ↦ by
    rw [LinearMap.hopfAverage_apply, LinearMap.restrictScalars_comp, LinearMap.rTensor_comp_apply,
      LinearMap.comp_apply, LinearMap.hopfAverage_apply, hg]

/-- **Maschke's theorem for relative Hopf modules.** Let `H` have a left invariant integral `φ` with
`φ 1 = 1`. An equivariant `A`-linear map which has an `A`-linear right inverse has an equivariant
`A`-linear right inverse. -/
theorem exists_equivariant_rightInverse (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1)
    {g : P →ₗ[A] N}
    (hg : ∀ p, coact (R := R) (C := H) (g p) = (g.restrictScalars R).rTensor H (coact p))
    {s : N →ₗ[A] P} (hs : g ∘ₗ s = .id) :
    ∃ t : N →ₗ[A] P, g ∘ₗ t = .id ∧
      ∀ n, coact (R := R) (C := H) (t n) = (t.restrictScalars R).rTensor H (coact n) := by
  refine ⟨s.hopfAverage φ, ?_, coact_hopfAverage hφ s⟩
  rw [← hopfAverage_comp hg, hs]
  exact hopfAverage_eq_self h1 fun n ↦ by simp

/-- Let `H` have a left invariant integral `φ` with `φ 1 = 1`. An equivariant `A`-linear map which
has an `A`-linear left inverse has an equivariant `A`-linear left inverse. -/
theorem exists_equivariant_leftInverse (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1)
    {g : N →ₗ[A] P}
    (hg : ∀ n, coact (R := R) (C := H) (g n) = (g.restrictScalars R).rTensor H (coact n))
    {r : P →ₗ[A] N} (hr : r ∘ₗ g = .id) :
    ∃ t : P →ₗ[A] N, t ∘ₗ g = .id ∧
      ∀ p, coact (R := R) (C := H) (t p) = (t.restrictScalars R).rTensor H (coact p) := by
  refine ⟨r.hopfAverage φ, ?_, coact_hopfAverage hφ r⟩
  rw [← r.hopfAverage_comp_right (φ := φ) hg, hr]
  exact hopfAverage_eq_self h1 fun n ↦ by simp

/-- If `H` has a left invariant integral `φ` with `φ 1 = 1`, every equivariant surjection onto a
relative Hopf module which is projective over `A` has an equivariant `A`-linear right inverse. -/
theorem exists_equivariant_rightInverse_of_surjective (hφ : φ.IsLeftInvariantIntegral)
    (h1 : φ 1 = 1) [Module.Projective A N] {g : P →ₗ[A] N}
    (hg : ∀ p, coact (R := R) (C := H) (g p) = (g.restrictScalars R).rTensor H (coact p))
    (hsurj : Function.Surjective g) :
    ∃ t : N →ₗ[A] P, g ∘ₗ t = .id ∧
      ∀ n, coact (R := R) (C := H) (t n) = (t.restrictScalars R).rTensor H (coact n) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g .id hsurj
  exact exists_equivariant_rightInverse hφ h1 hg hs

end Average

section Free

-- The diagonal coaction on a tensor product is not a global instance; see `Comodule.tensor`.
attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

variable {A N : Type*} [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]

/-- **Relative Hopf modules are retracts of induced modules.** Let `H` be flat over `R` with a left
invariant integral `φ` such that `φ 1 = 1`. Let `N` be a relative Hopf module that is finitely
generated and projective over `A`, such that every element of `N` lies in a subcomodule that is
finitely generated over `R`. Then `N` has a subcomodule `V`, finitely generated over `R`, such that
the equivariant map `A ⊗[R] V → N` has an equivariant `A`-linear right inverse. -/
theorem exists_finite_subcomodule_equivariant_rightInverse_freeHomEquiv_of_exists_mem
    [Module.Flat R H] [Module.Finite A N] [Module.Projective A N]
    (hN : ∀ n : N, ∃ V : Subcomodule R H N, Module.Finite R V.toSubmodule ∧ n ∈ V)
    (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1) :
    ∃ V : Subcomodule R H N, Module.Finite R V.toSubmodule ∧ ∃ t : N →ₗ[A] A ⊗[R] V,
      (freeHomEquiv A (Subcomodule.subtype V) : A ⊗[R] V →ₗ[A] N) ∘ₗ t = .id ∧
        ∀ n, tensorCoact (t n) = (t.restrictScalars R).rTensor H (coact (R := R) (C := H) n) := by
  obtain ⟨V, hV, hs⟩ := exists_finite_subcomodule_surjective_freeHomEquiv_of_exists_mem (A := A) hN
  exact ⟨V, hV, exists_equivariant_rightInverse_of_surjective hφ h1
    (isHopfModuleHom_iff.mp (freeHomEquiv A (Subcomodule.subtype V)).property) hs⟩

/-- Let `H` be projective over `R` with a left invariant integral `φ` such that `φ 1 = 1`. Let `N`
be a relative Hopf module that is finitely generated and projective over `A`. Then `N` has a
subcomodule `V`, finitely generated over `R`, such that the equivariant map `A ⊗[R] V → N` has an
equivariant `A`-linear right inverse. -/
theorem exists_finite_subcomodule_equivariant_rightInverse_freeHomEquiv [Module.Projective R H]
    [Module.Finite A N] [Module.Projective A N] (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1) :
    ∃ V : Subcomodule R H N, Module.Finite R V.toSubmodule ∧ ∃ t : N →ₗ[A] A ⊗[R] V,
      (freeHomEquiv A (Subcomodule.subtype V) : A ⊗[R] V →ₗ[A] N) ∘ₗ t = .id ∧
        ∀ n, tensorCoact (t n) = (t.restrictScalars R).rTensor H (coact (R := R) (C := H) n) :=
  exists_finite_subcomodule_equivariant_rightInverse_freeHomEquiv_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem hφ h1

end Free

end IsRelativeHopfModule

/-- Over a linearly reductive group, every equivariant surjection onto an equivariant module which
is projective over `A` has an equivariant `A`-linear right inverse. -/
theorem Coalgebra.IsLinearlyReductive.exists_equivariant_rightInverse_of_surjective
    {k : Type u} {H : Type v} {A N P : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : IsLinearlyReductive.{u, v, u} k H) [Semiring A] [Algebra k A] [ComoduleAlgebra k H A]
    [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
    [IsRelativeHopfModule k H A N] [Module.Projective A N]
    [AddCommMonoid P] [Module k P] [Module A P] [IsScalarTower k A P] [Comodule k H P]
    [IsRelativeHopfModule k H A P] {g : P →ₗ[A] N}
    (hg : ∀ p, Comodule.coact (R := k) (C := H) (g p) =
      (g.restrictScalars k).rTensor H (Comodule.coact p)) (hsurj : Function.Surjective g) :
    ∃ t : N →ₗ[A] P, g ∘ₗ t = .id ∧ ∀ n, Comodule.coact (R := k) (C := H) (t n) =
      (t.restrictScalars k).rTensor H (Comodule.coact n) :=
  let h := hH.sSup_simpleCoefficientSubmodules_eq_top
  IsRelativeHopfModule.exists_equivariant_rightInverse_of_surjective
    (isLeftInvariantIntegral_sweedlerIntegral h) (sweedlerIntegral_one h) hg hsurj

/-- **Equivariant vector bundles are retracts of induced bundles.** Over a linearly reductive group,
an equivariant module `N` that is finitely generated and projective over `A` is an equivariant
retract of `A ⊗[k] V`, where `V` is a finite-dimensional subcomodule of `N`. -/
theorem Coalgebra.IsLinearlyReductive.exists_finite_subcomodule_equivariant_rightInverse
    {k : Type u} {H : Type v} {A N : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : IsLinearlyReductive.{u, v, u} k H) [CommSemiring A] [Algebra k A] [ComoduleAlgebra k H A]
    [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
    [IsRelativeHopfModule k H A N] [Module.Finite A N] [Module.Projective A N] :
    ∃ V : Subcomodule k H N, Module.Finite k V.toSubmodule ∧ ∃ t : N →ₗ[A] A ⊗[k] V,
      (IsRelativeHopfModule.freeHomEquiv A (Subcomodule.subtype V) : A ⊗[k] V →ₗ[A] N) ∘ₗ t = .id ∧
        ∀ n, Comodule.tensorCoact (t n) =
          (t.restrictScalars k).rTensor H (Comodule.coact (R := k) (C := H) n) :=
  let h := hH.sSup_simpleCoefficientSubmodules_eq_top
  IsRelativeHopfModule.exists_finite_subcomodule_equivariant_rightInverse_freeHomEquiv
    (isLeftInvariantIntegral_sweedlerIntegral h) (sweedlerIntegral_one h)

end TauCeti
