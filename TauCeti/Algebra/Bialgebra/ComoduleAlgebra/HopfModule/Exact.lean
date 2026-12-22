/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Exact

/-!
# Invariants on a torsor are exact

Let `H` be a commutative Hopf algebra over a commutative ring `R`, and let `A` be a commutative
`H`-comodule algebra that is faithfully flat over an algebra `B` acting by coinvariants, with a
bijective Galois map. Geometrically, `X = Spec A` is a torsor over `Spec B` for the affine group
scheme `G = Spec H`.

By `TauCeti.IsRelativeHopfModule.baseChangeCoinvariantsEquiv` a relative Hopf module `N` is the
base change of its coinvariants to `A`. Since `A` is faithfully flat over `B`, a surjective
morphism `N → P` of relative Hopf modules is therefore surjective on coinvariants.

Suppose moreover that there is a `G`-invariant linear functional `l : A → R` with `l 1 = 1`, a mean
value for functions on `X`. Then `G`-invariants are exact on all `H`-comodules. Indeed, let
`f : M → N` be a surjective morphism of comodules and let `n` be an invariant vector of `N`. The
invariant element `1 ⊗ n` of `A ⊗ N` lifts to an invariant element of `A ⊗ M`, and the mean value of
the latter is an invariant vector of `M` over `n`. Over a field, this says that `G` is linearly
reductive. The application is to a closed subgroup of a linearly reductive group `X`, where `l` is
the invariant integral of `X`.

## Main results

* `TauCeti.IsRelativeHopfModule.map_coinvariants_of_surjective`: a surjective morphism of relative
  Hopf modules over a faithfully flat Galois extension maps the coinvariants onto the coinvariants.
* `TauCeti.ComoduleAlgebra.fixedMap_surjective_of_bijective_galoisMap`: if a faithfully flat Galois
  extension has a normalized invariant functional, taking invariant vectors preserves surjections.
* `TauCeti.ComoduleAlgebra.isLinearlyReductive_of_bijective_galoisMap`: over a field, the Hopf
  algebra of such an extension is linearly reductive.

## References

* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math.
  **72** (1990), 167–195.
* E. Cline, B. Parshall, L. Scott, *Induced modules and affine quotients*, Math. Ann. **230**
  (1977), 1–14.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace IsRelativeHopfModule

variable {R H A B N P : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N] [Module B N] [IsScalarTower B A N] [IsScalarTower R B N]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P] [Comodule R H P]
  [IsRelativeHopfModule R H A P] [Module B P] [IsScalarTower B A P] [IsScalarTower R B P]
  {hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A}

/-- **Coinvariants are exact on a torsor.** Let `A` be faithfully flat over `B`, with a bijective
Galois map. A surjective `A`-linear map `f : N → P` of relative Hopf modules that respects the
coactions maps the coinvariants of `N` onto the coinvariants of `P`. -/
theorem map_coinvariants_of_surjective
    (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB)) (f : N →ₗ[A] P)
    (hf : ∀ n, Comodule.coact (R := R) (C := H) (f n) =
      (f.restrictScalars R).rTensor H (Comodule.coact n))
    (hsurj : Function.Surjective f) :
    (coinvariants B N hB).map (f.restrictScalars B) = coinvariants B P hB := by
  have hle : ∀ n ∈ coinvariants B N hB, f.restrictScalars B n ∈ coinvariants B P hB := by
    intro n hn
    rw [mem_coinvariants] at hn ⊢
    rw [LinearMap.restrictScalars_apply, hf, hn, LinearMap.rTensor_tmul,
      LinearMap.restrictScalars_apply]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 hle) fun p hp ↦ ?_
  let g : coinvariants B N hB →ₗ[B] coinvariants B P hB := (f.restrictScalars B).restrict hle
  have hg (n : coinvariants B N hB) : (g n : P) = f n := by
    simp only [g, LinearMap.restrict_apply, LinearMap.restrictScalars_apply]
  -- After the base change to `A`, the map on coinvariants becomes `f`.
  have hcomm (t : A ⊗[B] coinvariants B N hB) :
      baseChangeCoinvariantsEquiv hβ (g.lTensor A t) = f (baseChangeCoinvariantsEquiv hβ t) := by
    induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul a n =>
      rw [LinearMap.lTensor_tmul, baseChangeCoinvariantsEquiv_tmul,
        baseChangeCoinvariantsEquiv_tmul, hg, map_smul]
  have hgsurj : Function.Surjective g := by
    rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective B A g]
    intro t
    obtain ⟨n, hn⟩ := hsurj (baseChangeCoinvariantsEquiv hβ t)
    refine ⟨(baseChangeCoinvariantsEquiv hβ).symm n, (baseChangeCoinvariantsEquiv hβ).injective ?_⟩
    rw [hcomm, LinearEquiv.apply_symm_apply, hn]
  obtain ⟨n, hn⟩ := hgsurj ⟨p, hp⟩
  exact Submodule.mem_map.2 ⟨n, n.property, by rw [LinearMap.restrictScalars_apply, ← hg, hn]⟩

end IsRelativeHopfModule

namespace ComoduleAlgebra

section Mean

variable {R H A M : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- An invariant functional `l` on `A` gives a map `A ⊗ M → M`, `a ⊗ m ↦ l a • m`, that respects
the coactions. -/
private theorem coact_lid_rTensor (l : A →ₗ[R] R)
    (hl : ∀ a, l.rTensor H (Comodule.coact (R := R) (C := H) a) = l a ⊗ₜ[R] 1) (x : A ⊗[R] M) :
    Comodule.coact (R := R) (C := H) (TensorProduct.lid R M (l.rTensor M x)) =
      ((TensorProduct.lid R M).toLinearMap ∘ₗ l.rTensor M).rTensor H
        (Comodule.tensorCoact (R := R) (C := H) x) := by
  have key (y : A ⊗[R] H) (z : M ⊗[R] H) :
      TensorProduct.map (TensorProduct.lid R M).toLinearMap LinearMap.id
          (Comodule.tensorCombine (l.rTensor H y ⊗ₜ[R] z)) =
        ((TensorProduct.lid R M).toLinearMap ∘ₗ l.rTensor M).rTensor H
          (Comodule.tensorCombine (y ⊗ₜ[R] z)) := by
    induction y with
    | add y y' hy hy' => simp only [map_add, TensorProduct.add_tmul, hy, hy']
    | tmul a h =>
      induction z with
      | add z z' hz hz' => simp only [map_add, TensorProduct.tmul_add, hz, hz']
      | tmul m h' => simp
  induction x with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul a m =>
    rw [Comodule.tensorCoact_tmul, ← key, hl, Comodule.tensorCombine_lid, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, map_smul]

end Mean

section Exact

variable {R H A B M N : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [AddCommGroup M] [Module R M] [Comodule R H M] [AddCommGroup N] [Module R N] [Comodule R H N]
  {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}

-- The diagonal coaction on a tensor product is not a global instance; see `Comodule.tensor`.
attribute [local instance] Comodule.tensor in
/-- **Exactness of invariants from a torsor with a mean value.** Let `A` be a comodule algebra that
is faithfully flat over `B` with a bijective Galois map, and let `l : A → R` be an invariant linear
functional with `l 1 = 1`. Then every surjective morphism of `H`-comodules is surjective on
invariant vectors. -/
theorem fixedMap_surjective_of_bijective_galoisMap (hβ : Function.Bijective (galoisMap B hB))
    (l : A →ₗ[R] R) (hl : ∀ a, l.rTensor H (Comodule.coact (R := R) (C := H) a) = l a ⊗ₜ[R] 1)
    (hl1 : l 1 = 1) (f : Comodule.Hom R H M N) (hf : Function.Surjective f) :
    Function.Surjective f.fixedMap := by
  -- `A ⊗ M` and `A ⊗ N` are relative Hopf modules with the diagonal coaction.
  have : IsRelativeHopfModule R H A (A ⊗[R] M) := IsRelativeHopfModule.tensor R H A A M
  have : IsRelativeHopfModule R H A (A ⊗[R] N) := IsRelativeHopfModule.tensor R H A A N
  let F : A ⊗[R] M →ₗ[A] A ⊗[R] N := f.toLinearMap.baseChange A
  have hF (x : A ⊗[R] M) : Comodule.coact (R := R) (C := H) (F x) =
      (F.restrictScalars R).rTensor H (Comodule.coact x) := by
    have e : F.restrictScalars R =
        (Comodule.Hom.tensorMap (Comodule.Hom.id R H A) f).toLinearMap :=
      TensorProduct.ext' fun a m ↦ by simp [F]
    rw [LinearMap.rTensor_def, e, Comodule.Hom.map_coact_apply, ← Comodule.Hom.coe_toLinearMap, ← e,
      LinearMap.restrictScalars_apply]
  have hFsurj : Function.Surjective F := by
    simp only [F, LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective A (by rwa [Comodule.Hom.coe_toLinearMap])
  have hmean (x : A ⊗[R] M) : f (TensorProduct.lid R M (l.rTensor M x)) =
      TensorProduct.lid R N (l.rTensor N (F x)) := by
    rw [← Comodule.Hom.coe_toLinearMap]
    induction x with
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a m => simp [F]
  intro n
  have hn := Comodule.mem_fixedSubcomodule.1 n.property
  have h1n : (1 : A) ⊗ₜ[R] (n : N) ∈ IsRelativeHopfModule.coinvariants B (A ⊗[R] N) hB := by
    rw [IsRelativeHopfModule.mem_coinvariants, Comodule.tensor_coact, Comodule.tensorCoact_tmul,
      coact_one, hn, Algebra.TensorProduct.one_def, Comodule.tensorCombine_tmul_tmul, mul_one]
  rw [← IsRelativeHopfModule.map_coinvariants_of_surjective hβ F hF hFsurj] at h1n
  obtain ⟨x, hx, hxn⟩ := Submodule.mem_map.1 h1n
  rw [LinearMap.restrictScalars_apply] at hxn
  rw [IsRelativeHopfModule.mem_coinvariants, Comodule.tensor_coact] at hx
  refine ⟨⟨TensorProduct.lid R M (l.rTensor M x), Comodule.mem_fixedSubcomodule.2 ?_⟩,
    Subtype.ext ?_⟩
  · rw [coact_lid_rTensor l hl, hx, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  · rw [Comodule.Hom.fixedMap_apply, hmean, hxn, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      hl1, one_smul]

end Exact

universe u v

/-- **Linear reductivity from a torsor with a mean value.** Let `k` be a field, let `A` be an
`H`-comodule algebra that is faithfully flat over `B` with a bijective Galois map, and let
`l : A → k` be an invariant linear functional with `l 1 = 1`. Then `H` is linearly reductive. -/
theorem isLinearlyReductive_of_bijective_galoisMap {k : Type u} {H : Type v} {A B : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
    [CommRing B] [Algebra k B] [Algebra B A] [IsScalarTower k B A] [Module.FaithfullyFlat B A]
    {hB : ∀ b : B, algebraMap B A b ∈ coinvariants k H A}
    (hβ : Function.Bijective (galoisMap B hB)) (l : A →ₗ[k] k)
    (hl : ∀ a, l.rTensor H (Comodule.coact (R := k) (C := H) a) = l a ⊗ₜ[k] 1) (hl1 : l 1 = 1) :
    Coalgebra.IsLinearlyReductive.{u, v, u} k H :=
  Coalgebra.isLinearlyReductive_iff_forall_fixedMap_surjective_of_surjective.2 fun _ _ f hf ↦
    fixedMap_surjective_of_bijective_galoisMap hβ l hl hl1 f.hom hf

end ComoduleAlgebra

end TauCeti
