/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-!
# Restriction in rational cohomology

A homomorphism of affine monoid schemes `N → G` over `R` corresponds to a bialgebra morphism
`φ : H → K` of the coordinate rings. A representation `M` of `G` restricts to a representation of
`N`, which is the corestriction of the comodule `M` along `φ`. This file constructs the restriction
map `Hⁿ(G, M) → Hⁿ(N, M)` on Hochschild cohomology.

On cochains the map is `id ⊗ φ ⊗ ⋯ ⊗ φ : M ⊗ H ⊗ ⋯ ⊗ H → M ⊗ K ⊗ ⋯ ⊗ K`. It commutes with all
cofaces, because `φ` is compatible with the unit and the comultiplication.

## Main definitions

* `TauCeti.Comodule.Cohomology.cochainsRestrict`: the restriction map on Hochschild cochains.
* `TauCeti.Comodule.Cohomology.cochainComplexRestrict`: the restriction map of Hochschild complexes.
* `TauCeti.Comodule.Cohomology.cohomologyRestrict`: the restriction map on cohomology.

## Main results

* `TauCeti.Comodule.Cohomology.cochainsRestrict_comp`: restriction is functorial in the bialgebra.
* `TauCeti.Comodule.Cohomology.cohomologyRestrict_naturality`: restriction is natural in the
  coefficients.
* `TauCeti.Comodule.Cohomology.coe_cohomologyZeroIso_hom_cohomologyRestrict`: in degree zero the map
  is the inclusion `M^G ⊆ M^N`.
* `TauCeti.Comodule.Cohomology.isIso_cohomologyRestrict`: restriction along an isomorphism of
  bialgebras is an isomorphism.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.4.14–4.16 and I.6.
-/

public section

open scoped TensorProduct
open CategoryTheory

namespace TauCeti.Comodule.Cohomology

universe u v w

noncomputable section

variable {R : Type u} [CommRing R] {H K L : Type v}
variable [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K] [Semiring L] [Bialgebra R L]

section Cochains

variable (M : Type (max v w)) [AddCommGroup M] [Module R M]

/-- The map `id ⊗ φ ⊗ ⋯ ⊗ φ` on Hochschild cochains induced by a bialgebra morphism `φ`. -/
def cochainsRestrict (φ : H →ₐc[R] K) : (n : ℕ) →
    hochschildCochains.{u, v, max v w} R H M n →ₗ[R] hochschildCochains.{u, v, max v w} R K M n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (cochainsRestrict φ n) φ.toCoalgHom.toLinearMap

@[simp]
theorem cochainsRestrict_zero (φ : H →ₐc[R] K) :
    cochainsRestrict.{u, v, w} M φ 0 = LinearMap.id :=
  (rfl)

theorem cochainsRestrict_succ (φ : H →ₐc[R] K) (n : ℕ) :
    cochainsRestrict.{u, v, w} M φ (n + 1) =
      TensorProduct.map (cochainsRestrict.{u, v, w} M φ n) φ.toCoalgHom.toLinearMap :=
  (rfl)

@[simp]
theorem cochainsRestrict_succ_tmul (φ : H →ₐc[R] K) (n : ℕ)
    (c : hochschildCochains.{u, v, max v w} R H M n) (h : H) :
    cochainsRestrict.{u, v, w} M φ (n + 1) (c ⊗ₜ[R] h) =
      (cochainsRestrict.{u, v, w} M φ n c ⊗ₜ[R] φ h :
        hochschildCochains.{u, v, max v w} R K M (n + 1)) :=
  (rfl)

/-- Restriction along the identity is the identity on cochains. -/
@[simp]
theorem cochainsRestrict_id (n : ℕ) :
    cochainsRestrict.{u, v, w} M (BialgHom.id R H) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cochainsRestrict_succ, ih]
    exact TensorProduct.map_id

/-- Restriction of cochains is functorial in the bialgebra. -/
theorem cochainsRestrict_comp (ψ : K →ₐc[R] L) (φ : H →ₐc[R] K) (n : ℕ) :
    cochainsRestrict.{u, v, w} M (ψ.comp φ) n =
      cochainsRestrict.{u, v, w} M ψ n ∘ₗ cochainsRestrict.{u, v, w} M φ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cochainsRestrict_succ, cochainsRestrict_succ, cochainsRestrict_succ, ih]
    exact TensorProduct.map_comp _ _ _ _

/-- Restriction along a bijective bialgebra morphism is bijective on cochains. -/
theorem bijective_cochainsRestrict (φ : H →ₐc[R] K) (hφ : Function.Bijective φ) (n : ℕ) :
    Function.Bijective (cochainsRestrict.{u, v, w} M φ n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih =>
    exact (TensorProduct.congr (LinearEquiv.ofBijective _ ih)
      (LinearEquiv.ofBijective φ.toCoalgHom.toLinearMap hφ)).bijective

end Cochains

section Complex

variable (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

/-- Restriction of cochains commutes with each Hochschild coface. -/
theorem hochschildCoface_cochainsRestrict (φ : H →ₐc[R] K) (n : ℕ) (i : Fin (n + 2))
    (c : hochschildCochains.{u, v, max v w} R H M n) :
    letI := Corestrict (M := M) φ.toCoalgHom
    hochschildCoface R K M n i (cochainsRestrict.{u, v, w} M φ n c) =
      cochainsRestrict.{u, v, w} M φ (n + 1) (hochschildCoface R H M n i c) := by
  let := Corestrict (M := M) φ.toCoalgHom
  induction i using Fin.lastCases with
  | last =>
    rw [hochschildCoface_last_apply, hochschildCoface_last_apply]
    exact (congrArg _ (map_one φ).symm).trans (cochainsRestrict_succ_tmul M φ n c 1).symm
  | cast i =>
    induction n with
    | zero =>
      rw [hochschildCoface_zero_castSucc, hochschildCoface_zero_castSucc]
      rfl
    | succ n ih =>
      induction c using TensorProduct.inductionOn with
      | add c c' h h' => simp only [map_add, h, h']
      | tmul c x =>
        induction i using Fin.lastCases with
        | last =>
          rw [cochainsRestrict_succ_tmul, hochschildCoface_succ_castSucc_last_tmul,
            hochschildCoface_succ_castSucc_last_tmul]
          have hx : Coalgebra.comul (R := R) (φ x) =
              TensorProduct.map φ.toCoalgHom.toLinearMap φ.toCoalgHom.toLinearMap
                (Coalgebra.comul x) := (CoalgHomClass.map_comp_comul_apply φ x).symm
          rw [hx]
          induction Coalgebra.comul (R := R) x with
          | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
          | tmul y z => rfl
        | cast i =>
          rw [cochainsRestrict_succ_tmul, hochschildCoface_succ_castSucc_castSucc,
            hochschildCoface_succ_castSucc_castSucc]
          exact congrArg (· ⊗ₜ[R] φ x) (ih c i)

/-- Restriction of cochains commutes with the Hochschild differential. -/
theorem hochschildDifferential_cochainsRestrict (φ : H →ₐc[R] K) (n : ℕ)
    (c : hochschildCochains.{u, v, max v w} R H M n) :
    letI := Corestrict (M := M) φ.toCoalgHom
    hochschildDifferential R K M n (cochainsRestrict.{u, v, w} M φ n c) =
      cochainsRestrict.{u, v, w} M φ (n + 1) (hochschildDifferential R H M n c) := by
  let := Corestrict (M := M) φ.toCoalgHom
  rw [hochschildDifferential_apply, hochschildDifferential_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, hochschildCoface_cochainsRestrict]

/-- The restriction map of Hochschild complexes along a bialgebra morphism. -/
def cochainComplexRestrict (φ : H →ₐc[R] K) :
    letI := Corestrict (M := M) φ.toCoalgHom
    hochschildComplex.{u, v, max v w} R H M ⟶ hochschildComplex.{u, v, max v w} R K M :=
  letI := Corestrict (M := M) φ.toCoalgHom
  { f n := ModuleCat.ofHom (cochainsRestrict.{u, v, w} M φ n)
    comm' n _ h := by
      obtain rfl : n + 1 = _ := h
      rw [hochschildComplex_d, hochschildComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext (hochschildDifferential_cochainsRestrict M φ n)) }

@[simp]
theorem cochainComplexRestrict_f (φ : H →ₐc[R] K) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    (cochainComplexRestrict.{u, v, w} M φ).f n =
      ModuleCat.ofHom (cochainsRestrict.{u, v, w} M φ n) :=
  (rfl)

/-- **The restriction map `Hⁿ(G, M) → Hⁿ(N, M)`** on Hochschild cohomology, for the homomorphism
`N → G` that corresponds to the bialgebra morphism `φ`. -/
def cohomologyRestrict (φ : H →ₐc[R] K) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    cohomology.{u, v, w} R H M n ⟶ cohomology.{u, v, w} R K M n :=
  letI := Corestrict (M := M) φ.toCoalgHom
  HomologicalComplex.homologyMap (cochainComplexRestrict.{u, v, w} M φ) n

/-- Restriction along an isomorphism of bialgebras is an isomorphism on cohomology. -/
theorem isIso_cohomologyRestrict (φ : H →ₐc[R] K) (hφ : Function.Bijective φ) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    IsIso (cohomologyRestrict.{u, v, w} M φ n) := by
  let := Corestrict (M := M) φ.toCoalgHom
  have (i : ℕ) : IsIso ((cochainComplexRestrict.{u, v, w} M φ).f i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_cochainsRestrict M φ hφ i)
  have := HomologicalComplex.Hom.isIso_of_components (cochainComplexRestrict.{u, v, w} M φ)
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ n))

/-- In degree zero, restriction is the inclusion of the `G`-invariants in the `N`-invariants. -/
theorem coe_cohomologyZeroIso_hom_cohomologyRestrict (φ : H →ₐc[R] K)
    (x : cohomology.{u, v, w} R H M 0) :
    letI := Corestrict (M := M) φ.toCoalgHom
    ((cohomologyZeroIso.{u, v, w} R K M).hom (cohomologyRestrict.{u, v, w} M φ 0 x) : M) =
      (cohomologyZeroIso.{u, v, w} R H M).hom x := by
  let := Corestrict (M := M) φ.toCoalgHom
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((hochschildComplex.{u, v, max v w} R H M).homologyπ 0)).mp inferInstance x
  have h := congr(ModuleCat.Hom.hom
    $(HomologicalComplex.homologyπ_naturality (cochainComplexRestrict.{u, v, w} M φ) 0) z)
  have hi := congr(ModuleCat.Hom.hom
    $(HomologicalComplex.cyclesMap_i (cochainComplexRestrict.{u, v, w} M φ) 0) z)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h hi
  refine (congrArg (fun y ↦ ((cohomologyZeroIso.{u, v, w} R K M).hom y : M)) h).trans ?_
  exact (coe_cohomologyZeroIso_hom_homologyπ R K M _).trans
    (Eq.trans hi (coe_cohomologyZeroIso_hom_homologyπ R H M z).symm)

variable {M} {N : Type (max v w)} [AddCommGroup N] [Module R N] [Comodule R H N]

/-- Restriction of cochains is natural in the coefficients. -/
theorem cochainsRestrict_comp_cochainsMap (φ : H →ₐc[R] K) (f : Hom R H M N) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    letI := Corestrict (M := N) φ.toCoalgHom
    cochainsRestrict.{u, v, w} N φ n ∘ₗ cochainsMap.{u, v, w} f n =
      cochainsMap.{u, v, w} (corestrictHom φ.toCoalgHom f) n ∘ₗ
        cochainsRestrict.{u, v, w} M φ n := by
  let := Corestrict (M := M) φ.toCoalgHom
  let := Corestrict (M := N) φ.toCoalgHom
  induction n with
  | zero =>
    rw [cochainsMap_zero, cochainsMap_zero]
    rfl
  | succ n ih =>
    rw [cochainsMap_succ, cochainsMap_succ]
    exact TensorProduct.ext' fun c h ↦ congrArg (· ⊗ₜ[R] φ h) (LinearMap.congr_fun ih c)

/-- Restriction in cohomology is natural in the coefficients. -/
theorem cohomologyRestrict_naturality (φ : H →ₐc[R] K) (f : Hom R H M N) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    letI := Corestrict (M := N) φ.toCoalgHom
    HomologicalComplex.homologyMap (cochainComplexMap.{u, v, w} f) n ≫
        cohomologyRestrict.{u, v, w} N φ n =
      cohomologyRestrict.{u, v, w} M φ n ≫ HomologicalComplex.homologyMap
        (cochainComplexMap.{u, v, w} (corestrictHom φ.toCoalgHom f)) n := by
  let := Corestrict (M := M) φ.toCoalgHom
  let := Corestrict (M := N) φ.toCoalgHom
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ _))
  refine congrArg (HomologicalComplex.homologyMap · n) ?_
  ext i : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, cochainComplexMap_f,
    cochainComplexMap_f]
  exact ModuleCat.hom_ext (cochainsRestrict_comp_cochainsMap φ f i)

end Complex

end

end TauCeti.Comodule.Cohomology
