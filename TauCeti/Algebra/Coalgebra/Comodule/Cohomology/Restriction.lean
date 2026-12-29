/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Exact

/-!
# Restriction in the Hochschild cohomology of comodules

A homomorphism of affine monoid schemes `N → G` over `R` corresponds to a bialgebra morphism
`φ : H → K` of the coordinate rings. A representation `M` of `G` restricts to a representation of
`N`, which is the corestriction of the comodule `M` along `φ`. This file constructs the restriction
map from the Hochschild cohomology of `M` over `H` to the Hochschild cohomology of `M` over `K`.
If `H` and `K` are flat over `R`, the Hochschild complexes compute rational cohomology (see
`TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic`), and the map is the restriction
`Hⁿ(G, M) → Hⁿ(N, M)` in rational cohomology.

On cochains the map is `id ⊗ φ ⊗ ⋯ ⊗ φ : M ⊗ H ⊗ ⋯ ⊗ H → M ⊗ K ⊗ ⋯ ⊗ K`. It commutes with all
cofaces, because `φ` is compatible with the unit and the comultiplication.

Restriction is natural in the comodule, so it is a natural transformation from `Hⁿ(H, -)` to
`Hⁿ(K, -)` precomposed with corestriction along `φ`. For flat `H` and `K`, corestriction is exact,
and restriction commutes with the connecting maps of the long exact sequences: together with
naturality, restriction is a morphism of long exact sequences.

## Main definitions

* `TauCeti.Comodule.Cohomology.cochainsRestrict`: the restriction map on Hochschild cochains.
* `TauCeti.Comodule.Cohomology.cochainComplexRestrict`: the restriction map of Hochschild complexes.
* `TauCeti.Comodule.Cohomology.cohomologyRestrict`: the restriction map on cohomology.
* `TauCeti.Comodule.Cohomology.cochainComplexRestrictNatTrans`,
  `TauCeti.Comodule.Cohomology.cohomologyRestrictNatTrans`: restriction as natural transformations
  of functors on comodules.

## Main results

* `TauCeti.Comodule.Cohomology.cochainsRestrict_comp`: restriction is functorial in the bialgebra.
* `TauCeti.Comodule.Cohomology.cochainComplexMap_comp_cochainComplexRestrict` and
  `TauCeti.Comodule.Cohomology.cohomologyRestrict_naturality`: restriction is natural in the
  coefficients.
* `TauCeti.Comodule.Cohomology.coe_cohomologyZeroIso_hom_cohomologyRestrict`: in degree zero the map
  is the inclusion `M^G ⊆ M^N`.
* `TauCeti.Comodule.Cohomology.isIso_cohomologyRestrict`: restriction along an isomorphism of
  bialgebras is an isomorphism.
* `BialgHom.cohomologyRestrict_one_injective`: restriction in degree one is injective when
  `id_M ⊗ φ` is injective.
* `TauCeti.Comodule.Cohomology.δ_comp_cohomologyRestrict`: for flat `H` and `K`, restriction
  commutes with the connecting maps.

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
@[simp↓]
theorem cochainsRestrict_comp (ψ : K →ₐc[R] L) (φ : H →ₐc[R] K) (n : ℕ) :
    cochainsRestrict.{u, v, w} M (ψ.comp φ) n =
      cochainsRestrict.{u, v, w} M ψ n ∘ₗ cochainsRestrict.{u, v, w} M φ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cochainsRestrict_succ, cochainsRestrict_succ, cochainsRestrict_succ, ih]
    exact TensorProduct.map_comp _ _ _ _

/-- Restriction along a bijective bialgebra morphism is bijective on cochains. -/
theorem cochainsRestrict_bijective (φ : H →ₐc[R] K) (hφ : Function.Bijective φ) (n : ℕ) :
    Function.Bijective (cochainsRestrict.{u, v, w} M φ n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih =>
    exact TensorProduct.map_bijective ih hφ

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
      rw [hochschildCoface_zero_castSucc, hochschildCoface_zero_castSucc, corestrict_coact_apply,
        cochainsRestrict_succ, cochainsRestrict_zero]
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
          rw [hx, cochainsRestrict_succ, cochainsRestrict_succ]
          exact (TensorProduct.map_map_assoc_symm (cochainsRestrict.{u, v, w} M φ n)
            φ.toCoalgHom.toLinearMap φ.toCoalgHom.toLinearMap (c ⊗ₜ[R] Coalgebra.comul x)).symm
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

/-- **The restriction map on Hochschild cohomology**, from `cohomology R H M n` to
`cohomology R K M n`, for a bialgebra morphism `φ : H → K`. If `H` and `K` are flat over `R`, this
is the restriction `Hⁿ(G, M) → Hⁿ(N, M)` in rational cohomology for the corresponding homomorphism
`N → G`. -/
def cohomologyRestrict (φ : H →ₐc[R] K) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    cohomology.{u, v, w} R H M n ⟶ cohomology.{u, v, w} R K M n :=
  letI := Corestrict (M := M) φ.toCoalgHom
  HomologicalComplex.homologyMap (cochainComplexRestrict.{u, v, w} M φ) n

/-- The restriction map is the map that the restriction of cochain complexes induces on homology. -/
theorem cohomologyRestrict_def (φ : H →ₐc[R] K) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    cohomologyRestrict.{u, v, w} M φ n =
      HomologicalComplex.homologyMap (cochainComplexRestrict.{u, v, w} M φ) n :=
  (rfl)

/-- Restriction along an isomorphism of bialgebras is an isomorphism on cohomology. -/
theorem isIso_cohomologyRestrict (φ : H →ₐc[R] K) (hφ : Function.Bijective φ) (n : ℕ) :
    letI := Corestrict (M := M) φ.toCoalgHom
    IsIso (cohomologyRestrict.{u, v, w} M φ n) := by
  let := Corestrict (M := M) φ.toCoalgHom
  have (i : ℕ) : IsIso ((cochainComplexRestrict.{u, v, w} M φ).f i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (cochainsRestrict_bijective M φ hφ i)
  have := HomologicalComplex.Hom.isIso_of_components (cochainComplexRestrict.{u, v, w} M φ)
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ n))

/-- The restriction of the class of a cocycle `x` is the class of the restriction of `x`. -/
@[simp]
theorem cohomologyRestrict_homologyπ_cocyclesMk (φ : H →ₐc[R] K) {n : ℕ}
    (x : hochschildCochains.{u, v, max v w} R H M n) (hx : hochschildDifferential R H M n x = 0) :
    letI := Corestrict (M := M) φ.toCoalgHom
    (cohomologyRestrict.{u, v, w} M φ n).hom
        (((hochschildComplex.{u, v, max v w} R H M).homologyπ n).hom (cocyclesMk x hx)) =
      ((hochschildComplex.{u, v, max v w} R K M).homologyπ n).hom
        (cocyclesMk (cochainsRestrict.{u, v, w} M φ n x)
          (by rw [hochschildDifferential_cochainsRestrict, hx, map_zero])) := by
  let := Corestrict (M := M) φ.toCoalgHom
  have h := congr(ModuleCat.Hom.hom
    $(HomologicalComplex.homologyπ_naturality (cochainComplexRestrict.{u, v, w} M φ) n)
      (cocyclesMk x hx))
  have hi := congr(ModuleCat.Hom.hom
    $(HomologicalComplex.cyclesMap_i (cochainComplexRestrict.{u, v, w} M φ) n) (cocyclesMk x hx))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cochainComplexRestrict_f] at h hi
  refine Eq.trans h (congrArg _ ?_)
  -- A cocycle is determined by its cochain.
  refine (ModuleCat.mono_iff_injective
    ((hochschildComplex.{u, v, max v w} R K M).iCycles n)).mp inferInstance ?_
  exact hi.trans ((congrArg _ (iCycles_cocyclesMk x hx)).trans (iCycles_cocyclesMk _ _).symm)

/-- In degree zero, restriction is the inclusion of the `G`-invariants in the `N`-invariants. -/
@[simp]
theorem coe_cohomologyZeroIso_hom_cohomologyRestrict (φ : H →ₐc[R] K)
    (x : cohomology.{u, v, w} R H M 0) :
    letI := Corestrict (M := M) φ.toCoalgHom
    ((cohomologyZeroIso.{u, v, w} R K M).hom.hom ((cohomologyRestrict.{u, v, w} M φ 0).hom x) : M) =
      (cohomologyZeroIso.{u, v, w} R H M).hom.hom x := by
  let := Corestrict (M := M) φ.toCoalgHom
  -- The class `x` is the class of an invariant vector.
  obtain ⟨m, rfl⟩ : ∃ m, (cohomologyZeroIso.{u, v, w} R H M).inv.hom m = x :=
    ⟨_, (cohomologyZeroIso.{u, v, w} R H M).hom_inv_id_apply x⟩
  rw [← homologyπ_cocyclesMk_zero, cohomologyRestrict_homologyπ_cocyclesMk,
    coe_cohomologyZeroIso_hom_homologyπ, coe_cohomologyZeroIso_hom_homologyπ, iCycles_cocyclesMk,
    iCycles_cocyclesMk, cochainsRestrict_zero, LinearMap.id_apply]

variable {M} {N : Type (max v w)} [AddCommGroup N] [Module R N] [Comodule R H N]

/-- Restriction on first cohomology is injective if the induced map `id_M ⊗ φ` on degree-one
cochains is injective. -/
theorem _root_.BialgHom.cohomologyRestrict_one_injective (φ : H →ₐc[R] K)
    (hφ : Function.Injective (φ.toCoalgHom.toLinearMap.lTensor M)) :
    letI := Corestrict (M := M) φ.toCoalgHom
    Function.Injective (cohomologyRestrict.{u, v, w} M φ 1).hom := by
  let := Corestrict (M := M) φ.toCoalgHom
  have hinj : Function.Injective (cochainsRestrict.{u, v, w} M φ 1) := by
    rw [cochainsRestrict_succ, cochainsRestrict_zero, ← LinearMap.lTensor_def]
    exact hφ
  intro z z' he
  obtain ⟨x, hx, rfl⟩ := exists_homologyπ_cocyclesMk_eq z
  obtain ⟨y, hy, rfl⟩ := exists_homologyπ_cocyclesMk_eq z'
  rw [cohomologyRestrict_homologyπ_cocyclesMk, cohomologyRestrict_homologyπ_cocyclesMk,
    homologyπ_cocyclesMk_eq_iff] at he
  obtain ⟨a, ha⟩ := he
  refine (homologyπ_cocyclesMk_eq_iff x y hx hy).mpr ⟨a, hinj ?_⟩
  rw [map_add, ← hochschildDifferential_cochainsRestrict, cochainsRestrict_zero,
    LinearMap.id_apply]
  exact ha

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
    rw [cochainsMap_zero, cochainsMap_zero, cochainsRestrict_zero, cochainsRestrict_zero,
      corestrictHom_toLinearMap, LinearMap.id_comp, LinearMap.comp_id]
  | succ n ih =>
    rw [cochainsMap_succ, cochainsMap_succ, cochainsRestrict_succ, cochainsRestrict_succ]
    exact (LinearMap.map_comp_rTensor _ _ _ _).trans <|
      (congrArg (TensorProduct.map · φ.toCoalgHom.toLinearMap) ih).trans
        (LinearMap.rTensor_comp_map _ _ _ _).symm

/-- The restriction map of cochain complexes is natural in the coefficients. -/
theorem cochainComplexMap_comp_cochainComplexRestrict (φ : H →ₐc[R] K) (f : Hom R H M N) :
    letI := Corestrict (M := M) φ.toCoalgHom
    letI := Corestrict (M := N) φ.toCoalgHom
    cochainComplexMap.{u, v, w} f ≫ cochainComplexRestrict.{u, v, w} N φ =
      cochainComplexRestrict.{u, v, w} M φ ≫
        cochainComplexMap.{u, v, w} (corestrictHom φ.toCoalgHom f) := by
  let := Corestrict (M := M) φ.toCoalgHom
  let := Corestrict (M := N) φ.toCoalgHom
  ext i : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, cochainComplexMap_f,
    cochainComplexMap_f]
  exact ModuleCat.hom_ext (cochainsRestrict_comp_cochainsMap φ f i)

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
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans <|
    (congrArg (HomologicalComplex.homologyMap · n)
      (cochainComplexMap_comp_cochainComplexRestrict φ f)).trans
        (HomologicalComplex.homologyMap_comp _ _ _)

end Complex

/-! ### Restriction as a natural transformation, and the connecting maps -/

section LongExactSequence

/-- The restriction maps of Hochschild complexes along a bialgebra morphism `φ : H → K`, as a
natural transformation from the Hochschild complex functor of `H` to the Hochschild complex functor
of `K` precomposed with corestriction along `φ`. -/
def cochainComplexRestrictNatTrans (φ : H →ₐc[R] K) :
    cochainComplexFunctor.{u, v, w} R H ⟶
      ComoduleCat.corestrict φ.toCoalgHom ⋙ cochainComplexFunctor.{u, v, w} R K where
  app M := cochainComplexRestrict.{u, v, w} M φ
  naturality _ _ f := cochainComplexMap_comp_cochainComplexRestrict φ f

/-- The components of `cochainComplexRestrictNatTrans` are the restriction maps
`cochainComplexRestrict`. -/
@[simp]
theorem cochainComplexRestrictNatTrans_app (φ : H →ₐc[R] K) (M : ComoduleCat.{u, v, max v w} R H) :
    (cochainComplexRestrictNatTrans φ).app M = cochainComplexRestrict.{u, v, w} M φ :=
  (rfl)

/-- The restriction maps on Hochschild cohomology along a bialgebra morphism `φ : H → K`, as a
natural transformation from `Hⁿ(H, -)` to `Hⁿ(K, -)` precomposed with corestriction along `φ`.
If `H` and `K` are flat over `R`, this is the restriction `Hⁿ(G, -) → Hⁿ(N, -)` in rational
cohomology for the homomorphism `N → G` corresponding to `φ`. -/
def cohomologyRestrictNatTrans (φ : H →ₐc[R] K) (n : ℕ) :
    cohomologyFunctor.{u, v, w} R H n ⟶
      ComoduleCat.corestrict φ.toCoalgHom ⋙ cohomologyFunctor.{u, v, w} R K n :=
  Functor.whiskerRight (cochainComplexRestrictNatTrans φ) _

/-- The components of `cohomologyRestrictNatTrans` are the restriction maps `cohomologyRestrict`. -/
@[simp]
theorem cohomologyRestrictNatTrans_app (φ : H →ₐc[R] K) (n : ℕ)
    (M : ComoduleCat.{u, v, max v w} R H) :
    (cohomologyRestrictNatTrans φ n).app M = cohomologyRestrict.{u, v, w} M φ n :=
  (rfl)

variable [Module.Flat R H] [Module.Flat R K] {X : ShortComplex (ComoduleCat.{u, v, max v w} R H)}
  (hX : X.ShortExact)

/-- **Restriction commutes with the connecting maps.** Let `φ : H → K` be a morphism of flat
bialgebras and `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` a short exact sequence of `H`-comodules, which stays short
exact after corestriction along `φ`. Then restricting along `φ` the connecting map
`Hⁱ(H, M₃) ⟶ Hʲ(H, M₁)` of the sequence gives the connecting map `Hⁱ(K, M₃) ⟶ Hʲ(K, M₁)` of the
corestricted sequence, for `i + 1 = j`. -/
@[reassoc]
theorem δ_comp_cohomologyRestrict (φ : H →ₐc[R] K) (i j : ℕ) (hij : i + 1 = j) :
    δ hX i j hij ≫ cohomologyRestrict.{u, v, w} X.X₁ φ j =
      cohomologyRestrict.{u, v, w} X.X₃ φ i ≫
        δ (hX.map_of_exact (ComoduleCat.corestrict φ.toCoalgHom)) i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (X.mapNatTrans (cochainComplexRestrictNatTrans φ))
    (map_cochainComplexFunctor_shortExact hX)
    (map_cochainComplexFunctor_shortExact
      (hX.map_of_exact (ComoduleCat.corestrict φ.toCoalgHom))) i j hij

end LongExactSequence

end

end TauCeti.Comodule.Cohomology
