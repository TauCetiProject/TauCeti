/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Second
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MeasurePi
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TotallyComplex

/-!
# Covolumes of rescaled lattices of rational vectors

Let `K` be a totally complex number field, `ι` a finite type of cardinality `n`, and
`P ∈ GL_ι(𝔸_{K,f})` a finite adelic matrix. Choose a complex embedding `φ_v` inducing each infinite
place `v` of `K` (for instance the embeddings of a CM type) and nonzero complex scales `c j v`. The
vectors `(c j v · φ_v(ξ j))_{j, v}` of `(ℂ^f)ⁿ`, for the `ξ ∈ Kⁿ` with `P ξ` integral at every
finite place, have a measurable strict fundamental domain of volume
`∏_{j, v} |c j v|² · ‖det P‖ · (2^{-r₂} √|d_K|) ^ n`.

## Method

Up to the measure preserving identification of the mixed space with `ℂ^f`
(`NumberField.IsTotallyComplex.exists_measurePreserving_mixedSpace`), these vectors are the image
of the lattice of infinite components `Matrix.GeneralLinearGroup.mixedLattice y` of the adelic
matrix `y = (1, P⁻¹)`, under the real linear map that multiplies the coordinate `(j, v)` by
`c j v` and conjugates it when `φ_v` is the conjugate of `v.embedding`. This map scales volumes by
`∏_{j, v} |c j v|²`, and the covolume of `mixedLattice y` is
`|det y|_𝔸⁻¹ · (2^{-r₂} √|d_K|) ^ n = ‖det P‖ · (2^{-r₂} √|d_K|) ^ n`
(`Matrix.GeneralLinearGroup.ideleNorm_det_mul_covolume_mixedLattice`). The fundamental domain is
the image of the parallelepiped of a basis of `mixedLattice y` (`ZSpan.map_fundamentalDomain`).

## Main results

* `Matrix.GeneralLinearGroup.exists_fundamentalDomain_mul_embedding_of_mulVec_mem_integralAdeles`:
  the rescaled lattice of rational vectors `ξ` with `P ξ` integral has a measurable strict
  fundamental domain of volume `∏_{j, v} |c j v|² · ‖det P‖ · (2^{-r₂} √|d_K|) ^ n`.

## References

This is the covolume computation `New.exists_fundamental_domain_classLattice` in
`src/Lib/General/NumberTheory/LatticeCovolumes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), used there
for `New.Filling.exists_fundamental_domain_freeLattice` in
`src/New/Spanning/Unfolding/CutoffIntegral.lean`. There it is stated for a CM field and its CM
type and proved by unfolding over `𝔸ⁿ / Kⁿ`; here it holds for every totally complex field and
every choice of embeddings, and is derived from the covolume of `mixedLattice`.
-/

public section

open IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
open scoped NumberField.AdeleRing

namespace Matrix.GeneralLinearGroup

open TauCeti.GlobalNumberFields InfiniteAdeleRing mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Rescaling and conjugating complex coordinates -/

/-- The `ℝ`-linear map `z ↦ c · z` or `z ↦ c · conj z` of `ℂ`, according to `b`. -/
private noncomputable def scaleConj (b : Bool) (c : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  (Algebra.lmul ℝ ℂ c).comp
    (if b then (Complex.conjAe.toLinearEquiv.toLinearMap : ℂ →ₗ[ℝ] ℂ) else LinearMap.id)

private theorem scaleConj_apply (b : Bool) (c z : ℂ) :
    scaleConj b c z = c * (if b then (starRingEnd ℂ) z else z) := by
  cases b <;> simp [scaleConj]

private theorem abs_det_scaleConj (b : Bool) (c : ℂ) :
    |LinearMap.det (scaleConj b c)| = ‖c‖ ^ 2 := by
  rw [scaleConj, LinearMap.det_comp, ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_mul,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
  cases b <;> simp [Complex.det_conjAe]

/-- The `ℝ`-linear map `(z j v) ↦ (scaleConj (b v) (c j v) (z j v))` of `ι → κ → ℂ`. -/
private noncomputable def scaleConjPi {κ : Type*} (b : κ → Bool) (c : ι → κ → ℂ) :
    (ι → κ → ℂ) →ₗ[ℝ] (ι → κ → ℂ) :=
  LinearMap.pi fun j ↦ (LinearMap.pi fun v ↦ (scaleConj (b v) (c j v)).comp
    (LinearMap.proj v)).comp (LinearMap.proj j)

private theorem scaleConjPi_apply {κ : Type*} (b : κ → Bool) (c : ι → κ → ℂ) (z : ι → κ → ℂ)
    (j : ι) (v : κ) : scaleConjPi b c z j v = scaleConj (b v) (c j v) (z j v) :=
  (rfl)

private theorem abs_det_scaleConjPi [Fintype ι] {κ : Type*} [Fintype κ] (b : κ → Bool)
    (c : ι → κ → ℂ) : |LinearMap.det (scaleConjPi b c)| = ∏ j, ∏ v, ‖c j v‖ ^ 2 := by
  rw [scaleConjPi, LinearMap.det_pi, Finset.abs_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [LinearMap.det_pi, Finset.abs_prod]
  exact Finset.prod_congr rfl fun v _ ↦ abs_det_scaleConj _ _

omit [NumberField K] in
/-- An embedding `φ` inducing the place `v` is `v.embedding` or its conjugate. -/
private theorem exists_ite_conj_embedding_eq {φ : K →+* ℂ} {v : InfinitePlace K}
    (hφ : InfinitePlace.mk φ = v) : ∃ b : Bool, ∀ x : K,
      (if b then (starRingEnd ℂ) (v.embedding x) else v.embedding x) = φ x := by
  rcases mk_eq_iff.1 (hφ.trans (mk_embedding v).symm) with h | h
  · exact ⟨false, fun x ↦ by simp [h]⟩
  · exact ⟨true, fun x ↦ by simp [← h, ComplexEmbedding.conjugate_coe_eq]⟩

/-! ### The adelic matrix `(1, P⁻¹)` -/

variable [Fintype ι] [DecidableEq ι]

/-- The adelic matrix `(1, P⁻¹)` with infinite component `1` and finite component `P⁻¹`. -/
private noncomputable def finiteFrame (P : GL ι 𝔸ᶠ[K]) : GL ι 𝔸[K] :=
  (TauCeti.prodEquivGL ι K∞ 𝔸ᶠ[K]).symm (1, P⁻¹)

private theorem map_fst_finiteFrame (P : GL ι 𝔸ᶠ[K]) :
    (finiteFrame P : Matrix ι ι 𝔸[K]).map (RingHom.fst K∞ 𝔸ᶠ[K]) = 1 := by
  rw [finiteFrame]
  have h := congrArg (fun g : GL ι K∞ ↦ (g : Matrix ι ι K∞))
    (TauCeti.unitsMap_fst_prodEquivGL_symm (n := ι) ((1 : GL ι K∞), P⁻¹))
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply,
    Units.val_one] using h

private theorem map_snd_finiteFrame (P : GL ι 𝔸ᶠ[K]) :
    map (RingHom.snd K∞ 𝔸ᶠ[K]) (finiteFrame P) = P⁻¹ := by
  rw [finiteFrame]
  exact TauCeti.unitsMap_snd_prodEquivGL_symm _

open scoped Classical in
private theorem mixedCoord_finiteFrame (P : GL ι 𝔸ᶠ[K]) (ξ : ι → K) :
    mixedCoord (finiteFrame P) ξ = fun j ↦ mixedEmbedding K (ξ j) := by
  rw [← mixedMulVec_mixedCoord (finiteFrame P) ξ, mixedMulVec_apply]
  have h1 : (finiteFrame P : Matrix ι ι 𝔸[K]).map (fun a ↦ ringEquiv_mixedSpace K a.1) = 1 := by
    have h := congrArg (fun M ↦ M.map (ringEquiv_mixedSpace K)) (map_fst_finiteFrame P)
    simp only [Matrix.map_map, RingHom.coe_fst, Function.comp_def] at h
    rw [h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1, Matrix.one_mulVec]

open scoped Classical in
/-- The points of `mixedLattice (finiteFrame P)` are the mixed embeddings of the rational vectors
`ξ` with `P ξ` integral. -/
private theorem mem_mixedLattice_finiteFrame_iff (P : GL ι 𝔸ᶠ[K]) {z : ι → mixedSpace K} :
    z ∈ mixedLattice (finiteFrame P) ↔ ∃ ξ : ι → K,
      (∀ i, ((P : Matrix ι ι 𝔸ᶠ[K]) *ᵥ fun j ↦ algebraMap K 𝔸ᶠ[K] (ξ j)) i ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K) ∧ (fun j ↦ mixedEmbedding K (ξ j)) = z := by
  simp only [mem_mixedLattice_iff, map_snd_finiteFrame, mem_frameLattice_iff, inv_inv,
    mixedCoord_finiteFrame]

private theorem det_finiteFrame (P : GL ι 𝔸ᶠ[K]) :
    det (finiteFrame P) = IdeleGroup.ofFiniteIdele (𝓞 K) K (det P⁻¹) := by
  refine Units.ext (Prod.ext ?_ ?_)
  · rw [IdeleGroup.coe_ofFiniteIdele, val_det_apply, ← RingHom.coe_fst, RingHom.map_det,
      RingHom.mapMatrix_apply, map_fst_finiteFrame, Matrix.det_one, RingHom.coe_fst]
  · rw [IdeleGroup.coe_ofFiniteIdele, ← map_snd_finiteFrame P, GeneralLinearGroup.map_det,
      Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_snd]

open scoped Classical in
/-- The covolume of the lattice of infinite components of `(1, P⁻¹)`. -/
private theorem covolume_mixedLattice_finiteFrame (P : GL ι 𝔸ᶠ[K]) :
    ZLattice.covolume (mixedLattice (finiteFrame P)) = ‖((det P : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K])‖ *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)|) ^ Fintype.card ι := by
  have h_norm := ideleNorm_det_mul_covolume_mixedLattice (finiteFrame P)
  rw [det_finiteFrame, map_inv, map_inv, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv,
    coe_ideleNorm_ofFiniteIdele] at h_norm
  have hpos : 0 < ‖((det P : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K])‖ := by
    rw [← coe_ideleNorm_ofFiniteIdele]
    exact coe_ideleNorm_pos _
  rw [← h_norm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

open scoped Classical in
/-- The image under a linear equivalence `T` of the span of a basis of
`mixedLattice (finiteFrame P)` consists of the images of the mixed embeddings of the rational
vectors `ξ` with `P ξ` integral. -/
private theorem mem_span_map_ofZLatticeBasis_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (P : GL ι 𝔸ᶠ[K]) (T : (ι → mixedSpace K) ≃ₗ[ℝ] W) (l : W) :
    l ∈ Submodule.span ℤ (Set.range (((Module.Free.chooseBasis ℤ
      (mixedLattice (finiteFrame P))).ofZLatticeBasis ℝ _).map T)) ↔
      ∃ ξ : ι → K, (∀ i, ((P : Matrix ι ι 𝔸ᶠ[K]) *ᵥ fun j ↦ algebraMap K 𝔸ᶠ[K] (ξ j)) i ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K) ∧ l = T fun j ↦ mixedEmbedding K (ξ j) := by
  rw [← ZSpan.map, Module.Basis.ofZLatticeBasis_span, Submodule.mem_map]
  simp only [mem_mixedLattice_finiteFrame_iff, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply]
  constructor
  · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    exact ⟨ξ, hξ, rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩

/-! ### The rescaled lattice -/

open scoped Classical in
/-- **The covolume of a rescaled lattice of rational vectors.** Let `K` be a totally complex
field, `P` an invertible finite adelic matrix, `φ v` a complex embedding inducing each infinite
place `v` and `c j v` nonzero complex scales. The vectors `(c j v · φ_v(ξ j))` for the `ξ ∈ Kⁿ`
with `P ξ` integral have a measurable strict fundamental domain of volume
`∏ |c|² · ‖det P‖ · (2^{-r₂} √|d_K|)ⁿ`. -/
theorem exists_fundamentalDomain_mul_embedding_of_mulVec_mem_integralAdeles [IsTotallyComplex K]
    (P : GL ι 𝔸ᶠ[K])
    (φ : InfinitePlace K → K →+* ℂ) (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (c : ι → InfinitePlace K → ℂ) (hc : ∀ j v, c j v ≠ 0) :
    ∃ F : Set (ι → InfinitePlace K → ℂ), MeasurableSet F ∧
      volume F = ENNReal.ofReal ((∏ j, ∏ v, ‖c j v‖ ^ 2) * ‖((det P : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K])‖ *
        ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)|) ^ Fintype.card ι) ∧
      ∀ z, ∃! l : {l : ι → InfinitePlace K → ℂ // ∃ ξ : ι → K,
          (∀ i, ((P : Matrix ι ι 𝔸ᶠ[K]) *ᵥ fun j ↦ algebraMap K 𝔸ᶠ[K] (ξ j)) i ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K) ∧
          l = fun j v ↦ c j v * φ v (ξ j)}, l.val + z ∈ F := by
  -- the measure preserving identification of the mixed spaces, and the rescaling
  obtain ⟨e₀, he₀, he₀_apply⟩ := IsTotallyComplex.exists_measurePreserving_mixedSpace (K := K)
  choose σ hσ using fun v ↦ exists_ite_conj_embedding_eq (hφ v)
  let e : (ι → mixedSpace K) ≃ₗ[ℝ] (ι → InfinitePlace K → ℂ) := .piCongrRight fun _ ↦ e₀
  let eM := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  -- `eM` is `e`, which applies `e₀` to each coordinate
  have heM : MeasurePreserving eM := volume_preserving_pi fun _ ↦ he₀
  have hdet : LinearMap.det (scaleConjPi σ c) ≠ 0 := by
    rw [← abs_ne_zero, abs_det_scaleConjPi]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ Finset.prod_ne_zero_iff.2 fun v _ ↦
      pow_ne_zero 2 (norm_ne_zero_iff.2 (hc j v))
  let T := e.trans ((scaleConjPi σ c).equivOfDetNeZero hdet)
  have hTe : (T : _ → _) = scaleConjPi σ c ∘ eM := by
    funext x
    simp only [T, LinearEquiv.trans_apply, LinearEquiv.ofIsUnitDet_apply, Function.comp_apply,
      eM, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquiv']
  have hT (ξ : ι → K) : T (fun j ↦ mixedEmbedding K (ξ j)) = fun j v ↦ c j v * φ v (ξ j) := by
    funext j v
    rw [hTe, Function.comp_apply, scaleConjPi_apply]
    simp only [eM, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquiv', e, LinearEquiv.piCongrRight_apply, he₀_apply,
      scaleConj_apply, hσ]
  -- the image under `T` of the fundamental domain of a basis of `mixedLattice (1, P⁻¹)`
  let L := mixedLattice (finiteFrame P)
  let b₀ := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hmem (l : ι → InfinitePlace K → ℂ) := mem_span_map_ofZLatticeBasis_iff P T l
  simp only [hT] at hmem
  refine ⟨ZSpan.fundamentalDomain (b₀.map T), ZSpan.fundamentalDomain_measurableSet _, ?_,
    fun z ↦ (Equiv.subtypeEquivRight hmem).existsUnique_congr_right.1
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain (b₀.map T) z)⟩
  have : (volume : Measure (ι → InfinitePlace K → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hvol : volume (eM '' ZSpan.fundamentalDomain b₀) = ENNReal.ofReal (ZLattice.covolume L) := by
    rw [MeasurableEquiv.image_eq_preimage_symm,
      (MeasurePreserving.symm eM heM).measure_preimage_equiv,
      ZLattice.covolume_eq_measure_fundamentalDomain L volume
        (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume)]
    exact (ofReal_measureReal (ZSpan.fundamentalDomain_isBounded b₀).measure_lt_top.ne).symm
  rw [← ZSpan.map_fundamentalDomain, hTe, Set.image_comp, Measure.addHaar_image_linearMap,
    abs_det_scaleConjPi, hvol, covolume_mixedLattice_finiteFrame,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end Matrix.GeneralLinearGroup
