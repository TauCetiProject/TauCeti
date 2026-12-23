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
(`Matrix.GeneralLinearGroup.ideleNorm_det_mul_covolume_mixedLattice`).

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

/-! ### Strict fundamental domains of lattices -/

/-- A full lattice `L` of a finite-dimensional real space with an additive Haar measure `μ` has a
measurable strict fundamental domain of measure the covolume of `L`. -/
private theorem exists_fundamentalDomain_zLattice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ F : Set V, MeasurableSet F ∧ μ F = ENNReal.ofReal (ZLattice.covolume L μ) ∧
      ∀ x, ∃! l : L, (l : V) + x ∈ F := by
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (Set.range b) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L
  refine ⟨ZSpan.fundamentalDomain b, ZSpan.fundamentalDomain_measurableSet b, ?_, fun x ↦ ?_⟩
  · rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ)]
    exact (ofReal_measureReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne).symm
  · have h := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    rw [hspan] at h
    simpa only [Submodule.vadd_def, vadd_eq_add] using h

/-- The image under a linear equivalence `T` of a strict fundamental domain of `L` is a strict
fundamental domain of the points `l` with `T⁻¹ l ∈ L`. -/
private theorem existsUnique_add_mem_image {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V ≃ₗ[ℝ] W) {L : Submodule ℤ V} {p : W → Prop}
    (hp : ∀ l, p l ↔ T.symm l ∈ L) {F : Set V} (hF : ∀ x, ∃! l : L, (l : V) + x ∈ F) (z : W) :
    ∃! l : {l // p l}, l.val + z ∈ T '' F := by
  obtain ⟨⟨v, hv⟩, hvF, huniq⟩ := hF (T.symm z)
  refine ⟨⟨T v, (hp _).2 (by rwa [LinearEquiv.symm_apply_apply])⟩, ⟨v + T.symm z, hvF, ?_⟩, ?_⟩
  · rw [map_add, LinearEquiv.apply_symm_apply]
  · rintro ⟨l, hl⟩ ⟨w, hw, hwl⟩
    have h : T.symm l + T.symm z = w := by
      rw [← map_add, ← hwl, LinearEquiv.symm_apply_apply]
    have h1 := huniq ⟨T.symm l, (hp l).1 hl⟩ (show T.symm l + T.symm z ∈ F by rw [h]; exact hw)
    refine Subtype.ext ?_
    have h2 : T.symm l = v := congrArg Subtype.val h1
    change l = T v
    rw [← h2, LinearEquiv.apply_symm_apply]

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
    simp only [Matrix.map_map] at h
    rw [show (fun a : 𝔸[K] ↦ ringEquiv_mixedSpace K a.1) =
      (ringEquiv_mixedSpace K) ∘ (RingHom.fst K∞ 𝔸ᶠ[K]) from rfl, h]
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
  · rw [IdeleGroup.coe_ofFiniteIdele, val_det_apply]
    change RingHom.fst _ _ (finiteFrame P : Matrix ι ι 𝔸[K]).det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_fst_finiteFrame, Matrix.det_one]
  · rw [IdeleGroup.coe_ofFiniteIdele, val_det_apply, val_det_apply]
    change RingHom.snd _ _ (finiteFrame P : Matrix ι ι 𝔸[K]).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← map_snd_finiteFrame P]
    rfl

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
  choose b hb using fun v ↦ exists_ite_conj_embedding_eq (hφ v)
  let e : (ι → mixedSpace K) ≃ₗ[ℝ] (ι → InfinitePlace K → ℂ) := .piCongrRight fun _ ↦ e₀
  let eM := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have heM : MeasurePreserving eM := volume_preserving_pi fun _ ↦ he₀
  have hdet : LinearMap.det (scaleConjPi b c) ≠ 0 := by
    rw [← abs_ne_zero, abs_det_scaleConjPi]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ Finset.prod_ne_zero_iff.2 fun v _ ↦
      pow_ne_zero 2 (norm_ne_zero_iff.2 (hc j v))
  let T := e.trans ((scaleConjPi b c).equivOfDetNeZero hdet)
  have hT (ξ : ι → K) : T (fun j ↦ mixedEmbedding K (ξ j)) = fun j v ↦ c j v * φ v (ξ j) := by
    funext j v
    change scaleConjPi b c (fun j ↦ e₀ (mixedEmbedding K (ξ j))) j v = _
    rw [scaleConjPi_apply, he₀_apply, scaleConj_apply, hb]
  -- the image of a fundamental domain of `mixedLattice (1, P⁻¹)`
  obtain ⟨F₀, hF₀, hvol, hF⟩ := exists_fundamentalDomain_zLattice volume
    (mixedLattice (finiteFrame P))
  refine ⟨T '' F₀, ?_, ?_, existsUnique_add_mem_image T (fun l ↦ ?_) hF⟩
  · rw [LinearEquiv.image_eq_preimage_symm]
    exact (LinearEquiv.toContinuousLinearEquiv T.symm).continuous.measurable hF₀
  · have : (volume : Measure (ι → InfinitePlace K → ℂ)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure _
    have hvol_e : volume (eM '' F₀) = volume F₀ := by
      rw [MeasurableEquiv.image_eq_preimage_symm]
      exact (MeasurePreserving.symm eM heM).measure_preimage_equiv F₀
    rw [show (T : _ → _) '' F₀ = scaleConjPi b c '' (eM '' F₀) by rw [Set.image_image]; rfl,
      Measure.addHaar_image_linearMap, abs_det_scaleConjPi, hvol_e, hvol,
      covolume_mixedLattice_finiteFrame, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  · rw [mem_mixedLattice_finiteFrame_iff]
    refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
    rw [← hT, eq_comm, LinearEquiv.eq_symm_apply]

end Matrix.GeneralLinearGroup
