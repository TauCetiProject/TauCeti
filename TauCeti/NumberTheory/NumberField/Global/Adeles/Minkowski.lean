/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar

/-!
# Minkowski's first theorem over the adeles

Let `K` be a number field with `r₁` real and `r₂` complex places and discriminant `d_K`, let `ι`
be a finite type and `y ∈ GL_ι(𝔸_K)`. Let `U ⊆ 𝔸_K` be the *box of radius `1`*: the adeles whose
components at the infinite places have absolute value less than `1` and whose finite part lies in
the integral finite adeles `Ô`. Minkowski's first theorem, in the counting form, bounds the idele
norm of `det y` by the number of rational vectors `ξ ∈ K^ι` with `y⁻¹ ξ ∈ U^ι`:
`|det y|_𝔸 ≤ (2 ^ (r₁ + r₂) √|d_K|) ^ #ι · #{ξ ∈ K^ι | y⁻¹ ξ ∈ U^ι}`. In particular a nonzero such
`ξ` exists as soon as `|det y|_𝔸 > (2 ^ (r₁ + r₂) √|d_K|) ^ #ι`. For a totally complex field with
`f = r₂` places the constant is `(2 ^ f √|d_K|) ^ #ι = (2 rd_K) ^ (f #ι)`, with
`rd_K = |d_K| ^ (1 / [K : ℚ])` the root discriminant.

The proof is Blichfeldt's argument. For a Haar measure `μ` on `𝔸_K^ι` and a measurable set `S`,
some translate `S - v` contains at least `|det y| μ(S) / covol(K^ι)` points of `y⁻¹ K^ι`
(`Matrix.GeneralLinearGroup.exists_ideleNorm_det_mul_measure_le_mul_encard`), by Blichfeldt's
principle with multiplicity for the fundamental domain `(F × Ô)^ι` of `K^ι`
(`MeasureTheory.IsAddFundamentalDomain.exists_measure_le_mul_encard`) and the scaling of Haar
measure by `y` (`MeasureTheory.Measure.addHaar_smul_adeleRing`). For `S` the power of the box of
radius `1 / 2`, two such points differ by a point of `y⁻¹ K^ι` in the box of radius `1`. The box
of radius `1 / 2` has volume at least `2 ^ -(r₁ + r₂) / √|d_K|` times the covolume of `K`
(`TauCeti.GlobalNumberFields.measure_adeleFundamentalDomain_le`), computed from Mathlib's volume
of `NumberField.mixedEmbedding.convexBodyLT`.

## Main results

* `TauCeti.GlobalNumberFields.measure_setOf_forall_norm_lt_and_mem_integralAdeles`: the measure
  of the box of radius `r`.
* `Matrix.GeneralLinearGroup.exists_ideleNorm_det_mul_measure_le_mul_encard`: Blichfeldt's
  principle for the rational vectors in the adeles.
* `Matrix.GeneralLinearGroup.ideleNorm_det_le_mul_encard`: Minkowski's first theorem as a count.
* `Matrix.GeneralLinearGroup.exists_ne_zero_inv_mulVec_mem`: Minkowski's first theorem.

## References

* E. Bombieri and J. Vaaler, *On Siegel's lemma*, Invent. Math. 73 (1983), 11–32.
* H. F. Blichfeldt, *A new principle in the geometry of numbers, with some applications*,
  Trans. Amer. Math. Soc. 15 (1914), 227–235.
* The counting form and its proof by Blichfeldt's argument for the box of radius `1 / 2` follow
  `New.minkowski_first`, `New.lintegral_encard_rat_points` and `New.exists_ne_zero_inv_mulVec_mem`
  in `src/Lib/Adelic/Reduction/MinkowskiTheorems.lean` of [ShortProof], the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for CM fields with a constant
  involving `π`. Here the unfolding goes through a fundamental domain rather than a quotient
  measure, and the statement holds for every number field.
-/

public section

noncomputable section

open IsDedekindDomain NumberField MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise

namespace NumberField.InfiniteAdeleRing

variable {K : Type*} [Field K]

/-- An infinite adele lies in the box `convexBodyLT K f` of the mixed space exactly when its
component at every infinite place `w` has absolute value less than `f w`. -/
theorem ringEquiv_mixedSpace_mem_convexBodyLT_iff (f : InfinitePlace K → ℝ≥0) (x : K∞) :
    ringEquiv_mixedSpace K x ∈ mixedEmbedding.convexBodyLT K f ↔ ∀ w, ‖x w‖ < f w := by
  simp only [ringEquiv_mixedSpace_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    mem_ball_zero_iff, forall_const, Subtype.forall]
  refine ⟨fun ⟨hr, hc⟩ w ↦ ?_, fun h ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · by_cases hw : w.IsReal
    · simpa [(InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _)] using hr w hw
    · simpa [(InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _)] using hc w (InfinitePlace.not_isReal_iff_isComplex.mp hw)
  · simpa [(InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _)] using h w
  · simpa [(InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _)] using h w

end NumberField.InfiniteAdeleRing

namespace TauCeti.GlobalNumberFields

open InfiniteAdeleRing

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- **The measure of the box of radius `r`.** For Lebesgue measure on the mixed space, transported
to the infinite adeles, and any s-finite measure `μ` on the finite adeles, the adeles whose
components at the infinite places have absolute value less than `r` and whose finite part is
integral form a set of measure `2 ^ r₁ π ^ r₂ r ^ [K : ℚ] μ(Ô)`. -/
theorem measure_setOf_forall_norm_lt_and_mem_integralAdeles (μ : Measure 𝔸ᶠ[K]) [SFinite μ]
    (r : ℝ≥0) :
    ((volume.map (ringEquiv_mixedSpace K).symm).prod μ)
        {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} =
      mixedEmbedding.convexBodyLTFactor K * r ^ Module.finrank ℚ K *
        μ (FiniteAdeleRing.integralAdeles (𝓞 K) K) := by
  have hbox : {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} =
      (ringEquiv_mixedSpace K ⁻¹' mixedEmbedding.convexBodyLT K fun _ ↦ r) ×ˢ
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
    ext a
    exact (and_congr_left' (ringEquiv_mixedSpace_mem_convexBodyLT_iff _ a.1)).symm
  have hC : MeasurableSet (mixedEmbedding.convexBodyLT K fun _ ↦ r) :=
    ((isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).prod
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball)).measurableSet
  rw [hbox, Measure.prod_prod, Measure.map_apply (continuous_ringEquiv_mixedSpace_symm K).measurable
    (hC.preimage (continuous_ringEquiv_mixedSpace K).measurable), Set.preimage_preimage]
  simp only [RingEquiv.apply_symm_apply, Set.preimage_id', mixedEmbedding.convexBodyLT_volume,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ENNReal.coe_pow]

/-- The box of radius `r`, of adeles whose components at the infinite places have absolute value
less than `r` and whose finite part is integral, is open. -/
theorem isOpen_setOf_forall_norm_lt_and_mem_integralAdeles (r : ℝ) :
    IsOpen {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun w ↦ isOpen_lt
    ((continuous_apply w).comp (continuous_fst (X := K∞) (Y := 𝔸ᶠ[K]))).norm
    continuous_const).inter ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage
      (continuous_snd (X := K∞) (Y := 𝔸ᶠ[K])))

open scoped Classical in
/-- **The covolume of `K` against the box of radius `1 / 2`.** For Lebesgue measure on the mixed
space, transported to the infinite adeles, and any s-finite measure on the finite adeles, the
fundamental domain `F × Ô` of `K` has measure at most `2 ^ (r₁ + r₂) √|d_K|` times that of the box
of radius `1 / 2`. -/
theorem measure_adeleFundamentalDomain_le (μ : Measure 𝔸ᶠ[K]) [SFinite μ] :
    ((volume.map (ringEquiv_mixedSpace K).symm).prod μ) (adeleFundamentalDomain K) ≤
      2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ *
        ((volume.map (ringEquiv_mixedSpace K).symm).prod μ) {a : 𝔸[K] |
          (∀ w, ‖a.1 w‖ < 2⁻¹) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
  -- `[K : ℚ] = (r₁ + r₂) + r₂`, and `2 ^ (r₁ + r₂)` cancels against `2⁻¹ ^ (r₁ + r₂)`
  have h2 : (2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) *
      2⁻¹ ^ Fintype.card (InfinitePlace K) = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hd : (2⁻¹ : ℝ≥0∞) ^ Module.finrank ℚ K =
      2⁻¹ ^ Fintype.card (InfinitePlace K) * 2⁻¹ ^ InfinitePlace.nrComplexPlaces K := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, two_mul, ← add_assoc, pow_add,
      ← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [← NNReal.coe_ofNat, ← NNReal.coe_inv, measure_adeleFundamentalDomain,
    measure_setOf_forall_norm_lt_and_mem_integralAdeles, ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_ofNat, hd]
  have key : (2⁻¹ : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊ *
      μ (FiniteAdeleRing.integralAdeles (𝓞 K) K) =
      2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ *
        (2⁻¹ ^ Fintype.card (InfinitePlace K) * 2⁻¹ ^ InfinitePlace.nrComplexPlaces K *
          μ (FiniteAdeleRing.integralAdeles (𝓞 K) K)) :=
    calc _ = (2 ^ Fintype.card (InfinitePlace K) * 2⁻¹ ^ Fintype.card (InfinitePlace K)) *
          (2⁻¹ ^ InfinitePlace.nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊ *
            μ (FiniteAdeleRing.integralAdeles (𝓞 K) K)) := by rw [h2, one_mul]
      _ = _ := by ring
  rw [key, mul_assoc (mixedEmbedding.convexBodyLTFactor K : ℝ≥0∞)]
  exact mul_le_mul_right (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.mpr
    (mixedEmbedding.one_le_convexBodyLTFactor K))) _

end TauCeti.GlobalNumberFields

namespace Matrix.GeneralLinearGroup

open TauCeti.GlobalNumberFields InfiniteAdeleRing

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Blichfeldt's principle for the rational vectors in the adeles.** For a Haar measure `μ` on
`𝔸_K^ι`, `y ∈ GL_ι(𝔸_K)` and a measurable set `S` of finite measure, some translate by `v ∈ 𝔸_K^ι`
satisfies `|det y| μ(S) ≤ μ((F × Ô)^ι) · #{ξ ∈ K^ι | y⁻¹ (ξ + v) ∈ S}`, where `(F × Ô)^ι` is the
fundamental domain of `K^ι` of `TauCeti.GlobalNumberFields.adeleFundamentalDomain`. -/
theorem exists_ideleNorm_det_mul_measure_le_mul_encard (μ : Measure (ι → 𝔸[K]))
    [μ.IsAddHaarMeasure] (y : GL ι 𝔸[K]) {S : Set (ι → 𝔸[K])} (hS : MeasurableSet S)
    (hS' : μ S ≠ ∞) :
    ∃ v : ι → 𝔸[K], ((ideleNorm (det y) : ℝ≥0) : ℝ≥0∞) * μ S ≤
      μ (Set.univ.pi fun _ ↦ adeleFundamentalDomain K) *
        {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v) ∈
          S}.encard := by
  -- the translate `y S`, of measure `|det y| μ(S)`
  set t : Set (ι → 𝔸[K]) := (fun v ↦ ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ v) ⁻¹' S
  have hμt : μ t = ideleNorm (det y) * μ S := by
    have : t = y • S := by
      rw [← Set.preimage_smul_inv]
      simp only [Units.smul_def, Matrix.smul_eq_mulVec, t]
    rw [this, Measure.addHaar_smul_adeleRing]
  have ht : MeasurableSet t :=
    hS.preimage (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  -- the lattice `K^ι` and its fundamental domain `(F × Ô)^ι`
  set Γ := AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K
  have hΓ (g : Γ) : ∃ ξ : ι → K, algebraMap K 𝔸[K] ∘ ξ = g := by
    choose ξ hξ using fun i ↦ RingHom.mem_range.mp (g.property i (Set.mem_univ i))
    exact ⟨ξ, funext hξ⟩
  choose c hc using hΓ
  have hc_inj : Function.Injective c := fun g g' h ↦ Subtype.ext (by rw [← hc g, ← hc g', h])
  have : Countable Γ := hc_inj.countable
  have hF := isAddFundamentalDomain_pi_adeleFundamentalDomain K μ
  obtain ⟨v, -, hv⟩ := hF.exists_measure_le_mul_encard ht (hF.measure_ne_zero (NeZero.ne μ))
    (by rw [hμt]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hS')
  refine ⟨v, hμt ▸ hv |>.trans ?_⟩
  -- a point `g` of `Γ` with `g + v ∈ y S` is `ξ ∈ K^ι` with `y⁻¹ (ξ + v) ∈ S`
  gcongr
  refine Set.encard_le_encard_of_injOn (fun g hg ↦ ?_) hc_inj.injOn
  simpa only [Set.mem_ofPred_eq, hc, AddSubgroup.vadd_def, vadd_eq_add, t, Set.mem_preimage]
    using hg

/-- Two rational vectors `ξ, ξ₀` with `y⁻¹ (ξ + v)` and `y⁻¹ (ξ₀ + v)` in the box of radius `1 / 2`
differ by a rational vector `ξ - ξ₀` with `y⁻¹ (ξ - ξ₀)` in the box of radius `1`; so the first
set of rational vectors is no larger than the second. -/
private lemma encard_setOf_inv_mulVec_add_mem_halfBox_le (y : GL ι 𝔸[K]) (v : ι → 𝔸[K]) :
    {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v) ∈
      Set.univ.pi fun _ ↦ {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 2⁻¹) ∧
        a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}}.encard ≤
    {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
      Set.univ.pi fun _ ↦ {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 1) ∧
        a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}}.encard := by
  obtain h | ⟨ξ₀, hξ₀⟩ := Set.eq_empty_or_nonempty {ξ : ι → K |
    ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v) ∈
      Set.univ.pi fun _ ↦ {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 2⁻¹) ∧
        a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}}
  · rw [h, Set.encard_empty]
    exact zero_le
  refine Set.encard_le_encard_of_injOn (f := (· - ξ₀)) (fun ξ hξ i _ ↦ ?_)
    sub_left_injective.injOn
  obtain ⟨h1, h1f⟩ := hξ i (Set.mem_univ i)
  obtain ⟨h2, h2f⟩ := hξ₀ i (Set.mem_univ i)
  have hdiff : algebraMap K 𝔸[K] ∘ (ξ - ξ₀) =
      (algebraMap K 𝔸[K] ∘ ξ + v) - (algebraMap K 𝔸[K] ∘ ξ₀ + v) := by
    rw [add_sub_add_right_eq_sub]
    ext1 j
    simp
  simp only [hdiff, Matrix.mulVec_sub, Pi.sub_apply]
  refine ⟨fun w ↦ ?_, by rw [AdeleRing.snd_sub]; exact sub_mem h1f h2f⟩
  rw [AdeleRing.fst_sub, Pi.sub_apply]
  calc _ ≤ _ := norm_sub_le _ _
    _ < 2⁻¹ + 2⁻¹ := add_lt_add (h1 w) (h2 w)
    _ = 1 := by norm_num

/-- **Minkowski's first theorem over the adeles, as a count.** For `y ∈ GL_ι(𝔸_K)`, the idele
norm `|det y|_𝔸` is at most `(2 ^ (r₁ + r₂) √|d_K|) ^ #ι` times the number of `ξ ∈ K^ι` such
that every entry of `y⁻¹ ξ` has absolute value less than `1` at every infinite place and is
integral at every finite place. -/
theorem ideleNorm_det_le_mul_encard (y : GL ι 𝔸[K]) :
    ((ideleNorm (det y) : ℝ≥0) : ℝ≥0∞) ≤
      ((2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊) ^ Fintype.card ι *
        {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
          Set.univ.pi fun _ ↦ {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 1) ∧
            a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}}.encard := by
  classical
  set N := {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
    Set.univ.pi fun _ ↦ {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 1) ∧
      a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}}.encard
  -- a Haar measure on `𝔸^ι`: Lebesgue measure at infinity, any Haar measure at the finite places
  set μf : Measure 𝔸ᶠ[K] := Measure.addHaar
  have : (volume.map (ringEquiv_mixedSpace K).symm).IsAddHaarMeasure :=
    (ringEquiv_mixedSpace K).symm.toAddEquiv.isAddHaarMeasure_map _
      (continuous_ringEquiv_mixedSpace_symm K) (continuous_ringEquiv_mixedSpace K)
  have : SigmaFinite ((volume.map (ringEquiv_mixedSpace K).symm).prod μf) := inferInstance
  have : (Measure.pi fun _ : ι ↦
      (volume.map (ringEquiv_mixedSpace K).symm).prod μf).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  set μA : Measure 𝔸[K] := (volume.map (ringEquiv_mixedSpace K).symm).prod μf
  -- the box `B` of radius `1 / 2` and its power `S = B^ι`
  set B : Set 𝔸[K] := {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 2⁻¹) ∧
    a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}
  have hS : MeasurableSet (Set.univ.pi fun _ : ι ↦ B) := (isOpen_set_pi Set.finite_univ
    fun _ _ ↦ isOpen_setOf_forall_norm_lt_and_mem_integralAdeles K _).measurableSet
  have hB : μA B ≠ 0 ∧ μA B ≠ ∞ := by
    simp only [B]
    rw [← NNReal.coe_ofNat, ← NNReal.coe_inv, measure_setOf_forall_norm_lt_and_mem_integralAdeles]
    have hÔ := FiniteAdeleRing.isCompact_integralAdeles.measure_lt_top (μ := μf)
    refine ⟨mul_ne_zero (mul_ne_zero
      (ENNReal.coe_ne_zero.mpr (mixedEmbedding.convexBodyLTFactor_ne_zero K)) (by simp))
      ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).measure_ne_zero μf ⟨0, zero_mem _⟩),
      by finiteness⟩
  obtain ⟨v, hv⟩ := exists_ideleNorm_det_mul_measure_le_mul_encard _ y hS (by
    rw [Measure.pi_pi (fun _ : ι ↦ μA), Finset.prod_const]
    exact ENNReal.pow_ne_top hB.2)
  -- cancel `μ(B^ι) = μA(B) ^ #ι` from `|det y| μ(B^ι) ≤ μA(F × Ô) ^ #ι · #{ξ | y⁻¹ (ξ + v) ∈ B^ι}`
  refine (ENNReal.mul_le_mul_iff_left (pow_ne_zero (Fintype.card ι) hB.1)
    (ENNReal.pow_ne_top hB.2)).mp ?_
  rw [Measure.pi_pi (fun _ : ι ↦ μA), Measure.pi_pi (fun _ : ι ↦ μA), Finset.prod_const,
    Finset.prod_const, Finset.card_univ] at hv
  calc _ ≤ _ := hv
    _ ≤ (2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ * μA B) ^ Fintype.card ι *
        N := by
      gcongr
      · exact measure_adeleFundamentalDomain_le K μf
      · exact encard_setOf_inv_mulVec_add_mem_halfBox_le y v
    _ = _ := by ring

/-- **Minkowski's first theorem over the adeles.** If `|det y|_𝔸 > (2 ^ (r₁ + r₂) √|d_K|) ^ #ι`,
there is a nonzero `ξ ∈ K^ι` such that every entry of `y⁻¹ ξ` has absolute value less than `1` at
every infinite place and is integral at every finite place. -/
theorem exists_ne_zero_inv_mulVec_mem (y : GL ι 𝔸[K])
    (h : (2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊) ^ Fintype.card ι <
      (ideleNorm (det y) : ℝ≥0)) :
    ∃ ξ : ι → K, ξ ≠ 0 ∧ ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
      Set.univ.pi fun _ ↦ {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 1) ∧
        a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
  -- more than one `ξ`, among them `0`, has `y⁻¹ ξ` in the box
  have h1 : 1 < {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
      Set.univ.pi fun _ ↦ {a : 𝔸[K] | (∀ w, ‖a.1 w‖ < 1) ∧
        a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}}.encard := by
    by_contra! hN
    refine (ENNReal.coe_lt_coe.mpr h).not_ge ?_
    calc _ ≤ _ := ideleNorm_det_le_mul_encard y
      _ ≤ ((2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊) ^
          Fintype.card ι * 1 := by gcongr; exact_mod_cast hN
      _ = _ := by push_cast; rw [mul_one]
  obtain ⟨ξ, hξ, hne⟩ := Set.exists_ne_of_one_lt_encard h1 0
  exact ⟨ξ, hne, hξ⟩

end Matrix.GeneralLinearGroup
