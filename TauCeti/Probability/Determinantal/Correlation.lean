/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Ensemble
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Data.Fin.Sum

/-!
# Correlation functions of finite determinantal ensembles

Let `φ₁, …, φₙ` be orthonormal in `L²(μ)` and `K = finiteRankKernel φ` the kernel of the
orthogonal projection onto their span. The labelled determinantal ensemble has density
`det [K (xᵢ, xⱼ)] / n!` with respect to `μ^⊗n`. Integrating out all but `k` of its coordinates
with Gaudin's lemma shows that its `k`-point correlation function is the `k × k` kernel
determinant `det [K (yᵢ, yⱼ)]`. Orthogonal polynomial ensembles, such as the eigenvalues of the
GUE, are of this form.

## Main statements

* `TauCeti.descFactorial_mul_lintegral_comp_determinantalEnsemble`: for an injective choice
  `a` of `k` labels, `n (n - 1) ⋯ (n - k + 1) 𝔼 f (x ∘ a) = ∫ f(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)`.
* `TauCeti.map_comp_determinantalEnsemble`: the same statement for laws; the particles `x ∘ a`
  have density `det [K (yᵢ, yⱼ)] / (n (n - 1) ⋯ (n - k + 1))`.
* `TauCeti.lintegral_sum_embedding_comp_determinantalEnsemble`: summing over all injective
  choices of `k` labels gives `𝔼 ∑ₐ f (x ∘ a) = ∫ f(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)` for every `k`;
  for `k > n` both sides vanish.
* `TauCeti.isDeterminantal_determinantalEnsemble`: the point measure `∑ᵢ δ_{xᵢ}` of the
  ensemble is a determinantal point process with kernel `K` with respect to `μ`.

The last statement reads factorial count moments as sums over injective choices of labels, by
`TauCeti.PointMeasure.factorialCountMoment_ofTuple`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Lemma 3.2.2 and §4.2.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Lemma 4.5.1 and
  Exercise 4.5.2.
-/

public section

noncomputable section

open MeasureTheory Matrix Finset Function
open scoped ENNReal ComplexOrder

namespace TauCeti

section Ensemble

variable {ι E 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [MeasurableSpace E]
  {μ : Measure E} [SigmaFinite μ] {φ : ι → E → 𝕜}

/-- Integrating a function of the particles with labels `a` against the labelled ensemble: after
completing `a` to a bijection, the remaining `n - k` particles integrate the kernel determinant
of the appended tuple, divided by `n!`. -/
private theorem lintegral_comp_determinantalEnsemble_eq (hφ : ∀ i, AEMeasurable (φ i) μ)
    {k : ℕ} (a : Fin k ↪ ι) {f : (Fin k → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (x ∘ a) ∂determinantalEnsemble μ φ =
      ∫⁻ y, ∫⁻ w, ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix
        (Fin.append y w) (Fin.append y w)).det) * ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ * f y
        ∂Measure.pi (fun _ : Fin (Fintype.card ι - k) ↦ μ) ∂Measure.pi fun _ ↦ μ := by
  obtain ⟨l, e, he⟩ := a.exists_equiv_sum_fin
  obtain rfl : l = Fintype.card ι - k := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hea (p : Fin k) : e.symm (a p) = Sum.inl p := by rw [← he, Equiv.symm_apply_apply]
  -- The labelled configuration as the chosen particles and the remaining ones.
  let T := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin (Fintype.card ι - k) ↦ E
    ).symm.trans (MeasurableEquiv.piCongrLeft (fun _ ↦ E) e)
  have hT : MeasurePreserving T ((Measure.pi fun _ : Fin k ↦ μ).prod
      (Measure.pi fun _ : Fin (Fintype.card ι - k) ↦ μ)) (Measure.pi fun _ : ι ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ ↦ μ) e).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ ↦ μ)
  have hTe (y : Fin k → E) (w : Fin (Fintype.card ι - k) → E) :
      T (y, w) = Fin.append y w ∘ (e.symm.trans finSumFinEquiv) := by
    ext i
    obtain ⟨s, rfl⟩ := e.surjective i
    simp only [T, MeasurableEquiv.coe_trans, Function.comp_apply,
      MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.piCongrLeft_apply_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases s <;> simp
  have hdens_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (determinantalDensity φ x))
      (Measure.pi fun _ : ι ↦ μ) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_determinantalDensity hφ)
  have hfa : Measurable fun x : ι → E ↦ f (x ∘ a) :=
    hf.comp (measurable_pi_iff.2 fun p ↦ measurable_pi_apply (a p))
  have hprod : AEMeasurable (fun z ↦ ((fun x ↦ ENNReal.ofReal (determinantalDensity φ x)) *
      fun x ↦ f (x ∘ a)) (T z)) ((Measure.pi fun _ : Fin k ↦ μ).prod
        (Measure.pi fun _ : Fin (Fintype.card ι - k) ↦ μ)) :=
    (hdens_ae.mul hfa.aemeasurable).comp_quasiMeasurePreserving hT.quasiMeasurePreserving
  rw [determinantalEnsemble_def, lintegral_withDensity_eq_lintegral_mul₀ hdens_ae
      hfa.aemeasurable, ← hT.lintegral_comp_emb T.measurableEmbedding, lintegral_prod _ hprod]
  refine lintegral_congr fun y ↦ lintegral_congr fun w ↦ ?_
  have hya : (Fin.append y w ∘ (e.symm.trans finSumFinEquiv)) ∘ a = y := by
    ext p
    simp [hea]
  rw [Pi.mul_apply, hTe, hya, determinantalDensity_comp_equiv,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- **The `k`-point marginals of a finite determinantal ensemble.** Let `φ` be an orthonormal
family of `n` square-integrable functions and `a` an injective choice of `k` labels. Then
`n (n - 1) ⋯ (n - k + 1) 𝔼 f (x ∘ a) = ∫ f(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)` for every measurable
`f ≥ 0`, where `K = finiteRankKernel φ`: the particles with labels `a` have joint density
`det [K (yᵢ, yⱼ)] / (n (n - 1) ⋯ (n - k + 1))`. -/
theorem descFactorial_mul_lintegral_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {k : ℕ}
    (a : Fin k ↪ ι) {f : (Fin k → E) → ℝ≥0∞} (hf : Measurable f) :
    (Fintype.card ι).descFactorial k * ∫⁻ x, f (x ∘ a) ∂determinantalEnsemble μ φ =
      ∫⁻ y, f y * ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det)
        ∂Measure.pi fun _ ↦ μ := by
  set n := Fintype.card ι
  have hk : k ≤ n := by simpa using Fintype.card_le_of_embedding a
  rw [lintegral_comp_determinantalEnsemble_eq (fun i ↦ (hφ i).aemeasurable) a hf,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun y ↦ ?_
  -- Gaudin's lemma integrates out the remaining `n - k` particles.
  simp only [mul_assoc]
  rw [lintegral_mul_const'' _ (aemeasurable_ofReal_re_det_submatrix_finiteRankKernel_append
      (fun i ↦ (hφ i).aestronglyMeasurable) y (n - k)),
    lintegral_ofReal_re_det_submatrix_finiteRankKernel_append hφ horth y, Nat.descFactorial_self]
  have hn : (n.factorial : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)
  set d := ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det)
  calc (n.descFactorial k : ℝ≥0∞) * ((n - k).factorial * d * ((n.factorial : ℝ≥0∞)⁻¹ * f y))
      = ((n - k).factorial * n.descFactorial k : ℕ) * (n.factorial : ℝ≥0∞)⁻¹ * (f y * d) := by
        push_cast
        ring
    _ = f y * d := by rw [Nat.factorial_mul_descFactorial hk, hn, one_mul]

/-- **The law of `k` labelled particles** of a finite determinantal ensemble: for an orthonormal
family `φ` of `n` square-integrable functions and an injective choice `a` of `k` labels, the
particles `x ∘ a` have density `det [K (yᵢ, yⱼ)] / (n (n - 1) ⋯ (n - k + 1))` with respect to
`μ^⊗k`, where `K = finiteRankKernel φ`. -/
theorem map_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {k : ℕ}
    (a : Fin k ↪ ι) :
    (determinantalEnsemble μ φ).map (fun x ↦ x ∘ a) =
      ((Fintype.card ι).descFactorial k : ℝ≥0∞)⁻¹ • (Measure.pi fun _ ↦ μ).withDensity fun y ↦
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) := by
  have hD : ((Fintype.card ι).descFactorial k : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by simpa using Fintype.card_le_of_embedding a)).ne'
  have hma : Measurable fun x : ι → E ↦ x ∘ a :=
    measurable_pi_iff.2 fun p ↦ measurable_pi_apply (a p)
  ext s hs
  have h := descFactorial_mul_lintegral_comp_determinantalEnsemble hφ horth a
    (measurable_one.indicator hs)
  have h₁ : ∫⁻ x, s.indicator 1 (x ∘ a) ∂determinantalEnsemble μ φ =
      determinantalEnsemble μ φ ((fun x ↦ x ∘ a) ⁻¹' s) := by
    rw [← lintegral_indicator_one (hma hs)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∘ a ∈ s <;> simp [hx]
  have h₂ : ∫⁻ y, s.indicator 1 y * ENNReal.ofReal (RCLike.re
      ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ y in s, ENNReal.ofReal (RCLike.re
        ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) ∂Measure.pi (fun _ ↦ μ) := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s <;> simp [hy]
  rw [Measure.map_apply hma hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
    ← ENNReal.div_eq_inv_mul, ENNReal.eq_div_iff hD (ENNReal.natCast_ne_top _), ← h₁, ← h₂, h]

/-- **The `k`-point correlation function of a finite determinantal ensemble** is the kernel
determinant `det [K (yᵢ, yⱼ)]`, for `K = finiteRankKernel φ` and an orthonormal family `φ`:
the expected sum of `f (x ∘ a)` over the injective choices `a` of `k` labels is
`∫ f(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)`. For `k` larger than the number of particles there are no such
choices, and the kernel determinants vanish almost everywhere. -/
theorem lintegral_sum_embedding_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {k : ℕ}
    {f : (Fin k → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑ a : Fin k ↪ ι, f (x ∘ a) ∂determinantalEnsemble μ φ =
      ∫⁻ y, f y * ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det)
        ∂Measure.pi fun _ ↦ μ := by
  classical
  rw [lintegral_finsetSum (f := fun (a : Fin k ↪ ι) (x : ι → E) ↦ f (x ∘ a)) _ fun a _ ↦
    hf.comp (measurable_pi_iff.2 fun p ↦ measurable_pi_apply (a p))]
  by_cases hk : k ≤ Fintype.card ι
  · have hD : ((Fintype.card ι).descFactorial k : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.2 hk).ne'
    have h (a : Fin k ↪ ι) : ∫⁻ x, f (x ∘ a) ∂determinantalEnsemble μ φ =
        (∫⁻ y, f y * ENNReal.ofReal (RCLike.re
          ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) ∂Measure.pi fun _ ↦ μ) /
          (Fintype.card ι).descFactorial k := by
      rw [ENNReal.eq_div_iff hD (ENNReal.natCast_ne_top _),
        descFactorial_mul_lintegral_comp_determinantalEnsemble hφ horth a hf]
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_div_cancel hD (ENNReal.natCast_ne_top _)
  · have : IsEmpty (Fin k ↪ ι) :=
      ⟨fun a ↦ hk (by simpa using Fintype.card_le_of_embedding a)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    -- The kernel determinants of more than `n` points integrate to `n (n - 1) ⋯ (n - k + 1) = 0`.
    have h0 := lintegral_ofReal_re_det_submatrix_finiteRankKernel (κ := Fin k) hφ horth
    have hdet : AEMeasurable (fun y : Fin k → E ↦ ENNReal.ofReal (RCLike.re
        ((Matrix.of (finiteRankKernel φ)).submatrix y y).det)) (Measure.pi fun _ ↦ μ) :=
      (ENNReal.measurable_ofReal.comp RCLike.continuous_re.measurable).comp_aemeasurable
        (aemeasurable_det_submatrix_finiteRankKernel (x := fun y ↦ y) fun p i ↦
          (hφ i).aemeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_eval _ p))
    rw [Fintype.card_fin, Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hk), Nat.cast_zero,
      lintegral_eq_zero_iff' hdet] at h0
    refine (lintegral_congr_ae ?_ |>.trans lintegral_zero).symm
    filter_upwards [h0] with y hy
    simp only [Pi.zero_apply] at hy
    simp [hy]

end Ensemble

section PointProcess

variable {S 𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  [SigmaFinite μ] {n : ℕ} {φ : Fin n → S → 𝕜}

/-- **A finite determinantal ensemble is a determinantal point process.** For measurable,
square-integrable and orthonormal `φ₁, …, φₙ`, the point measure `∑ᵢ δ_{xᵢ}` of the labelled
ensemble is a determinantal point process with kernel `finiteRankKernel φ` with respect to `μ`:
its correlation functions are the kernel determinants `det [K (xᵢ, xⱼ)]`. -/
theorem isDeterminantal_determinantalEnsemble (hφm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    IsDeterminantal (determinantalEnsemble μ φ) PointMeasure.ofTuple (finiteRankKernel φ) μ where
  measurable := PointMeasure.measurable_ofTuple
  measurable_kernel := measurable_finiteRankKernel hφm
  ae_det_nonneg _ := .of_forall fun x ↦
    Matrix.PosSemidef.det_nonneg (posSemidef_finiteRankKernel φ x)
  lintegral_factorialCountMoment B c hB _ hd := by
    have hs : MeasurableSet (Set.univ.pi fun p ↦ B (c p)) :=
      MeasurableSet.univ_pi fun p ↦ hB (c p)
    simp_rw [PointMeasure.factorialCountMoment_ofTuple hB hd c]
    rw [lintegral_sum_embedding_comp_determinantalEnsemble hφ horth
      (measurable_one.indicator hs), ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Set.univ.pi fun p ↦ B (c p) <;> simp [hy]

end PointProcess

end TauCeti
