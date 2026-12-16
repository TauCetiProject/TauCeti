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
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Data.Fin.Sum
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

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
  `a` of `k` labels and every measurable `f ≥ 0`,
  `n (n - 1) ⋯ (n - k + 1) 𝔼 f (x ∘ a) = ∫ f(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)`.
* `TauCeti.map_comp_determinantalEnsemble`: the same statement for laws; the particles `x ∘ a`
  have density `det [K (yᵢ, yⱼ)] / (n (n - 1) ⋯ (n - k + 1))`.
* `TauCeti.lintegral_sum_embedding_comp_determinantalEnsemble`: summing over all injective
  choices of `k` labels gives `𝔼 ∑ₐ f (x ∘ a) = ∫ f(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)` for every `k`
  and every measurable `f ≥ 0`; for `k > n` both sides vanish.
* `TauCeti.sum_map_comp_determinantalEnsemble`: the same statement for laws; the sum over the
  injective choices `a` of `k` labels of the laws of `x ∘ a`, the `k`-th factorial moment measure
  of the ensemble, is `det [K (yᵢ, yⱼ)] μ^⊗k(dy)`.
* `TauCeti.integral_sum_embedding_comp_determinantalEnsemble`: the Bochner integral form
  `𝔼 ∑ₐ F (x ∘ a) = ∫ F(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)` for every `F` integrable against the kernel
  determinant, with `TauCeti.integrable_comp_determinantalEnsemble` for the integrability of each
  term.
* `TauCeti.isDeterminantal_determinantalEnsemble`: for measurable generators `φᵢ`, the point
  measure `∑ᵢ δ_{xᵢ}` of the ensemble is a determinantal point process with kernel `K` with
  respect to `μ`.
* `TauCeti.exists_isDeterminantal_finiteRankKernel`: the projection kernel of a measurable
  orthonormal family is the kernel of a determinantal law on point measures.
* `TauCeti.exists_isDeterminantal_projectionKernel`: the same for `projectionKernel φ J` and a
  family `IsOrthonormalOn φ J μ`.

The proof of `TauCeti.isDeterminantal_determinantalEnsemble` reads factorial count moments as sums
over injective choices of labels, by `TauCeti.PointMeasure.factorialCountMoment_ofTuple`.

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
    hf.comp (MeasureTheory.measurable_comp_apply a)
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

omit [DecidableEq ι] in
private theorem aemeasurable_re_det_submatrix {k : ℕ} (hφ : ∀ i, MemLp (φ i) 2 μ) :
    AEMeasurable (fun y : Fin k → E ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) (Measure.pi fun _ ↦ μ) :=
  RCLike.continuous_re.measurable.comp_aemeasurable
    (aemeasurable_det_submatrix_finiteRankKernel (x := fun y ↦ y) fun p i ↦
      (hφ i).aemeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ p))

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
  have hma : Measurable fun x : ι → E ↦ x ∘ a := MeasureTheory.measurable_comp_apply a
  have hdet := (aemeasurable_re_det_submatrix (k := k) hφ).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hma, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul₀ hdet hf.aemeasurable, ← ENNReal.div_eq_inv_mul,
    ENNReal.eq_div_iff hD (ENNReal.natCast_ne_top _),
    descFactorial_mul_lintegral_comp_determinantalEnsemble hφ horth a hf]
  exact lintegral_congr fun y ↦ by rw [Pi.mul_apply, mul_comm]

/-- **The `k`-point correlation function of a finite determinantal ensemble** is the kernel
determinant `det [K (yᵢ, yⱼ)]`, for `K = finiteRankKernel φ` and an orthonormal family `φ`:
for every measurable `f ≥ 0`, the expected sum of `f (x ∘ a)` over the injective choices `a` of
`k` labels is `∫ f(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)`. For `k` larger than the number `n` of particles
there are no such choices, and the kernel determinants vanish because `K` has rank at most `n`. -/
theorem lintegral_sum_embedding_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {k : ℕ}
    {f : (Fin k → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑ a : Fin k ↪ ι, f (x ∘ a) ∂determinantalEnsemble μ φ =
      ∫⁻ y, f y * ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det)
        ∂Measure.pi fun _ ↦ μ := by
  classical
  rw [lintegral_finsetSum (f := fun (a : Fin k ↪ ι) (x : ι → E) ↦ f (x ∘ a)) _ fun a _ ↦
    hf.comp (MeasureTheory.measurable_comp_apply a)]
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
  · have hlt : Fintype.card ι < Fintype.card (Fin k) := by simpa using hk
    have := Function.Embedding.isEmpty_of_card_lt hlt
    -- The kernel matrix of more than `n` points factors through `ι`, so it is singular.
    simp [det_finiteRankKernel_eq_zero_of_card_lt φ hlt]

section Bochner

variable {k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The factorial moment measures of a finite determinantal ensemble.** For an orthonormal
family `φ` of square-integrable functions, the sum over the injective choices `a` of `k` labels of
the laws of the particles `x ∘ a` is the measure `det [K (yᵢ, yⱼ)] μ^⊗k(dy)`, where
`K = finiteRankKernel φ`. For `k` larger than the number of particles both sides vanish. -/
theorem sum_map_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) (k : ℕ) :
    ∑ a : Fin k ↪ ι, (determinantalEnsemble μ φ).map (fun x ↦ x ∘ a) =
      (Measure.pi fun _ ↦ μ).withDensity fun y ↦
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) := by
  -- The coordinate restrictions, in the composition form `x ∘ a` that `simp_rw` matches below.
  have hma (a : Fin k ↪ ι) : Measurable fun x : ι → E ↦ x ∘ a :=
    MeasureTheory.measurable_comp_apply a
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_finsetSum_measure, lintegral_withDensity_eq_lintegral_mul₀
    (aemeasurable_re_det_submatrix hφ).ennreal_ofReal hf.aemeasurable]
  simp_rw [lintegral_map hf (hma _)]
  rw [← lintegral_finsetSum (f := fun (a : Fin k ↪ ι) (x : ι → E) ↦ f (x ∘ a)) _
      fun a _ ↦ hf.comp (hma a),
    lintegral_sum_embedding_comp_determinantalEnsemble hφ horth hf]
  exact lintegral_congr fun y ↦ by rw [Pi.mul_apply, mul_comm]

private theorem integrable_sum_map_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {F : (Fin k → E) → G} (hF : Integrable (fun y ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • F y)
        (Measure.pi fun _ ↦ μ)) (a : Fin k ↪ ι) :
    Integrable F ((determinantalEnsemble μ φ).map (fun x ↦ x ∘ a)) := by
  have hFs : Integrable F (∑ a : Fin k ↪ ι, (determinantalEnsemble μ φ).map (fun x ↦ x ∘ a)) := by
    rwa [sum_map_comp_determinantalEnsemble hφ horth,
      MeasureTheory.integrable_withDensity_ofReal_iff
      (aemeasurable_re_det_submatrix hφ)
      (.of_forall fun y ↦ (posSemidef_finiteRankKernel φ y).re_det_nonneg)]
  exact integrable_finsetSum_measure.1 hFs a (mem_univ a)

/-- A function of `k` labelled particles of a finite determinantal ensemble is integrable as soon
as it is integrable against the `k`-point correlation function `det [K (yᵢ, yⱼ)]`. -/
theorem integrable_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {F : (Fin k → E) → G} (hF : Integrable (fun y ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • F y)
        (Measure.pi fun _ ↦ μ)) (a : Fin k ↪ ι) :
    Integrable (fun x ↦ F (x ∘ a)) (determinantalEnsemble μ φ) := by
  have hFa := integrable_sum_map_comp_determinantalEnsemble hφ horth hF a
  exact (integrable_map_measure hFa.aestronglyMeasurable
    (MeasureTheory.measurable_comp_apply a).aemeasurable).1 hFa

/-- **The `k`-point correlation identity for integrable functions.** For an orthonormal family
`φ` of square-integrable functions and `K = finiteRankKernel φ`,
`𝔼 ∑ₐ F (x ∘ a) = ∫ F(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)`, the sum running over the injective choices
`a` of `k` labels, for every `F` integrable against the kernel determinant. -/
theorem integral_sum_embedding_comp_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {F : (Fin k → E) → G} (hF : Integrable (fun y ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • F y)
        (Measure.pi fun _ ↦ μ)) :
    ∫ x, ∑ a : Fin k ↪ ι, F (x ∘ a) ∂determinantalEnsemble μ φ =
      ∫ y, RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • F y
        ∂Measure.pi fun _ ↦ μ := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_comp_determinantalEnsemble hφ horth hF a,
    ← MeasureTheory.integral_withDensity_ofReal (aemeasurable_re_det_submatrix hφ)
      (.of_forall fun y ↦ (posSemidef_finiteRankKernel φ y).re_det_nonneg),
    ← sum_map_comp_determinantalEnsemble hφ horth k, integral_finsetSum_measure fun a _ ↦
      integrable_sum_map_comp_determinantalEnsemble hφ horth hF a]
  -- Change of variables along `x ↦ x ∘ a`; `exact` sees through the composition.
  exact Finset.sum_congr rfl fun a _ ↦ (integral_map
    (MeasureTheory.measurable_comp_apply a).aemeasurable
    (integrable_sum_map_comp_determinantalEnsemble hφ horth hF a).aestronglyMeasurable).symm

end Bochner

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
    rw [← Set.indicator_mul_left (g := fun y ↦ ENNReal.ofReal (RCLike.re
      ((Matrix.of (finiteRankKernel φ)).submatrix y y).det))]
    simp only [Pi.one_apply, one_mul]

/-- **Finite projection processes exist.** For a measurable family `φ` indexed by any finite type
and orthonormal in `L²(μ)`, some probability measure on point measures is a determinantal point
process, for the identity, with kernel `finiteRankKernel φ` with respect to `μ`. -/
theorem exists_isDeterminantal_finiteRankKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → S → 𝕜} (hφm : ∀ i, Measurable (φ i))
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    ∃ L : Measure (PointMeasure S), IsProbabilityMeasure L ∧
      IsDeterminantal L id (finiteRankKernel φ) μ := by
  -- A diagonal integral equal to `1` forces `φ i * star (φ i) = ‖φ i‖²` to be integrable.
  have hφ (i : ι) : MemLp (φ i) 2 μ := by
    have hint : Integrable (fun x ↦ φ i x * star (φ i x)) μ :=
      Integrable.of_integral_ne_zero (by simpa using (horth i i).trans_ne (by simp))
    rw [memLp_two_iff_integrable_sq_norm (hφm i).aestronglyMeasurable]
    exact hint.norm.congr (.of_forall fun x ↦ by simp [sq])
  let e := (Fintype.equivFin ι).symm
  have hK : finiteRankKernel (φ ∘ e) = finiteRankKernel φ := by
    funext x y
    simp only [finiteRankKernel_def, Function.comp_apply]
    exact e.sum_comp fun i ↦ φ i x * star (φ i y)
  have h := isDeterminantal_determinantalEnsemble (φ := φ ∘ e) (fun i ↦ hφm (e i))
    (fun i ↦ hφ (e i)) fun i j ↦ by
      simpa only [Function.comp_apply, e.injective.eq_iff] using horth (e i) (e j)
  rw [hK] at h
  -- The witness is the law of `∑ᵢ δ_{xᵢ}` under the labelled determinantal ensemble.
  exact ⟨_, h.map.isProbabilityMeasure, h.map⟩

/-- **Finite projection processes exist** (Hough–Krishnapur–Peres–Virág, Lemma 4.5.1): for `φ k`,
`k ∈ J`, orthonormal in `L²(μ)`, some probability measure on point measures is a determinantal
point process, for the identity, with kernel `projectionKernel φ J` with respect to `μ`. -/
theorem exists_isDeterminantal_projectionKernel {ι : Type*} [DecidableEq ι] {φ : ι → S → 𝕜}
    {J : Finset ι} (hφ : IsOrthonormalOn φ J μ) :
    ∃ L : Measure (PointMeasure S), IsProbabilityMeasure L ∧
      IsDeterminantal L id (projectionKernel φ J) μ := by
  obtain ⟨hφm, -, horth⟩ := isOrthonormalOn_iff.1 hφ
  rw [projectionKernel_eq_finiteRankKernel]
  -- `IsOrthonormalOn` pairs `conj (φ j) * φ i`; the finite rank form pairs `φ i * star (φ j)`.
  exact exists_isDeterminantal_finiteRankKernel (fun k : J ↦ hφm k k.property) fun i j ↦ by
    simpa only [mul_comm, RCLike.star_def, Subtype.ext_iff, @eq_comm _ (j : ι) i] using
      horth j j.property i i.property

end PointProcess

end TauCeti
