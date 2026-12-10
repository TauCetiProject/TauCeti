/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Ensemble
public import TauCeti.Probability.Determinantal.PointProcess
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Determinant.ReproducingKernel

/-!
# Finite projection processes

Let `φ` be a measurable orthonormal family of `r` functions in `L²(μ)` and
`K = finiteRankKernel φ` its projection kernel `∑ᵢ φᵢ(x) conj (φᵢ(y))`. The labelled
determinantal ensemble of `φ` (`TauCeti.determinantalEnsemble`) has density
`det [K (xᵢ, xⱼ)] / r!` on `Eʳ`. By the reproducing property of `K`, integrating out one point of a
kernel determinant at `k + 1` points leaves `r - k` times the determinant at the remaining `k`
points (`TauCeti.integral_det_submatrix_cons`). Integrating out all but `n` points shows that any
`n` distinct labelled particles have law `det [K (yᵢ, yⱼ)] dμⁿ / r.descFactorial n`: the `n`-point
correlation function of the ensemble is `det [K (yᵢ, yⱼ)]`.

The factorial count moment of the configuration `∑ᵢ δ_{xᵢ}` on pairwise disjoint windows counts the
injective labellings of the indices by particles in the assigned windows
(`TauCeti.PointMeasure.factorialCountMoment_sum_dirac`). There are `r.descFactorial n` injective
labellings of `n` indices, so the configuration is a determinantal point process with kernel `K`,
and its law is a determinantal law on point measures. With more indices than generators both sides
vanish: there are no injective labellings, and the kernel matrices have rank at most `r`.

## Main results

* `TauCeti.map_comp_determinantalEnsemble`: the law of `n` distinct labelled particles of the
  ensemble is `det [K (yᵢ, yⱼ)] dμⁿ / r.descFactorial n`.
* `TauCeti.isDeterminantal_determinantalEnsemble`: the configuration of the ensemble is a
  determinantal point process with kernel `K`.
* `TauCeti.exists_isDeterminantal_finiteRankKernel`: the projection kernel of a measurable
  orthonormal family is the kernel of a determinantal law on point measures.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Lemma 4.5.1 and
  Exercise 4.5.2.
* M. L. Mehta, *Random Matrices*, 3rd ed., Elsevier (2004), Theorem 5.1.4.
-/

public section

noncomputable section

open MeasureTheory Matrix Function
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {ι E 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

section KernelMatrix

/-- The kernel matrices of a finite-rank kernel have nonnegative real determinants. -/
private theorem re_det_finiteRankKernel_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (φ : ι → E → 𝕜) (x : α → E) :
    0 ≤ RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det :=
  (RCLike.nonneg_iff.1 (PosSemidef.det_nonneg (posSemidef_finiteRankKernel φ x))).1

/-- A kernel matrix of a finite-rank kernel at more points than generators is singular. -/
private theorem det_finiteRankKernel_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (φ : ι → E → 𝕜) (x : α → E) (h : Fintype.card ι < Fintype.card α) :
    ((Matrix.of (finiteRankKernel φ)).submatrix x x).det = 0 :=
  det_finiteRankKernel_eq_zero_of_card_lt φ x h

end KernelMatrix

variable [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ] {φ : ι → E → 𝕜}

section Marginal

omit [SigmaFinite μ] in
/-- Integrating the first point of a kernel determinant of an orthonormal finite-rank kernel. -/
private theorem lintegral_ofReal_re_det_optionElim [DecidableEq ι] (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (y : τ → E) :
    ∫⁻ z, ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix
        (fun o : Option τ ↦ o.elim z y) (fun o : Option τ ↦ o.elim z y)).det) ∂μ =
      ((Fintype.card ι - Fintype.card τ : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) := by
  set K := finiteRankKernel φ
  set k := Fintype.card τ
  let eτ : Fin k ≃ τ := (Fintype.equivFin τ).symm
  let e : Fin (k + 1) ≃ Option τ := (finSuccEquiv k).trans (Equiv.optionCongr eτ)
  have hcomp (z : E) : (fun o : Option τ ↦ o.elim z y) ∘ e = Fin.cons z (y ∘ eτ) := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [e]
  have hdet (z : E) : ((Matrix.of K).submatrix (fun o : Option τ ↦ o.elim z y)
        (fun o : Option τ ↦ o.elim z y)).det =
      ((Matrix.of K).submatrix (Fin.cons z (y ∘ eτ)) (Fin.cons z (y ∘ eτ))).det := by
    rw [← hcomp, ← submatrix_submatrix, det_submatrix_equiv_self]
  have hdety : ((Matrix.of K).submatrix y y).det =
      ((Matrix.of K).submatrix (y ∘ eτ) (y ∘ eτ)).det := by
    rw [← submatrix_submatrix, det_submatrix_equiv_self]
  have hK := integrable_finiteRankKernel_mul_finiteRankKernel hφ
  have hdiag := integrable_finiteRankKernel_self (μ := μ) hφ
  have hint := integrable_det_submatrix_cons hK hdiag (y ∘ eτ)
  simp_rw [hdet]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.re
    (.of_forall fun z ↦ re_det_finiteRankKernel_nonneg φ _), integral_re hint,
    integral_det_submatrix_cons hK (integral_finiteRankKernel_mul_finiteRankKernel hφ horth)
      hdiag, integral_finiteRankKernel_self hφ (fun i ↦ by simpa using horth i i), ← hdety]
  rcases le_or_gt k (Fintype.card ι) with hk | hk
  · rw [← Nat.cast_sub hk, ← RCLike.ofReal_natCast, RCLike.re_ofReal_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · rw [det_finiteRankKernel_eq_zero φ y hk]
    simp

/-- Kernel determinants of a finite-rank kernel are measurable functions of the points. -/
private theorem measurable_ofReal_re_det (hφm : ∀ i, Measurable (φ i)) (α : Type*) [Fintype α]
    [DecidableEq α] :
    Measurable fun x : α → E ↦
      ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) := by
  simp only [Matrix.det_apply, submatrix_apply, of_apply, finiteRankKernel_def]
  fun_prop

/-- Relabelling the points along an equivalence leaves the kernel-determinant measure unchanged. -/
private theorem map_comp_equiv_withDensity {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) :
    ((Measure.pi fun _ : β ↦ μ).withDensity fun x ↦
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det)).map
      (fun x ↦ x ∘ e) =
      (Measure.pi fun _ : α ↦ μ).withDensity fun x ↦
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : α ↦ E) e.symm
  have hf : (f : (β → E) → (α → E)) = fun x ↦ x ∘ e := by
    funext x a
    simp [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hp := measurePreserving_piCongrLeft (fun _ : α ↦ μ) e.symm
  rw [← hf, f.map_withDensity, hp.map_eq]
  congr 1
  funext x
  have hs : f.symm x = x ∘ e.symm := by
    apply f.injective
    simp only [MeasurableEquiv.apply_symm_apply, hf]
    funext a
    simp
  rw [hs, ← submatrix_submatrix, det_submatrix_equiv_self]

/-- Integrating out one point of the kernel-determinant measure of an orthonormal finite-rank
kernel multiplies the measure of the remaining points by the number of generators left over. -/
private theorem map_comp_some_withDensity [DecidableEq ι] (hφm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    (τ : Type*) [Fintype τ] [DecidableEq τ] :
    ((Measure.pi fun _ : Option τ ↦ μ).withDensity fun x ↦
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det)).map
      (fun x ↦ x ∘ some) =
      ((Fintype.card ι - Fintype.card τ : ℕ) : ℝ≥0∞) •
        (Measure.pi fun _ : τ ↦ μ).withDensity fun x ↦
          ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) := by
  have hD := measurable_ofReal_re_det hφm
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option τ ↦ E)
  have he (y : τ → E) (z : E) : e.symm (y, z) = fun o ↦ o.elim z y := by
    funext o
    cases o <;> rfl
  have hsome : Measurable fun x : Option τ → E ↦ x ∘ some := by fun_prop
  ext s hs
  rw [Measure.map_apply hsome hs, withDensity_apply _ (hsome hs), smul_apply,
    withDensity_apply _ hs, smul_eq_mul, ← Measure.pi_map_piOptionEquivProd (fun _ : Option τ ↦ μ),
    Measure.restrict_map e.symm.measurable (hsome hs),
    lintegral_map_equiv, ← lintegral_indicator (e.symm.measurable (hsome hs)),
    lintegral_prod, ← lintegral_indicator hs, ← lintegral_const_mul _ ((hD τ).indicator hs)]
  · refine lintegral_congr fun y ↦ ?_
    have hmem (z : E) :
        (y, z) ∈ e.symm ⁻¹' ((fun x : Option τ → E ↦ x ∘ some) ⁻¹' s) ↔ y ∈ s := by
      simp only [Set.mem_preimage, he]
      rfl
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, ← lintegral_ofReal_re_det_optionElim hφ horth]
      refine lintegral_congr fun z ↦ ?_
      rw [Set.indicator_of_mem ((hmem z).2 hy), he]
    · simp [Set.indicator_of_notMem (mt (hmem _).1 hy), Set.indicator_of_notMem hy]
  · exact (((hD (Option τ)).comp e.symm.measurable).indicator
      (e.symm.measurable (hsome hs))).aemeasurable

/-- Integrating out all but `n` labelled points of the kernel-determinant measure of an orthonormal
finite-rank kernel, `d` points at a time. -/
private theorem map_comp_withDensity [DecidableEq ι] (hφm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {n : ℕ} (d : ℕ) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (σ : Fin n → α), Injective σ →
      Fintype.card α = n + d →
      ((Measure.pi fun _ : α ↦ μ).withDensity fun x ↦
          ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det)).map
        (fun x ↦ x ∘ σ) =
        ((Fintype.card ι - n).descFactorial d : ℝ≥0∞) •
          (Measure.pi fun _ : Fin n ↦ μ).withDensity fun x ↦
            ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) := by
  induction d with
  | zero =>
    intro α _ _ σ hσ hcard
    have hbij : Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ, by simp [hcard]⟩
    have h := map_comp_equiv_withDensity (φ := φ) (μ := μ) (Equiv.ofBijective σ hbij)
    simpa using h
  | succ d ih =>
    intro α _ _ σ hσ hcard
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Set.range σ := by
      by_contra! h
      have := Fintype.card_le_of_surjective σ h
      simp only [Fintype.card_fin] at this
      omega
    let eo := Equiv.optionSubtypeNe a
    let σ' : Fin n → {b // b ≠ a} := fun i ↦ ⟨σ i, fun h ↦ ha ⟨i, h⟩⟩
    have hσ' : Injective σ' := fun i j h ↦ hσ (congrArg Subtype.val h)
    have hcard' : Fintype.card {b // b ≠ a} = n + d := by
      have := Fintype.card_congr eo
      rw [Fintype.card_option, hcard] at this
      omega
    have hfac : (fun x : α → E ↦ x ∘ σ) = (fun x : {b // b ≠ a} → E ↦ x ∘ σ') ∘
        (fun x : Option {b // b ≠ a} → E ↦ x ∘ some) ∘ (fun x : α → E ↦ x ∘ eo) := by
      funext x i
      simp [eo, σ']
    rw [hfac, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
      (by fun_prop), map_comp_equiv_withDensity eo, map_comp_some_withDensity hφm hφ horth,
      Measure.map_smul, ih σ' hσ' hcard', smul_smul, hcard', Nat.descFactorial_succ,
      Nat.sub_sub, Nat.cast_mul]
    exact (by fun_prop : Measurable fun x : {b // b ≠ a} → E ↦ x ∘ σ').aemeasurable

end Marginal

/-- **The correlation functions of a finite determinantal ensemble.** Let `φ` be a measurable
orthonormal family indexed by `ι`, with `r = card ι`. Under the labelled ensemble of `φ`, any `n`
distinct labelled particles `x ∘ σ` have law `1 / r.descFactorial n` times
`det [K (yᵢ, yⱼ)] dμⁿ`, where `K = finiteRankKernel φ` is the projection kernel of `φ`. Summing
over the `r.descFactorial n` ordered choices of `n` distinct particles, the `n`-point correlation
function of the unlabelled configuration is `det [K (yᵢ, yⱼ)]`. -/
theorem map_comp_determinantalEnsemble [DecidableEq ι] (hφm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {n : ℕ}
    {σ : Fin n → ι} (hσ : Injective σ) :
    (determinantalEnsemble μ φ).map (fun x ↦ x ∘ σ) =
      ((Fintype.card ι).descFactorial n : ℝ≥0∞)⁻¹ •
        (Measure.pi fun _ : Fin n ↦ μ).withDensity fun y ↦
          ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det) := by
  have hn : n ≤ Fintype.card ι := by simpa using Fintype.card_le_of_injective σ hσ
  have hens : determinantalEnsemble μ φ = ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ •
      (Measure.pi fun _ : ι ↦ μ).withDensity fun x ↦
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) := by
    rw [determinantalEnsemble_def,
      ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.factorial_ne_zero _))]
    congr 1
    funext x
    rw [determinantalDensity_eq_re_det_finiteRankKernel_div_factorial, Pi.smul_apply, smul_eq_mul,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
    rfl
  rw [hens, Measure.map_smul, map_comp_withDensity hφm hφ horth (Fintype.card ι - n) σ hσ
    (by omega), smul_smul, Nat.descFactorial_self, ← Nat.factorial_mul_descFactorial hn,
    Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), mul_comm _ ((Nat.factorial _ : ℕ) : ℝ≥0∞),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
  exact (by fun_prop : Measurable fun x : ι → E ↦ x ∘ σ).aemeasurable

section PointProcess

variable [TopologicalSpace E]

/-- **Finite projection processes are determinantal.** For a measurable orthonormal family `φ`,
the configuration `∑ᵢ δ_{xᵢ}` of the labelled determinantal ensemble of `φ` is a determinantal
point process whose kernel is the projection kernel `finiteRankKernel φ`. -/
theorem isDeterminantal_determinantalEnsemble [DecidableEq ι] (hφm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    IsDeterminantal (determinantalEnsemble μ φ) (fun x ↦ ∑ i, PointMeasure.dirac (x i))
      (finiteRankKernel φ) μ where
  measurable := by
    classical
    refine PointMeasure.measurable_iff_count.2 fun A hA ↦ ?_
    simp_rw [PointMeasure.count_finsetSum, PointMeasure.count_dirac _ hA]
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_const.piecewise hA measurable_const).comp (measurable_pi_apply i)
  measurable_kernel := measurable_finiteRankKernel hφm
  ae_det_nonneg n := .of_forall fun x ↦ PosSemidef.det_nonneg (posSemidef_finiteRankKernel φ x)
  lintegral_factorialCountMoment {m n} B c hB _ hd := by
    classical
    have hσm (σ : Fin n ↪ ι) : Measurable fun x : ι → E ↦ x ∘ σ := by fun_prop
    have hpi : MeasurableSet (Set.univ.pi fun i ↦ B (c i)) :=
      MeasurableSet.univ_pi fun i ↦ hB (c i)
    have hterm (σ : Fin n ↪ ι) : ∫⁻ x, (Set.univ.pi fun i ↦ B (c i)).indicator 1 (x ∘ σ)
        ∂determinantalEnsemble μ φ = (determinantalEnsemble μ φ).map (fun x ↦ x ∘ σ)
          (Set.univ.pi fun i ↦ B (c i)) := by
      rw [Measure.map_apply (hσm σ) hpi, ← lintegral_indicator_one ((hσm σ) hpi)]
      rfl
    simp_rw [PointMeasure.factorialCountMoment_sum_dirac _ hB hd c]
    rw [lintegral_finsetSum _ fun σ _ ↦ by exact (measurable_one.indicator hpi).comp (hσm σ)]
    simp_rw [hterm, map_comp_determinantalEnsemble hφm hφ horth (Function.Embedding.injective _),
      smul_apply, withDensity_apply _ hpi, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rcases le_or_gt n (Fintype.card ι) with hn | hn
    · rw [ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.descFactorial_pos.2 hn).ne')
        (by simp), one_mul]
    · have hzero (y : Fin n → E) : ((Matrix.of (finiteRankKernel φ)).submatrix y y).det = 0 :=
        det_finiteRankKernel_eq_zero φ y (by simpa using hn)
      simp [Nat.descFactorial_eq_zero_iff_lt.2 hn, hzero]

/-- **Finite projection processes exist.** For a measurable orthonormal family `φ`, the projection
kernel `finiteRankKernel φ` is the kernel of a determinantal law on point measures. The law is the
image of the labelled determinantal ensemble of `φ` under `x ↦ ∑ᵢ δ_{xᵢ}`. -/
theorem exists_isDeterminantal_finiteRankKernel [DecidableEq ι] (hφm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    ∃ L : Measure (PointMeasure E), IsProbabilityMeasure L ∧
      IsDeterminantal L id (finiteRankKernel φ) μ :=
  have h := isDeterminantal_determinantalEnsemble hφm hφ horth
  ⟨_, h.map.isProbabilityMeasure, h.map⟩

end PointProcess

end TauCeti
