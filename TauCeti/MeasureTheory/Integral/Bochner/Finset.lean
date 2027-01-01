/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Order.BigOperators.Indicator
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Bochner integrals of finite sums

Opposite integrals of integrable functions remain opposite after taking finite sums, the integral
of `c - f` is `c` times the mass minus `∫ f`, and the integral of a real linear combination
`∑ wᵢ Yᵢ` is the dot product of `w` with the vector of integrals, as is the mean of the affine
error `ψ − c − ∑ wᵢ Yᵢ` under a probability measure. Under a finite measure, a finite sum of
integrable real functions bounded almost everywhere by `C` has its sum of integrals bounded by `C`
times the mass (`MeasureTheory.sum_integral_le_mul_measureReal_univ_of_ae_sum_le`).
Likewise the integral of a bilinear expression `F ⬝ᵥ (A *ᵥ G)` is `∑ᵢⱼ Aᵢⱼ ∫ Fᵢ Gⱼ`, and the
expression stays integrable when `A` varies measurably with almost everywhere bounded entries.
The step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ` is measurable, and under a finite
measure it is integrable with integral `c μ(univ) + ∑ aⱼ μ(Sⱼ)`. Thus a count `∑ᵢ 1_{Aᵢ}` of
measurable events has mean `∑ᵢ μ(Aᵢ)`, and the product of two such counts has mean
`∑ᵢ ∑ⱼ μ(Aᵢ ∩ Bⱼ)`. Under a probability measure the lower layer-cake step function
`a + ∑_{j < k} h μ(a + (j + 1) h ≤ g)` of an integrable `g ≥ a` is at most `∫ g dμ`.
For bounded operators `Lᵢ` and integrable vector functions `fᵢ`, the norm of `∑ Lᵢ (∫ fᵢ)` is at
most the integral of the norm of `∑ Lᵢ (fᵢ)`, even when the vector spaces are incomplete
(`MeasureTheory.enorm_sum_apply_integral_le`). The operators `Lᵢ a = a yᵢ` on the scalars give
Jensen's inequality for finite sums of vectors `yᵢ` with integrable scalar weights
(`MeasureTheory.norm_sum_integral_smul_le_integral_norm`). Under a probability measure,
`TauCeti.eNorm_sum_integral_smul_le` bounds the same norm by every moment from one through infinity.
These lemmas adapt Emiel Lorist's argument in
[Tau Ceti PR #63439](https://github.com/TauCetiProject/TauCeti/pull/63439).
-/

public section

namespace MeasureTheory

/-- Integrability and a signed integral identity are preserved under finite sums. -/
theorem integral_finsetSum_eq_neg_of_integral_eq_neg
    {A ι V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure A} {L R : ι → A → V} {s : Finset ι}
    (h : ∀ i ∈ s, Integrable (L i) μ ∧ Integrable (R i) μ ∧
      ∫ x, L i x ∂μ = -∫ x, R i x ∂μ) :
    Integrable (fun x ↦ ∑ i ∈ s, L i x) μ ∧
      Integrable (fun x ↦ ∑ i ∈ s, R i x) μ ∧
      ∫ x, ∑ i ∈ s, L i x ∂μ = -∫ x, ∑ i ∈ s, R i x ∂μ := by
  refine ⟨integrable_finsetSum _ fun i hi ↦ (h i hi).1,
    integrable_finsetSum _ fun i hi ↦ (h i hi).2.1, ?_⟩
  rw [integral_finsetSum _ fun i hi ↦ (h i hi).1,
    integral_finsetSum _ fun i hi ↦ (h i hi).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).2.2

/-- Under a finite measure, the integral of `c - f` is `μ.real univ • c - ∫ f`. -/
theorem integral_const_sub {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}
    (hf : Integrable f μ) (c : E) : ∫ ω, (c - f ω) ∂μ = μ.real Set.univ • c - ∫ ω, f ω ∂μ := by
  rw [integral_sub (integrable_const c) hf, integral_const]

/-- Under a probability measure, the sum over `s` of the integrals of `c - X i` is `s.card • c`
minus the sum of the integrals of `X i`. -/
theorem sum_integral_const_sub {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (X i) μ) (c : E) :
    ∑ i ∈ s, ∫ ω, (c - X i ω) ∂μ = s.card • c - ∑ i ∈ s, ∫ ω, X i ω ∂μ := by
  have hint (i : ι) (hi : i ∈ s) : ∫ ω, (c - X i ω) ∂μ = c - ∫ ω, X i ω ∂μ := by
    rw [integral_const_sub (hX i hi), probReal_univ, one_smul]
  rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, Finset.sum_const]

/-- Under a finite measure, a finite sum of integrable real functions that is almost everywhere at
most `C` has its sum of integrals at most `C * μ.real univ`. -/
theorem sum_integral_le_mul_measureReal_univ_of_ae_sum_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ∑ i ∈ s, f i x ≤ C) :
    ∑ i ∈ s, ∫ x, f i x ∂μ ≤ C * μ.real Set.univ := by
  rw [← integral_finsetSum _ hf]
  calc ∫ x, ∑ i ∈ s, f i x ∂μ ≤ ∫ _, C ∂μ :=
        integral_mono_ae (integrable_finsetSum _ hf) (integrable_const C) hC
    _ = C * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- The integral of the linear combination `∑ wᵢ Yᵢ` of integrable `Yᵢ` is `w ⬝ᵥ (∫ Yᵢ)ᵢ`. -/
theorem integral_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hY : ∀ i, Integrable (Y i) P) (w : ι → ℝ) :
    ∫ ω, ∑ i, w i * Y i ω ∂P = w ⬝ᵥ fun i ↦ ∫ ω, Y i ω ∂P := by
  rw [integral_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)]
  simp [dotProduct, integral_const_mul]

section

open scoped Matrix

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω}
  {β : Ω → EuclideanSpace ℝ κ}

/-- The mean of an integrable variable plus a linear trend is the sum of their means. -/
theorem Integrable.integral_dotProduct_add {X : Ω → ℝ} (hX : Integrable X P)
    (hβ : Integrable β P) (v : κ → ℝ) :
    (∫ ω, v ⬝ᵥ WithLp.ofLp (β ω) + X ω ∂P) =
      v ⬝ᵥ WithLp.ofLp (∫ ω, β ω ∂P) + ∫ ω, X ω ∂P := by
  have hv := hβ.const_inner (𝕜 := ℝ) (WithLp.toLp 2 v)
  have h := integral_add hv hX
  rw [integral_inner hβ] at h
  simpa only [← EuclideanSpace.ofLp_dotProduct_ofLp, WithLp.ofLp_toLp] using h

end

open scoped Matrix in
/-- If the entrywise products `Fᵢ Gⱼ` are integrable, the integral of the bilinear expression
`F ⬝ᵥ (A *ᵥ G)` is `∑ᵢⱼ Aᵢⱼ ∫ Fᵢ Gⱼ`. -/
theorem integral_dotProduct_mulVec {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} (A : Matrix m n ℝ) {F : Ω → m → ℝ} {G : Ω → n → ℝ}
    (h : ∀ i j, Integrable (fun ω ↦ F ω i * G ω j) μ) :
    ∫ ω, F ω ⬝ᵥ (A *ᵥ G ω) ∂μ = ∑ i, ∑ j, A i j * ∫ ω, F ω i * G ω j ∂μ := by
  have hij (i : m) (j : n) : Integrable (fun ω ↦ F ω i * (A i j * G ω j)) μ :=
    ((h i j).const_mul (A i j)).congr (ae_of_all _ fun ω ↦ by ring)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)

open scoped Matrix in
/-- If the entrywise products `Fᵢ Gⱼ` are integrable and the matrix `A ω` has a.e.-strongly
measurable entries almost everywhere bounded by `Λ`, then the bilinear expression
`F ⬝ᵥ (A *ᵥ G)` is integrable. -/
theorem integrable_dotProduct_mulVec {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} {A : Ω → Matrix m n ℝ} {Λ : ℝ}
    (hAm : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) μ)
    (hA : ∀ᵐ ω ∂μ, ∀ i j, |A ω i j| ≤ Λ)
    {F : Ω → m → ℝ} {G : Ω → n → ℝ} (h : ∀ i j, Integrable (fun ω ↦ F ω i * G ω j) μ) :
    Integrable (fun ω ↦ F ω ⬝ᵥ (A ω *ᵥ G ω)) μ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  exact ((h i j).bdd_mul (hAm i j) (hA.mono fun ω hω ↦ hω i j)).congr
    (ae_of_all _ fun ω ↦ by ring)

/-- Under a probability measure, the mean of the error `ψ − c − ∑ wᵢ Yᵢ` of an affine
predictor is `∫ ψ − c − w ⬝ᵥ (∫ Yᵢ)ᵢ`. -/
theorem integral_sub_sub_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY : ∀ i, Integrable (Y i) P) {ψ : Ω → ℝ}
    (hψ : Integrable ψ P) (c : ℝ) (w : ι → ℝ) :
    ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ∂P = (∫ ω, ψ ω ∂P) - c - w ⬝ᵥ fun i ↦ ∫ ω, Y i ω ∂P := by
  rw [integral_sub (f := fun ω ↦ ψ ω - c) (hψ.sub (integrable_const c))
      (integrable_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)),
    integral_sub hψ (integrable_const c), integral_sum_mul hY]
  simp

/-- The step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ` is measurable. -/
theorem measurable_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω] (c : ℝ)
    (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω} (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    Measurable fun ω ↦ c + ∑ j ∈ s, a j * (S j).indicator 1 ω :=
  measurable_const.add <| Finset.measurable_sum s fun j hj ↦
    (measurable_const.indicator (hS j hj)).const_mul (a j)

/-- Under a finite measure, each summand `aⱼ 1_{Sⱼ}` of a step function on measurable sets is
integrable. -/
private theorem integrable_mul_indicator_one {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    ∀ j ∈ s, Integrable (fun ω ↦ a j * (S j).indicator (1 : Ω → ℝ) ω) μ := fun j hj ↦
  ((integrable_const (1 : ℝ)).indicator (hS j hj)).const_mul (a j)

/-- Under a finite measure, the step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ` is
integrable. -/
theorem integrable_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    Integrable (fun ω ↦ c + ∑ j ∈ s, a j * (S j).indicator 1 ω) μ :=
  (integrable_const c).add (integrable_finsetSum s (integrable_mul_indicator_one μ s a hS))

/-- Under a finite measure, the step function `c + ∑ aⱼ 1_{Sⱼ}` on measurable sets `Sⱼ`
integrates to `c μ(univ) + ∑ aⱼ μ(Sⱼ)`. -/
theorem integral_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (c : ℝ) (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    ∫ ω, (c + ∑ j ∈ s, a j * (S j).indicator 1 ω) ∂μ =
      c * μ.real Set.univ + ∑ j ∈ s, a j * μ.real (S j) := by
  have hint := integrable_mul_indicator_one μ s a hS
  rw [integral_add (integrable_const c) (integrable_finsetSum s hint), integral_const,
    integral_finsetSum s hint, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hS j hj)]

/-- Under a finite measure, the number `∑ᵢ 1_{Aᵢ}` of a finite family of measurable events
`Aᵢ` that occur has mean `∑ᵢ μ(Aᵢ)`. This is the case `c = 0`, `aᵢ = 1` of
`MeasureTheory.integral_const_add_sum_mul_indicator`. -/
theorem integral_finsetSum_indicator_one {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∫ ω, ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω ∂μ = ∑ i ∈ s, μ.real (A i) := by
  simpa using integral_const_add_sum_mul_indicator μ 0 s (fun _ ↦ 1) hA

/-- Under a finite measure, the product of the numbers `∑ᵢ 1_{Aᵢ}` and `∑ⱼ 1_{Bⱼ}` of events
of two finite families of measurable events that occur has mean `∑ᵢ ∑ⱼ μ(Aᵢ ∩ Bⱼ)`. -/
theorem integral_finsetSum_indicator_one_mul_finsetSum_indicator_one {Ω ι κ : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (t : Finset κ)
    {A : ι → Set Ω} {B : κ → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hB : ∀ j ∈ t, MeasurableSet (B j)) :
    ∫ ω, (∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω) * ∑ j ∈ t, (B j).indicator (1 : Ω → ℝ) ω ∂μ =
      ∑ i ∈ s, ∑ j ∈ t, μ.real (A i ∩ B j) := by
  have h (ω : Ω) : (∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω) *
      ∑ j ∈ t, (B j).indicator (1 : Ω → ℝ) ω =
        ∑ i ∈ s, ∑ j ∈ t, (A i ∩ B j).indicator (1 : Ω → ℝ) ω := by
    simp_rw [Finset.sum_mul_sum, Set.inter_indicator_one, Pi.mul_apply]
  simp_rw [h]
  rw [integral_finsetSum _ fun i hi ↦ ?_]
  · exact Finset.sum_congr rfl fun i hi ↦
      integral_finsetSum_indicator_one μ t fun j hj ↦ (hA i hi).inter (hB j hj)
  · exact integrable_finsetSum _ fun j hj ↦
      (integrable_const 1).indicator ((hA i hi).inter (hB j hj))

/-- Under a probability measure, the lower layer-cake step function of a measurable integrable
`g ≥ a` at the levels `a + (j + 1) h` integrates to at most `∫ g dμ`:
`a + ∑_{j < k} h μ(a + (j + 1) h ≤ g) ≤ ∫ g dμ`. -/
theorem add_sum_mul_measureReal_le_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hgm : Measurable g) (hgi : Integrable g μ) {a h : ℝ}
    (ha : ∀ᵐ ω ∂μ, a ≤ g ω) (hh : 0 < h) (k : ℕ) :
    a + ∑ j ∈ Finset.range k, h * μ.real (g ⁻¹' Set.Ici (a + (j + 1) * h)) ≤ ∫ ω, g ω ∂μ := by
  have hS (j : ℕ) : MeasurableSet (g ⁻¹' Set.Ici (a + (j + 1) * h)) := hgm measurableSet_Ici
  have := integral_const_add_sum_mul_indicator μ a (Finset.range k) (fun _ ↦ h)
    fun j _ ↦ hS j
  rw [probReal_univ, mul_one] at this
  rw [← this]
  refine integral_mono_ae (integrable_const_add_sum_mul_indicator μ a _ _ fun j _ ↦ hS j) hgi
    (ha.mono fun ω hω ↦ ?_)
  have := TauCeti.add_sum_mul_indicator_preimage_Ici_le g ω hh k a
  rwa [max_eq_left hω] at this

/-- The norm of a finite sum of bounded operators applied to Bochner integrals is at most the
integral of the norm of the sum of the values. Neither space is assumed complete: if the domain is
not complete, its integrals vanish by convention. -/
theorem enorm_sum_apply_integral_le {Ω ι 𝕜 E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Finset ι} {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) (L : ι → E →L[𝕜] F) :
    ‖∑ i ∈ s, L i (∫ ω, f i ω ∂μ)‖ₑ ≤ ∫⁻ ω, ‖∑ i ∈ s, L i (f i ω)‖ₑ ∂μ := by
  by_cases hE : CompleteSpace E
  · have := ContinuousSMul.isScalarTower_real 𝕜 E
    -- `F` need not carry a Bochner integral: integrate in the completion.
    let J := UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜) (E := F)
    let : NormedSpace ℝ (UniformSpace.Completion F) :=
      NormedSpace.restrictScalars ℝ 𝕜 (UniformSpace.Completion F)
    let M (i : ι) : E →L[𝕜] UniformSpace.Completion F := J.toContinuousLinearMap ∘L L i
    have h := eNorm_integral_le_lintegral_eNorm (μ := μ) fun ω ↦ ∑ i ∈ s, M i (f i ω)
    rw [integral_finsetSum _ fun i hi ↦ (M i).integrable_comp (hf i hi),
      Finset.sum_congr rfl fun i hi ↦ (M i).integral_comp_comm (hf i hi)] at h
    simpa only [M, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ← map_sum, J.eNorm_map] using h
  · simp [integral_of_not_completeSpace hE]

/-- Jensen's inequality for finite sums with integrable scalar weights: the norm of the sum with
the integrated weights is at most the integral of the norm. The vector space is not assumed
complete. -/
theorem norm_sum_integral_smul_le_integral_norm {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {w : ι → Ω → 𝕜} (hw : ∀ i, Integrable (w i) μ) (y : ι → E) :
    ‖∑ i, (∫ ω, w i ω ∂μ) • y i‖ ≤ ∫ ω, ‖∑ i, w i ω • y i‖ ∂μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, w i ω • y i) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hw i).1.smul_const (y i)
  have hint : Integrable (fun ω ↦ ‖∑ i, w i ω • y i‖) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hw i).norm.mul_const ‖y i‖).mono' hm.norm <|
      ae_of_all _ fun ω ↦ by
        rw [norm_norm]
        exact (norm_sum_le _ _).trans_eq <| by simp [norm_smul]
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
  simpa only [ofReal_norm, ContinuousLinearMap.toSpanSingleton_apply] using
    enorm_sum_apply_integral_le (fun i _ ↦ hw i) fun i ↦
      ContinuousLinearMap.toSpanSingleton 𝕜 (y i)

end MeasureTheory

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Jensen's inequality in `Lᵖ` for finite sums with integrable scalar weights on a probability
space: the norm of the sum with the integrated weights is at most the `Lᵖ` norm of the sum, for
`1 ≤ p ≤ ∞`. The weights may be dependent, and the vector space need not be complete. -/
theorem eNorm_sum_integral_smul_le {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ι → Ω → 𝕜} (hw : ∀ i, Integrable (w i) μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ι → E) :
    ‖∑ i, (∫ ω, w i ω ∂μ) • x i‖ₑ ≤ eLpNorm (fun ω ↦ ∑ i, w i ω • x i) p μ := by
  refine le_trans ?_ (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
    enorm_sum_apply_integral_le (fun i _ ↦ hw i) fun i ↦
      ContinuousLinearMap.toSpanSingleton 𝕜 (x i)

end TauCeti
