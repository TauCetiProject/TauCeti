/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pettis.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Pettis integration of scalarly Lᵖ functions

An almost everywhere strongly measurable function with all scalar evaluations in Lᵖ,
for `1 < p ≤ ∞`, need not be Bochner Lᵖ. Nevertheless, multiplication by any scalar
`L^q` function, with `q` conjugate to `p`, produces a Pettis integrable function.
The resulting integration operator from `L^q` to the target is bounded by the norm of
the scalar-evaluation operator into Lᵖ.

The measure is arbitrary. The finite exponent `q` allows approximation of multipliers
by simple functions of finite-measure support. On each such support, truncation of the
norm of a strongly measurable representative makes the vector function Bochner
integrable. The associated bidual integrals converge in norm and hence remain in the
closed canonical copy of the Banach target.

The main criterion is `TauCeti.pettisIntegrable_smul_of_weak_memLp`.
`TauCeti.weakLpIntegralCLM` bundles the integration operator, with its scalar-pairing
formula, uniqueness and norm bound. `TauCeti.pettisIntegrable_of_weak_memLp` is the
finite-measure corollary, obtained with the constant multiplier one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, Springer, 2016, Theorem 1.2.37 and Corollary 1.2.38.
-/

public section

noncomputable section

open MeasureTheory NormedSpace Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {S 𝕜 X : Type*} [MeasurableSpace S] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ : Measure S} {f : S → X}
  {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- Hölder multipliers of a scalarly Lᵖ function are weakly integrable. This statement
also allows the endpoint `p = 1`, `q = ∞` and needs no vector measurability. -/
theorem weaklyIntegrable_smul_of_weak_memLp
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {φ : S → 𝕜} (hφ : MemLp φ q μ) :
    WeaklyIntegrable 𝕜 (fun s ↦ φ s • f s) μ := by
  refine weaklyIntegrable_iff.2 fun x' ↦ ?_
  simpa only [map_smul, smul_eq_mul, Pi.mul_def] using hφ.integrable_mul (hf x')

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def weakLpBidualCLM (f : S → X)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) :
    Lp 𝕜 q μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  ContinuousLinearMap.precomp 𝕜 (scalarEvalLp f (.id 𝕜 _) hf) ∘L
    (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p

private theorem weakLpBidualCLM_apply
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    (φ : Lp 𝕜 q μ) (x' : StrongDual 𝕜 X) :
    weakLpBidualCLM f hf φ x' = ∫ s, φ s * x' (f s) ∂μ := by
  rw [weakLpBidualCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarEvalLp (ι := .id 𝕜 (StrongDual 𝕜 X)) (hf := hf) x'] with s hs
  rw [ContinuousLinearMap.mul_apply', hs, ContinuousLinearMap.id_apply]

private theorem weakLpBidualCLM_indicator
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : 𝕜)
    [NormedSpace ℝ X] [CompleteSpace X] (hfi : IntegrableOn f A μ) :
    weakLpBidualCLM f hf (indicatorConstLp q hA hμA c) =
      inclusionInDoubleDual 𝕜 X (c • ∫ s in A, f s ∂μ) := by
  ext x'
  rw [weakLpBidualCLM_apply, dual_def, map_smul, ← x'.integral_comp_comm hfi, smul_eq_mul]
  calc
    _ = ∫ s, (A.indicator (fun _ ↦ c) s) * x' (f s) ∂μ := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hA) (hμs := hμA) (c := c)] with s hs
      rw [hs]
    _ = _ := by
      rw [← integral_const_mul, ← integral_indicator hA]
      congr 1
      funext s
      exact (indicator_mul_left A (fun _ ↦ c) (fun s ↦ x' (f s))).symm

private theorem weakLpBidualCLM_indicator_mem_range [CompleteSpace X]
    (hq : q ≠ ∞) (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : 𝕜) :
    weakLpBidualCLM f hf (indicatorConstLp q hA hμA c) ∈
      range (inclusionInDoubleDual 𝕜 X) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let D : ℕ → Set S := fun n ↦ A ∩ {s | ‖hfm.mk f s‖ ≤ n}
  have hD (n) : MeasurableSet (D n) :=
    hA.inter (hfm.stronglyMeasurable_mk.norm.measurable measurableSet_Iic)
  have hμD (n) : μ (D n) ≠ ∞ := ne_top_of_le_ne_top hμA (measure_mono inter_subset_left)
  have hfi (n) : IntegrableOn f (D n) μ := by
    refine Measure.integrableOn_of_bounded (M := n) (hμD n) hfm ?_
    filter_upwards [ae_restrict_of_ae hfm.ae_eq_mk, ae_restrict_mem (hD n)] with s hs hDs
    exact hs ▸ hDs.2
  have hlim : Tendsto (fun n ↦ indicatorConstLp q (hD n) (hμD n) c) atTop
      (𝓝 (indicatorConstLp q hA hμA c)) := by
    apply tendsto_toLp_of_ae_tendsto_of_norm_le hq
      (fun n ↦ memLp_indicator_const q (hD n).nullMeasurableSet c (.inr (hμD n)))
      (indicatorConstLp_coeFn (p := q) (hs := hA) (hμs := hμA) (c := c))
    · intro n
      exact .of_forall fun s ↦ norm_indicator_le_of_subset inter_subset_left (fun _ ↦ c) s
    · refine .of_forall fun s ↦ ?_
      by_cases hs : s ∈ A
      · obtain ⟨N, hN⟩ := exists_nat_ge ‖hfm.mk f s‖
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [D, hs, hN.trans (Nat.cast_le.2 hn)]
      · simp [D, hs]
  have hR : IsClosed (range (inclusionInDoubleDual 𝕜 X)) :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
  exact hR.mem_of_tendsto ((weakLpBidualCLM f hf).continuous.tendsto _ |>.comp hlim)
    (.of_forall fun n ↦ ⟨c • ∫ s in D n, f s ∂μ,
      (weakLpBidualCLM_indicator hf (hD n) (hμD n) c (hfi n)).symm⟩)

private theorem weakLpBidualCLM_mem_range [CompleteSpace X]
    (hq : q ≠ ∞) (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ) :
    weakLpBidualCLM f hf φ ∈ range (inclusionInDoubleDual 𝕜 X) := by
  have hR : IsClosed (range (inclusionInDoubleDual 𝕜 X)) :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
  refine Lp.induction hq (fun φ ↦ weakLpBidualCLM f hf φ ∈
    range (inclusionInDoubleDual 𝕜 X)) ?_ ?_ (hR.preimage (weakLpBidualCLM f hf).continuous) φ
  · intro c A hA hμA
    exact weakLpBidualCLM_indicator_mem_range hq hfm hf hA hμA.ne c
  · rintro u v _ _ _ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by simp only [map_add, hx, hy]⟩

/-- The Pettis integration operator of an a.e. strongly measurable, scalarly Lᵖ function,
acting on scalar `L^q` multipliers. The finite conjugate exponent `q` includes `q = 1`. -/
def weakLpIntegralCLM [CompleteSpace X] (hq : q ≠ ∞) (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) : Lp 𝕜 q μ →L[𝕜] X :=
  (weakLpBidualCLM f hf).liftDoubleDual (weakLpBidualCLM_mem_range hq hfm hf)

/-- Scalar evaluations characterize the weak-Lᵖ integration operator. -/
@[simp]
theorem strongDual_apply_weakLpIntegralCLM [CompleteSpace X] (hq : q ≠ ∞)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    (φ : Lp 𝕜 q μ) (x' : StrongDual 𝕜 X) :
    x' (weakLpIntegralCLM hq hfm hf φ) = ∫ s, φ s * x' (f s) ∂μ := by
  rw [← dual_def 𝕜 X, weakLpIntegralCLM,
    ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual, weakLpBidualCLM_apply]

/-- The weak-Lᵖ integral is the unique vector with the prescribed scalar pairings. -/
theorem weakLpIntegralCLM_apply_eq_iff [CompleteSpace X] (hq : q ≠ ∞)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    (φ : Lp 𝕜 q μ) (x : X) : weakLpIntegralCLM hq hfm hf φ = x ↔
      ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, φ s * x' (f s) ∂μ := by
  constructor
  · intro h x'
    rw [← h, strongDual_apply_weakLpIntegralCLM]
  · intro h
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2
    intro x'
    rw [strongDual_apply_weakLpIntegralCLM, h]

/-- The weak-Lᵖ integration operator is bounded by the scalar-evaluation operator. -/
theorem norm_weakLpIntegralCLM_le [CompleteSpace X] (hq : q ≠ ∞)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) :
    ‖weakLpIntegralCLM hq hfm hf‖ ≤ ‖scalarEvalLp f (.id 𝕜 _) hf‖ := by
  set T := scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hf
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun φ ↦ ?_
  rw [weakLpIntegralCLM, ContinuousLinearMap.norm_liftDoubleDual_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' ↦ ?_
  rw [weakLpBidualCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]
  calc _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ * ‖φ‖ * ‖T x'‖ :=
        (ContinuousLinearMap.mul 𝕜 𝕜).norm_lpPairing_apply_apply_le φ (T x')
    _ ≤ 1 * ‖φ‖ * (‖T‖ * ‖x'‖) := by
      gcongr
      exacts [ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜, T.le_opNorm x']
    _ = ‖T‖ * ‖φ‖ * ‖x'‖ := by ring

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- **Weak-Lᵖ Pettis criterion.** If `f` is a.e. strongly measurable and every scalar
evaluation belongs to Lᵖ, then every `L^q` multiplier makes `f` Pettis integrable, for
finite `q` conjugate to `p`. In particular this covers `p = ∞`, `q = 1`, without any
σ-finiteness assumption on the measure. -/
theorem pettisIntegrable_smul_of_weak_memLp [CompleteSpace X] (hq : q ≠ ∞)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {φ : S → 𝕜} (hφ : MemLp φ q μ) : PettisIntegrable 𝕜 (fun s ↦ φ s • f s) μ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  refine pettisIntegrable_iff.2 ⟨weaklyIntegrable_smul_of_weak_memLp hf hφ, fun A hA ↦ ?_⟩
  refine ⟨weakLpIntegralCLM hq hfm hf ((hφ.indicator hA.nullMeasurableSet).toLp _), fun x' ↦ ?_⟩
  rw [strongDual_apply_weakLpIntegralCLM]
  calc
    _ = ∫ s, A.indicator φ s * x' (f s) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(hφ.indicator hA.nullMeasurableSet).coeFn_toLp] with s hs
      rw [hs]
    _ = _ := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      exact .of_forall fun s ↦ by by_cases hs : s ∈ A <;> simp [hs]

/-- The weak-Lᵖ integration operator evaluates to the Pettis integral of the multiplier
product, using any representative of the scalar `L^q` class. -/
theorem weakLpIntegralCLM_toLp [CompleteSpace X] (hq : q ≠ ∞)
    (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ)
    {φ : S → 𝕜} (hφ : MemLp φ q μ) :
    weakLpIntegralCLM hq hfm hf (hφ.toLp φ) = pettisIntegral 𝕜 μ (fun s ↦ φ s • f s) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2
  intro x'
  rw [strongDual_apply_weakLpIntegralCLM,
    (pettisIntegrable_smul_of_weak_memLp hq hfm hf hφ).strongDual_apply_pettisIntegral]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with s hs
  simp [hs]

omit [p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- On a finite measure space, an a.e. strongly measurable function with all scalar
evaluations in Lᵖ is Pettis integrable for `p > 1`, including `p = ∞`. -/
theorem pettisIntegrable_of_weak_memLp [CompleteSpace X] [IsFiniteMeasure μ]
    (hp : 1 < p) (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) :
    PettisIntegrable 𝕜 f μ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hq : p.conjExponent ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).2 hp).ne
  simpa only [one_smul] using
    pettisIntegrable_smul_of_weak_memLp hq hfm hf (memLp_const (1 : 𝕜))

end TauCeti
