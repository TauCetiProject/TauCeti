/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Fourier

/-!
# Plane waves in `L²` of a finite measure

For a finite measure `F` on a real inner product space `E` and `t : E`, the plane wave
`ω ↦ exp(i⟪ω, t⟫)` has modulus one, so it lies in every `Lᵖ(F)`, in particular in `L²(F)`;
`MeasureTheory.Measure.expLp F t` is this element.
The inner products of plane waves are values of the characteristic function,
`⟪expLp F s, expLp F t⟫ = charFun F (t - s)` (`MeasureTheory.Measure.inner_expLp_expLp`).
For `E` complete and second countable the plane waves span a dense subspace of `L²(F)`
(`MeasureTheory.Measure.span_expLp_closure_eq_top`):
a function orthogonal to every plane wave has vanishing Fourier integrals against `F`, hence is
zero by `MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I`.

On the line, with frequencies scaled by `2π`, the inner products are the Fourier-convention
integrals `⟪expLp F (2πs), expLp F (2πt)⟫ = ∫ exp (2πiξ(t - s)) dF(ξ)`
(`MeasureTheory.Measure.inner_expLp_two_pi_mul`), and the scaled plane waves still span a dense
subspace (`MeasureTheory.Measure.span_expLp_two_pi_mul_closure_eq_top`).

These are the ingredients of the spectral representation of a stationary random field
(M. L. Stein, *Interpolation of Spatial Data*, Springer, 1999, §2.5–2.6, pp. 23–26).

Adapted from `expLp`, `inner_expLp_expLp` and `dense_span_expLp` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/RandomFields/Spectral.lean`.

## Main definitions

* `MeasureTheory.Measure.expLp F t`: the plane wave `ω ↦ exp(i⟪ω, t⟫)` as an element of `L²(F)`.
* `MeasureTheory.Measure.expSpan F`: the linear span of the plane waves in `L²(F)`.

## Main results

* `MeasureTheory.Measure.coeFn_expLp`: `expLp F t` is almost everywhere the plane wave.
* `MeasureTheory.Measure.inner_expLp_expLp`: `⟪expLp F s, expLp F t⟫ = charFun F (t - s)`.
* `MeasureTheory.Measure.span_expLp_closure_eq_top`: for `E` complete and second countable, the
  plane waves span a dense subspace of `L²(F)`; `MeasureTheory.Measure.topologicalClosure_expSpan`
  states this for `expSpan F`.
* `MeasureTheory.Measure.inner_expLp_two_pi_mul`,
  `MeasureTheory.Measure.span_expLp_two_pi_mul_closure_eq_top`: the same on the line, with
  frequencies scaled by `2π`.
* `MeasureTheory.Measure.expSpan_ne_top`: if `F` charges every nonempty open set of `E ≠ 0`, the
  linear span of the plane waves is not all of `L²(F)`.
* `MeasureTheory.Measure.not_completeSpace_expSpan`: if moreover `E` is complete and second
  countable, this span is incomplete.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped BoundedContinuousFunction ComplexConjugate ENNReal RealInnerProductSpace
  InnerProductSpace

namespace MeasureTheory.Measure

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The plane wave `ω ↦ exp(i⟪ω, t⟫)` lies in every `Lᵖ` of a finite measure: it has
modulus `1`. -/
theorem memLp_exp_inner_mul_I {p : ℝ≥0∞} (F : Measure E) [IsFiniteMeasure F] (t : E) :
    MemLp (fun ω : E ↦ exp ((⟪ω, t⟫ : ℂ) * I)) p F := by
  refine MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
  rw [norm_exp_ofReal_mul_I]

/-- The plane wave `ω ↦ exp(i⟪ω, t⟫)` as an element of `L²(F)`. -/
def expLp (F : Measure E) [IsFiniteMeasure F] (t : E) : Lp ℂ 2 F :=
  (memLp_exp_inner_mul_I F t).toLp _

/-- `expLp F t` is the `L²(F)` class of the plane wave `ω ↦ exp(i⟪ω, t⟫)`. -/
theorem expLp_def (F : Measure E) [IsFiniteMeasure F] (t : E) :
    expLp F t = (memLp_exp_inner_mul_I F t).toLp _ := by
  rw [expLp]

/-- `expLp F t` is almost everywhere the plane wave `ω ↦ exp(i⟪ω, t⟫)`. -/
theorem coeFn_expLp (F : Measure E) [IsFiniteMeasure F] (t : E) :
    expLp F t =ᵐ[F] fun ω ↦ exp ((⟪ω, t⟫ : ℂ) * I) := by
  rw [expLp_def]
  exact MemLp.coeFn_toLp _

/-- The `L²(F)` inner product of two plane waves is the characteristic function of `F` at the
difference of their frequencies. -/
@[simp] theorem inner_expLp_expLp (F : Measure E) [IsFiniteMeasure F] (s t : E) :
    ⟪expLp F s, expLp F t⟫_ℂ = charFun F (t - s) := by
  rw [L2.inner_def, charFun_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expLp F s, coeFn_expLp F t] with ω hs ht
  rw [hs, ht, RCLike.inner_apply, ← TauCeti.exp_mul_conj_exp_inner, mul_comm]

/-- The linear span of the plane waves in `L²(F)`, without taking its closure. -/
def expSpan (F : Measure E) [IsFiniteMeasure F] : Submodule ℂ (Lp ℂ 2 F) :=
  Submodule.span ℂ (Set.range (expLp F))

/-- `expSpan F` is the linear span of the range of `expLp F`. -/
theorem expSpan_def (F : Measure E) [IsFiniteMeasure F] :
    expSpan F = Submodule.span ℂ (Set.range (expLp F)) :=
  (rfl)

/-- The elements of `expSpan F` are the finite linear combinations of plane waves. -/
theorem mem_expSpan_iff (F : Measure E) [IsFiniteMeasure F] {f : Lp ℂ 2 F} :
    f ∈ expSpan F ↔ ∃ c : E →₀ ℂ, (c.sum fun t a ↦ a • expLp F t) = f :=
  Finsupp.mem_span_range_iff_exists_finsupp

/-- Plane waves lie in their linear span. -/
@[simp] theorem expLp_mem_expSpan (F : Measure E) [IsFiniteMeasure F] (t : E) :
    expLp F t ∈ expSpan F :=
  Submodule.subset_span ⟨t, rfl⟩

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- For `E` complete and second countable, the plane waves span a dense subspace of `L²(F)`. -/
theorem span_expLp_closure_eq_top [CompleteSpace E] [SecondCountableTopology E]
    (F : Measure E) [IsFiniteMeasure F] :
    (Submodule.span ℂ (Set.range (expLp F))).topologicalClosure = ⊤ := by
  refine Submodule.topologicalClosure_eq_top_iff.mpr (eq_bot_iff.mpr fun g hg ↦ ?_)
  -- `g` is orthogonal to `expLp F (-t)`, so its Fourier integral at `t` vanishes.
  have h (t : E) : ∫ ω, g ω * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0 := by
    rw [← (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨-t, rfl⟩),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expLp F (-t)] with ω hω
    rw [RCLike.inner_apply, hω, TauCeti.conj_exp_inner_mul_I, neg_neg]
  refine (Submodule.mem_bot ℂ).mpr (Lp.ext ?_)
  exact (Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I
    ((Lp.memLp g).integrable one_le_two) h).trans (Lp.coeFn_zero ℂ 2 F).symm

/-! ### The linear span of the plane waves -/

/-- For `E` complete and second countable, `expSpan F` is dense in `L²(F)`. -/
@[simp] theorem topologicalClosure_expSpan [CompleteSpace E] [SecondCountableTopology E]
    (F : Measure E) [IsFiniteMeasure F] : (expSpan F).topologicalClosure = ⊤ := by
  rw [expSpan_def, span_expLp_closure_eq_top]

/-- Every element of the linear span of the plane waves is almost everywhere equal to a bounded
continuous function. -/
theorem exists_boundedContinuousFunction_ae_eq_of_mem_expSpan {F : Measure E} [IsFiniteMeasure F]
    {f : Lp ℂ 2 F} (hf : f ∈ expSpan F) : ∃ g : E →ᵇ ℂ, f =ᵐ[F] g := by
  have hle : expSpan F ≤ (BoundedContinuousFunction.toLp 2 F ℂ : (E →ᵇ ℂ) →L[ℂ] Lp ℂ 2 F).range :=
    Submodule.span_le.2 <| by
      rintro _ ⟨t, rfl⟩
      refine ⟨.innerProbChar t, Lp.ext ?_⟩
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 F ℂ (.innerProbChar t),
        coeFn_expLp F t] with ω h₁ h₂
      exact h₁.trans ((BoundedContinuousFunction.innerProbChar_apply t ω).trans h₂.symm)
  obtain ⟨g, rfl⟩ := hle hf
  exact ⟨g, BoundedContinuousFunction.coeFn_toLp 2 F ℂ g⟩

/-- If `F` charges every nonempty open set and `E ≠ 0`, the plane waves do not span `L²(F)`: the
indicator of an open half-space is not almost everywhere equal to any continuous function. -/
theorem expSpan_ne_top [Nontrivial E] (F : Measure E) [IsFiniteMeasure F] [F.IsOpenPosMeasure] :
    expSpan F ≠ ⊤ := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hneg : IsOpen {ω : E | ⟪ω, v⟫ < 0} := isOpen_lt (by fun_prop) continuous_const
  have hpos : IsOpen {ω : E | 0 < ⟪ω, v⟫} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨g, hg⟩ := exists_boundedContinuousFunction_ae_eq_of_mem_expSpan
    (h ▸ Submodule.mem_top : indicatorConstLp 2 hpos.measurableSet (measure_ne_top F _) (1 : ℂ) ∈
      expSpan F)
  replace hg := indicatorConstLp_coeFn.symm.trans hg
  have hg0 : Set.EqOn g (fun _ ↦ 0) {ω | ⟪ω, v⟫ < 0} := by
    refine eqOn_open_of_ae_eq (μ := F) ?_ hneg g.continuous.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem hneg.measurableSet] with ω hω hω0
    have hω1 : ω ∉ {ω : E | 0 < ⟪ω, v⟫} := not_lt.2 (le_of_lt hω0)
    rw [← hω, Set.indicator_of_notMem hω1]
  have hg1 : Set.EqOn g (fun _ ↦ 1) {ω | 0 < ⟪ω, v⟫} := by
    refine eqOn_open_of_ae_eq (μ := F) ?_ hpos g.continuous.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem hpos.measurableSet] with ω hω hω0
    rw [← hω, Set.indicator_of_mem hω0]
  -- On the line through `v`, `g` is `0` on one side of the origin and `1` on the other.
  have hc : Continuous fun s : ℝ ↦ g (s • v) := by fun_prop
  have hv' : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
  have h0 : Set.EqOn (fun s : ℝ ↦ g (s • v)) (fun _ ↦ 0) (Set.Iio 0) := fun s hs ↦ hg0 <| by
    simpa only [Set.mem_ofPred_eq, real_inner_smul_left] using mul_neg_of_neg_of_pos hs hv'
  have h1 : Set.EqOn (fun s : ℝ ↦ g (s • v)) (fun _ ↦ 1) (Set.Ioi 0) := fun s hs ↦ hg1 <| by
    simpa only [Set.mem_ofPred_eq, real_inner_smul_left] using mul_pos hs hv'
  exact zero_ne_one <|
    (h0.closure hc continuous_const (closure_Iio (0 : ℝ) ▸ Set.self_mem_Iic)).symm.trans
      (h1.closure hc continuous_const (closure_Ioi (0 : ℝ) ▸ Set.self_mem_Ici))

/-- For `E ≠ 0` complete and second countable, if `F` charges every nonempty open set, the linear
span of the plane waves is incomplete. -/
theorem not_completeSpace_expSpan [Nontrivial E] [CompleteSpace E] [SecondCountableTopology E]
    (F : Measure E) [IsFiniteMeasure F] [F.IsOpenPosMeasure] : ¬CompleteSpace (expSpan F) := by
  intro h
  refine expSpan_ne_top F ?_
  rw [← (completeSpace_coe_iff_isComplete.1 h).isClosed.submodule_topologicalClosure_eq,
    topologicalClosure_expSpan]

/-! ### Plane waves on the line with `2π`-scaled frequencies -/

/-- On the line, the `L²(F)` inner product of the plane waves at the frequencies `2πs` and `2πt`
is the Fourier-convention integral `∫ exp (2πiξ(t - s)) dF(ξ)`. -/
theorem inner_expLp_two_pi_mul (F : Measure ℝ) [IsFiniteMeasure F] (s t : ℝ) :
    ⟪expLp F (2 * Real.pi * s), expLp F (2 * Real.pi * t)⟫_ℂ =
      ∫ ξ, exp (2 * Real.pi * ξ * ((t - s : ℝ) : ℂ) * I) ∂F := by
  rw [inner_expLp_expLp]
  simp_rw [← TauCeti.fourierAtom_neg_real]
  rw [TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul, smul_eq_mul]
  congr 1
  ring

/-- The plane waves `ξ ↦ exp (2πitξ)` span a dense subspace of `L²(F)` for every finite measure
`F` on the line. -/
theorem span_expLp_two_pi_mul_closure_eq_top (F : Measure ℝ) [IsFiniteMeasure F] :
    (Submodule.span ℂ (Set.range fun t : ℝ ↦ expLp F (2 * Real.pi * t))).topologicalClosure =
      ⊤ := by
  have hsurj : Function.Surjective fun t : ℝ ↦ 2 * Real.pi * t :=
    mul_left_surjective₀ (by positivity)
  rw [← Function.comp_def (expLp F) (fun t : ℝ ↦ 2 * Real.pi * t), hsurj.range_comp]
  exact span_expLp_closure_eq_top F

end MeasureTheory.Measure
