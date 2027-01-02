/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.WithDensity.Trim
import TauCeti.Order.Interval.Finite
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.Martingale
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# The Itô isometry for simple processes

Let `M` be a martingale, let `t` be a time such that the increment `M t - M ⊥` is square integrable,
and let `ν` be a measure on `ι × Ω` which gives every predictable rectangle `(u, v] × A`,
`u ≤ v ≤ t`, `A ∈ 𝓕 u`, the mass `E[1_A ‖M v - M u‖²]`. If `M` is Hilbert-valued and square
integrable at time `t`, this mass is `E[1_A (‖M v‖² - ‖M u‖²)]`, by
`MeasureTheory.Martingale.setLIntegral_eNorm_sub_sq`. So `ν` can be the Doléans measure
`ν ((u, v] × A) = E[1_A (Q v - Q u)]` of any increasing process `Q` such that `‖M‖² - Q` is a
martingale, in particular of the predictable quadratic variation `Q = ⟨M⟩`. For a simple process `V`
and a continuous bilinear map `B` with values in a Hilbert space,

`E‖(V ●[B] M) t‖² ≤ ‖B‖² ∫_{(⊥, t] × Ω} ‖V‖² dν`,

with equality if `‖B e x‖ = ‖e‖ ‖x‖` for all `e` and `x`. So the elementary integral at time `t` is
bounded for the `L²(ν)` norm of the integrand. To extend it by continuity to all square-integrable
predictable integrands one also needs the simple processes to be dense among them, which
`TauCeti.SimpleProcess.denseRange_toL2Predictable` proves if `ν` is finite and `ι` has a countable
cofinal sequence and an order-closed topology. In the case of equality the elementary integral is
isometric for the `L²` norm of the restriction of `ν` to `(⊥, t] × Ω`, but not for the full `L²(ν)`
norm: the integral at time `t` ignores the integrand after `t` and at time `⊥`.

Both statements hold over each interval `(s, t]` such that `M t - M s` is square integrable, and
each event known at time `s`. In the case of equality this says that `‖V‖² dν` plays for the
martingale `V ●[B] M` the role of `ν` for `M`.

The intervals of `V` may overlap, and `ν` only has to be controlled on the interval considered. The
proof cuts `(s, t]` at the end points of the intervals of `V`: on each piece `V` is constant in time
and known at the left end point, and the increments of the martingale `V ●[B] M` over the pieces are
orthogonal. For the inequality it is enough that `ν` dominates the masses `E[1_A ‖M v - M u‖²]`, and
`M` may take its values in any Banach space. The module
`TauCeti.Probability.Process.SimpleProcess.Isometry` expresses the same second moment, for disjoint
intervals, as a sum over the intervals of `V`.

## Main results

* `TauCeti.SimpleProcess.setLIntegral_eNorm_integral_sub_sq_le`,
  `TauCeti.SimpleProcess.setLIntegral_eNorm_integral_sub_sq_eq`: the inequality and the equality
  over an interval `(s, t]` and an event known at time `s`.
* `TauCeti.SimpleProcess.lintegral_eNorm_integral_sq_le`,
  `TauCeti.SimpleProcess.lintegral_eNorm_integral_sq_eq`: the second moment of the elementary
  integral at time `t`; the equality is the **Itô isometry** for simple processes.
* `TauCeti.SimpleProcess.eLpNorm_integral_sub_le`: the inequality over `(s, t]` and an event `A`
  known at time `s`, as a bound between the `L²` seminorms of the increment on `A` and of `V` on
  `(s, t] × A`.
* `TauCeti.SimpleProcess.eLpNorm_integral_apply_le`: `‖(V ●[B] M) t‖_2 ≤ ‖B‖ ‖V‖_{L²(ν)}`, for the
  full `L²(ν)` norm.
* `TauCeti.SimpleProcess.integral_apply_ae_eq_of_ae_eq`: simple processes that are equal `ν`-almost
  everywhere on `(⊥, t] × Ω` have almost surely equal elementary integrals at time `t`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {ν : Measure (ι × Ω)} {M : ι → Ω → F}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace F] [CompleteSpace G]
  [SigmaFiniteFiltration P 𝓕] {B : E →L[ℝ] F →L[ℝ] G} {s t : ι} {A : Set Ω}

/-- Reduction to integrands constant in time. Let `r` be a relation compatible with addition, such
as `≤` or `=`. If `r` holds between `E[1_A ‖B v (M b - M a)‖²]` and `c ∫_{(a, b] × A} ‖v‖² dν` for
all `s ≤ a ≤ b ≤ t`, `A ∈ 𝓕 a` and `v` known at time `a`, then it holds between
`E[1_A ‖(V ●[B] M) t - (V ●[B] M) s‖²]` and `c ∫_{(s, t] × A} ‖V‖² dν`. -/
private theorem setLIntegral_eNorm_integral_sub_sq_rel (V : SimpleProcess E 𝓕)
    (hM : Martingale M 𝓕 P) (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hA : MeasurableSet[𝓕 s] A)
    (r : ℝ≥0∞ → ℝ≥0∞ → Prop) (hr : ∀ a b c d, r a b → r c d → r (a + c) (b + d)) (c : ℝ≥0∞)
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → ∀ v : Ω → E, StronglyMeasurable[𝓕 a] v →
      ∀ A, MeasurableSet[𝓕 a] A →
        r (∫⁻ ω in A, ‖B (v ω) (M b ω - M a ω)‖ₑ ^ 2 ∂P)
          (c * ∫⁻ q in Ioc a b ×ˢ A, ‖v q.2‖ₑ ^ 2 ∂ν)) :
    r (∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P)
      (c * ∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν) := by
  refine Icc_induction_of_disjoint_Ioo (s := Icc s t) (p := V.endpoints)
    (Q := fun a b ↦ ∀ A, MeasurableSet[𝓕 a] A →
      r (∫⁻ ω in A, ‖(V ●[B] M) b ω - (V ●[B] M) a ω‖ₑ ^ 2 ∂P)
        (c * ∫⁻ q in Ioc a b ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν))
    (fun a b hab hs hdisj A hA ↦ ?_) (fun a m b ham hmb hs h₁ h₂ A hA ↦ ?_) hst
    Subset.rfl A hA
  · -- On `(a, b]` the process is constant in time, with the value `V b` known at time `a`.
    have hV (e : ι) (he : e ∈ V.endpoints) : e ∉ Ioo a b := disjoint_left.1 hdisj he
    simp only [V.integral_apply_sub_integral_apply M hab hV]
    rw [setLIntegral_congr_fun (measurableSet_Ioc.prod (𝓕.le a A hA))
      (g := fun q ↦ ‖V b q.2‖ₑ ^ 2) fun q hq ↦ by simp only [V.apply_eq_of_mem_Ioc hV hq.1]]
    exact h a b (hs (left_mem_Icc.2 hab)).1 hab (hs (right_mem_Icc.2 hab)).2 (V b)
      (V.stronglyMeasurable_apply_of_notMem_Ioo hV) A hA
  · have ha : s ≤ a := (hs (left_mem_Icc.2 (ham.trans hmb))).1
    have hb : b ≤ t := (hs (right_mem_Icc.2 (ham.trans hmb))).2
    have hNb : MemLp ((V ●[B] M) b - (V ●[B] M) a) 2 P :=
      V.memLp_integral_apply_sub (ham.trans hmb) fun u hau hub ↦
        hM.memLp_sub_of_le ha hau (hub.trans hb) one_le_two ht
    have hA' := 𝓕.mono ham A hA
    rw [(V.martingale_integral hM).setLIntegral_eNorm_sub_sq_eq_add ham hmb hNb hA',
      ← Ioc_union_Ioc_eq_Ioc ham hmb, union_prod, lintegral_union
        (measurableSet_Ioc.prod (𝓕.le a A hA))
        ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_left _ _), mul_add]
    exact hr _ _ _ _ (h₁ A hA) (h₂ A hA')

/-- **Second moment of the increments of the elementary integral.** Let `M` be a martingale with
values in a Banach space, let `s ≤ t` be such that the increment `M t - M s` is square integrable,
and let `ν` be a measure on `ι × Ω` with `E[1_A ‖M v - M u‖²] ≤ ν ((u, v] × A)` for all
`s ≤ u ≤ v ≤ t` and `A ∈ 𝓕 u`. For a simple process `V`, a continuous bilinear map `B` with values
in a Hilbert space and `A ∈ 𝓕 s`,
`E[1_A ‖(V ●[B] M) t - (V ●[B] M) s‖²] ≤ ‖B‖² ∫_{(s, t] × A} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_integral_sub_sq_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  refine V.setLIntegral_eNorm_integral_sub_sq_rel hM hst ht hA (· ≤ ·)
    (fun _ _ _ _ ↦ add_le_add) _ fun a b ha hab hb v hv A hA ↦ ?_
  have hg : AEMeasurable (fun ω ↦ ‖M b ω - M a ω‖ₑ ^ 2) P :=
    ((hM.integrable b).aestronglyMeasurable.sub
      (hM.integrable a).aestronglyMeasurable).eNorm.pow_const 2
  calc ∫⁻ ω in A, ‖B (v ω) (M b ω - M a ω)‖ₑ ^ 2 ∂P
    _ ≤ ∫⁻ ω in A, ‖B‖ₑ ^ 2 * (‖v ω‖ₑ ^ 2 * ‖M b ω - M a ω‖ₑ ^ 2) ∂P := by
      gcongr with ω
      rw [← mul_pow, ← mul_pow, ← mul_assoc]
      gcongr
      exact B.le_opENorm₂ _ _
    _ = ‖B‖ₑ ^ 2 * ∫⁻ ω in A, ‖v ω‖ₑ ^ 2 * ‖M b ω - M a ω‖ₑ ^ 2 ∂P :=
      lintegral_const_mul' _ _ (by finiteness)
    _ ≤ ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc a b ×ˢ A, ‖v q.2‖ₑ ^ 2 ∂ν := by
      gcongr
      exact setLIntegral_mul_le_setLIntegral_prod_of_forall_setLIntegral_le (𝓕.le a) hg
        (hv.eNorm.pow_const 2) (hν a b ha hab hb) hA

/-- **Isometry for the increments of the elementary integral.** Let `M` be a martingale with values
in a Banach space, let `s ≤ t` be such that the increment `M t - M s` is square integrable, and let
`ν` be a measure on `ι × Ω` with `ν ((u, v] × A) = E[1_A ‖M v - M u‖²]` for all `s ≤ u ≤ v ≤ t` and
`A ∈ 𝓕 u`. For a simple process `V`, a continuous bilinear map `B` with values in a Hilbert space
such that `‖B e x‖ = ‖e‖ ‖x‖` and `A ∈ 𝓕 s`,
`E[1_A ‖(V ●[B] M) t - (V ●[B] M) s‖²] = ∫_{(s, t] × A} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_integral_sub_sq_eq (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  rw [← one_mul (∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν)]
  refine V.setLIntegral_eNorm_integral_sub_sq_rel hM hst ht hA (· = ·)
    (fun _ _ _ _ ↦ congrArg₂ _) _ fun a b ha hab hb v hv A hA ↦ ?_
  have hg : AEMeasurable (fun ω ↦ ‖M b ω - M a ω‖ₑ ^ 2) P :=
    ((hM.integrable b).aestronglyMeasurable.sub
      (hM.integrable a).aestronglyMeasurable).eNorm.pow_const 2
  rw [one_mul, ← setLIntegral_mul_eq_setLIntegral_prod_of_forall_setLIntegral_eq (𝓕.le a) hg
    (hv.eNorm.pow_const 2) (hν a b ha hab hb) hA]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, hB, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_pow]

/-- **Second moment of the elementary integral.** Let `M` be a martingale with values in a Banach
space such that `M t - M ⊥` is square integrable, and let `ν` be a measure on `ι × Ω` with
`E[1_A ‖M v - M u‖²] ≤ ν ((u, v] × A)` for all `u ≤ v ≤ t` and `A ∈ 𝓕 u`. For a simple process `V`
and a continuous bilinear map `B` with values in a Hilbert space,
`E‖(V ●[B] M) t‖² ≤ ‖B‖² ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_eNorm_integral_sq_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (ht : MemLp (M t - M ⊥) 2 P) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using V.setLIntegral_eNorm_integral_sub_sq_le (B := B) hM (fun u v _ ↦ hν u v)
    bot_le ht .univ

/-- **The Itô isometry for simple processes.** Let `M` be a martingale with values in a Banach
space such that `M t - M ⊥` is square integrable, and let `ν` be a measure on `ι × Ω` with
`ν ((u, v] × A) = E[1_A ‖M v - M u‖²]` for all `u ≤ v ≤ t` and `A ∈ 𝓕 u`. For a simple process `V`
and a continuous bilinear map `B` with values in a Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`,
`E‖(V ●[B] M) t‖² = ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_eNorm_integral_sq_eq (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P) (ht : MemLp (M t - M ⊥) 2 P) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P = ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using V.setLIntegral_eNorm_integral_sub_sq_eq (B := B) hM hB (fun u v _ ↦ hν u v)
    bot_le ht .univ

/-- Let `M` be a martingale, let `s ≤ t` be such that the increment `M t - M s` is square
integrable, and let `ν` dominate the masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles
`(u, v] × A` with `s ≤ u ≤ v ≤ t` and `A ∈ 𝓕 u`. Then for `A ∈ 𝓕 s` the `L²` seminorm on `A` of
the increment of the elementary integral over `(s, t]` is at most `‖B‖` times the `L²(ν)` seminorm
of the integrand on `(s, t] × A`. -/
theorem eLpNorm_integral_sub_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hst : s ≤ t) (ht : MemLp (M t - M s) 2 P) (hA : MeasurableSet[𝓕 s] A) :
    eLpNorm (fun ω ↦ (V ●[B] M) t ω - (V ●[B] M) s ω) 2 (P.restrict A) ≤
      ‖B‖ₑ * eLpNorm (uncurry ⇑V) 2 (ν.restrict (Ioc s t ×ˢ A)) := by
  have hN : AEStronglyMeasurable (fun ω ↦ (V ●[B] M) t ω - (V ●[B] M) s ω) (P.restrict A) :=
    ((V.integrable_integral_apply fun u _ ↦ hM.integrable u).sub
      (V.integrable_integral_apply fun u _ ↦ hM.integrable u)).aestronglyMeasurable.restrict
  have hV : AEStronglyMeasurable (uncurry ⇑V) (ν.restrict (Ioc s t ×ˢ A)) :=
    (V.isStronglyPredictable.mono 𝓕.predictable_le_prod).aestronglyMeasurable
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq_eq_lintegral hN,
    eLpNorm_two_sq_eq_lintegral hV]
  exact V.setLIntegral_eNorm_integral_sub_sq_le hM hν hst ht hA

/-- Let `M` be a martingale such that `M t - M ⊥` is square integrable, and let `ν` dominate the
masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A` with
`u ≤ v ≤ t` and `A ∈ 𝓕 u`. Then the elementary integral at time `t` is bounded from the `L²(ν)`
seminorm to the `L²` seminorm, with constant `‖B‖`. -/
theorem eLpNorm_integral_apply_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (ht : MemLp (M t - M ⊥) 2 P) :
    eLpNorm ((V ●[B] M) t) 2 P ≤ ‖B‖ₑ * eLpNorm (uncurry ⇑V) 2 ν := by
  have h := V.eLpNorm_integral_sub_le (B := B) hM (fun u v _ ↦ hν u v) bot_le ht .univ
  simp only [integral_bot, Pi.zero_apply, sub_zero, Measure.restrict_univ] at h
  exact h.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

/-- Let `M` be a martingale such that `M t - M ⊥` is square integrable, and let `ν` dominate the
masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A` with
`u ≤ v ≤ t` and `A ∈ 𝓕 u`. Then two simple processes that are equal `ν`-almost everywhere on
`(⊥, t] × Ω` have almost surely equal elementary integrals at time `t`. -/
theorem integral_apply_ae_eq_of_ae_eq (V : SimpleProcess E 𝓕) {W : SimpleProcess E 𝓕}
    (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (ht : MemLp (M t - M ⊥) 2 P)
    (hVW : uncurry ⇑V =ᵐ[ν.restrict (Ioc ⊥ t ×ˢ univ)] uncurry ⇑W) :
    (V ●[B] M) t =ᵐ[P] (W ●[B] M) t := by
  have h0 : uncurry ⇑(V - W) =ᵐ[ν.restrict (Ioc ⊥ t ×ˢ univ)] 0 := by
    rw [coe_sub]
    exact hVW.sub_eq
  -- The restriction of `ν` to `(⊥, t] × Ω` still dominates the masses of the rectangles.
  have h := (V - W).eLpNorm_integral_apply_le (B := B) (ν := ν.restrict (Ioc ⊥ t ×ˢ univ)) hM
    (fun u v huv hvt A hA ↦ (hν u v huv hvt A hA).trans_eq (Measure.restrict_eq_self ν
      (prod_mono (Ioc_subset_Ioc bot_le hvt) (subset_univ A))).symm) ht
  rw [eLpNorm_congr_ae h0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff two_ne_zero, integral_sub_left] at h
  exact Filter.eventuallyEq_iff_sub.2 h

end TauCeti.SimpleProcess
