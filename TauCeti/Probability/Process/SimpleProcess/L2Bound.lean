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

/-!
# The Itô isometry for simple processes

Let `M` be a martingale and let `ν` be a measure on `ι × Ω` which gives every predictable rectangle
`(s, t] × A`, `A ∈ 𝓕 s`, the mass `E[1_A ‖M t - M s‖²]`. If `M` is Hilbert-valued, this mass is
`E[1_A (‖M t‖² - ‖M s‖²)]`, by `MeasureTheory.Martingale.setLIntegral_eNorm_sub_sq`. So `ν` can be
the Doléans measure `ν ((s, t] × A) = E[1_A (Q t - Q s)]` of any increasing process `Q` such that
`‖M‖² - Q` is a martingale, in particular of the predictable quadratic variation `Q = ⟨M⟩`. For a
simple process `V` and a continuous bilinear map `B` with values in a Hilbert space,

`E‖(V ●[B] M) t‖² ≤ ‖B‖² ∫_{(⊥, t] × Ω} ‖V‖² dν`,

with equality if `‖B e x‖ = ‖e‖ ‖x‖` for all `e` and `x`. So the elementary integral at time `t` is
bounded, or isometric, for the `L²(ν)` norm of the integrand, which is what extends it to all
square-integrable predictable integrands.

Both statements hold over each interval `(s, t]` and each event known at time `s`. In the case of
equality this says that `‖V‖² dν` plays for the martingale `V ●[B] M` the role of `ν` for `M`.

The intervals of `V` may overlap, and `ν` only has to be controlled up to the time considered. The
proof cuts `(s, t]` at the end points of the intervals of `V`: on each piece `V` is constant in time
and known at the left end point, and the increments of the martingale `V ●[B] M` over the pieces are
orthogonal. For the inequality it is enough that `ν` dominates the masses `E[1_A ‖M t - M s‖²]`, and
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
* `TauCeti.SimpleProcess.eLpNorm_integral_apply_le`: `‖(V ●[B] M) t‖_2 ≤ ‖B‖ ‖V‖_{L²(ν)}`.
* `TauCeti.SimpleProcess.integral_apply_ae_eq_of_ae_eq`: simple processes that are equal `ν`-almost
  everywhere have almost surely equal elementary integrals.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.SimpleProcess

/-! ### Weights known at the initial time -/

section Weight

variable {T Ω : Type*} [MeasurableSpace T] {m mΩ : MeasurableSpace Ω} {ν : Measure (T × Ω)}
  {P : Measure Ω} {S : Set T} {g f : Ω → ℝ≥0∞} {A : Set Ω}

/-- The measure `g dP` on `A` and the second marginal `ρ` of `ν` on `S × A`: their masses, and the
integrals of functions against them. -/
private theorem exists_measure_setLIntegral_mul (hm : m ≤ mΩ) (hg : AEMeasurable g P) :
    ∃ κ ρ : Measure Ω, (∀ A', MeasurableSet[m] A' →
        κ A' = ∫⁻ ω in A' ∩ A, g ω ∂P ∧ ρ A' = ν (S ×ˢ (A' ∩ A))) ∧
      ∀ f : Ω → ℝ≥0∞, Measurable[m] f → ∫⁻ ω, f ω ∂κ = ∫⁻ ω in A, f ω * g ω ∂P ∧
        ∫⁻ ω, f ω ∂ρ = ∫⁻ q in S ×ˢ A, f q.2 ∂ν := by
  refine ⟨(P.restrict A).withDensity g, (ν.restrict (S ×ˢ A)).map Prod.snd,
    fun A' hA' ↦ ⟨?_, ?_⟩, fun f hf ↦ ⟨?_, lintegral_map (hf.mono hm le_rfl) measurable_snd⟩⟩
  · rw [withDensity_apply _ (hm _ hA'), Measure.restrict_restrict (hm _ hA')]
  · rw [Measure.map_apply measurable_snd (hm _ hA'),
      Measure.restrict_apply (measurable_snd (hm _ hA'))]
    congr 1
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  · rw [lintegral_withDensity_eq_lintegral_mul₀' hg.restrict (hf.mono hm le_rfl).aemeasurable]
    exact lintegral_congr fun ω ↦ mul_comm _ _

/-- If `ν` dominates the masses `∫_A g dP` on the rectangles `S × A` with `A` in a sub-σ-algebra,
the same holds with a weight measurable for this σ-algebra. -/
private theorem setLIntegral_mul_le (hm : m ≤ mΩ)
    (hν : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, g ω ∂P ≤ ν (S ×ˢ A))
    (hf : Measurable[m] f) (hg : AEMeasurable g P) (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, f ω * g ω ∂P ≤ ∫⁻ q in S ×ˢ A, f q.2 ∂ν := by
  obtain ⟨κ, ρ, hmass, hint⟩ := exists_measure_setLIntegral_mul (ν := ν) (S := S) (A := A) hm hg
  rw [← (hint f hf).1, ← (hint f hf).2]
  refine lintegral_le_lintegral_of_forall_measure_le hm (fun A' hA' ↦ ?_) hf
  rw [(hmass A' hA').1, (hmass A' hA').2]
  exact hν _ (hA'.inter hA)

/-- If `ν` gives the rectangles `S × A`, with `A` in a sub-σ-algebra, the masses `∫_A g dP`, the
same holds with a weight measurable for this σ-algebra. -/
private theorem setLIntegral_mul_eq (hm : m ≤ mΩ)
    (hν : ∀ A, MeasurableSet[m] A → ν (S ×ˢ A) = ∫⁻ ω in A, g ω ∂P)
    (hf : Measurable[m] f) (hg : AEMeasurable g P) (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, f ω * g ω ∂P = ∫⁻ q in S ×ˢ A, f q.2 ∂ν := by
  obtain ⟨κ, ρ, hmass, hint⟩ := exists_measure_setLIntegral_mul (ν := ν) (S := S) (A := A) hm hg
  have h A' (hA' : MeasurableSet[m] A') : κ A' = ρ A' := by
    rw [(hmass A' hA').1, (hmass A' hA').2, hν _ (hA'.inter hA)]
  rw [← (hint f hf).1, ← (hint f hf).2]
  exact le_antisymm (lintegral_le_lintegral_of_forall_measure_le hm (fun A' hA' ↦ (h A' hA').le) hf)
    (lintegral_le_lintegral_of_forall_measure_le hm (fun A' hA' ↦ (h A' hA').ge) hf)

end Weight

/-! ### The elementary integral -/

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On an interval `(s, t]` with no end point of `V` in its interior, a simple process is constant
in time, with a value known at time `s`, and the increment of its elementary integrals is this value
paired with the increment of the integrator. -/
private theorem exists_forall_apply_eq_of_disjoint_Ioo [NormedAddCommGroup G] [NormedSpace ℝ G]
    [DecidableEq ι] (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) {s t : ι}
    (hst : s ≤ t) (h : Disjoint
      (↑(V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd) : Set ι) (Ioo s t)) :
    ∃ v : Ω → E, StronglyMeasurable[𝓕 s] v ∧ (∀ u ∈ Ioc s t, V u = v) ∧
      ∀ ω, (V ●[B] X) t ω - (V ●[B] X) s ω = B (v ω) (X t ω - X s ω) := by
  have hfst {p : ι × ι} (hp : p ∈ V.value.support) : p.1 ≤ s ∨ t ≤ p.1 := by
    by_contra! hc
    exact disjoint_left.1 h (by simpa using Or.inl ⟨p.2, by simpa using hp⟩) hc
  have hsnd {p : ι × ι} (hp : p ∈ V.value.support) : p.2 ≤ s ∨ t ≤ p.2 := by
    by_contra! hc
    exact disjoint_left.1 h (by simpa using Or.inr ⟨p.1, by simpa using hp⟩) hc
  refine ⟨fun ω ↦ ∑ p ∈ V.value.support with p.1 ≤ s ∧ t ≤ p.2, V.value p ω, ?_, ?_, ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
    exact (V.stronglyMeasurable_value p).mono (𝓕.mono (Finset.mem_filter.1 hp).2.1)
  · intro u hu
    ext ω
    rw [V.apply_of_ne_bot (bot_le.trans_lt hu.1).ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h₁ := hfst hp
    have h₂ := hsnd hp
    have : u ∈ Ioc p.1 p.2 ↔ p.1 ≤ s ∧ t ≤ p.2 := by grind
    simp only [indicator_apply, this]
  · intro ω
    rw [V.integral_apply_sub_integral_apply_eq_sum X hst, map_sum, sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h₁ := hfst hp
    have h₂ := hsnd hp
    have h₃ := V.le_of_mem_support_value p hp
    split_ifs with hc
    · rw [min_eq_right hc.2, max_eq_right hst, max_eq_left ((min_le_left _ _).trans hc.1)]
    · have : max s (min p.2 t) = max s (min p.1 t) := by grind
      rw [this, sub_self, map_zero]

variable [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {ν : Measure (ι × Ω)} {M : ι → Ω → F}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace F] [CompleteSpace G]
  [SigmaFiniteFiltration P 𝓕] {B : E →L[ℝ] F →L[ℝ] G} {s t : ι} {A : Set Ω}

/-- Reduction to integrands constant in time. Let `r` be a relation compatible with addition, such
as `≤` or `=`. If `r` holds between `E[1_A ‖B v (M b - M a)‖²]` and `c ∫_{(a, b] × A} ‖v‖² dν` for
all `a ≤ b ≤ t`, `A ∈ 𝓕 a` and `v` known at time `a`, then it holds between
`E[1_A ‖(V ●[B] M) t - (V ●[B] M) s‖²]` and `c ∫_{(s, t] × A} ‖V‖² dν`. -/
private theorem setLIntegral_eNorm_integral_sub_sq_rel (V : SimpleProcess E 𝓕)
    (hM : Martingale M 𝓕 P) (hst : s ≤ t) (ht : MemLp (M t) 2 P) (hA : MeasurableSet[𝓕 s] A)
    (r : ℝ≥0∞ → ℝ≥0∞ → Prop) (hr : ∀ a b c d, r a b → r c d → r (a + c) (b + d)) (c : ℝ≥0∞)
    (h : ∀ a b, a ≤ b → b ≤ t → ∀ v : Ω → E, StronglyMeasurable[𝓕 a] v →
      ∀ A, MeasurableSet[𝓕 a] A →
        r (∫⁻ ω in A, ‖B (v ω) (M b ω - M a ω)‖ₑ ^ 2 ∂P)
          (c * ∫⁻ q in Ioc a b ×ˢ A, ‖v q.2‖ₑ ^ 2 ∂ν)) :
    r (∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P)
      (c * ∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν) := by
  classical
  refine Icc_induction_of_disjoint_Ioo (s := Iic t)
    (p := V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd)
    (Q := fun a b ↦ ∀ A, MeasurableSet[𝓕 a] A →
      r (∫⁻ ω in A, ‖(V ●[B] M) b ω - (V ●[B] M) a ω‖ₑ ^ 2 ∂P)
        (c * ∫⁻ q in Ioc a b ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν))
    (fun a b hab hs hdisj A hA ↦ ?_) (fun a m b ham hmb hs h₁ h₂ A hA ↦ ?_) hst
    Icc_subset_Iic_self A hA
  · obtain ⟨v, hv, hVv, hinc⟩ := V.exists_forall_apply_eq_of_disjoint_Ioo B M hab hdisj
    simp only [hinc]
    rw [setLIntegral_congr_fun (measurableSet_Ioc.prod (𝓕.le a A hA))
      (g := fun q ↦ ‖v q.2‖ₑ ^ 2) fun q hq ↦ by simp only [hVv q.1 hq.1]]
    exact h a b hab (hs (right_mem_Icc.2 hab)) v hv A hA
  · have hb : b ≤ t := hs (right_mem_Icc.2 (ham.trans hmb))
    have hNb : MemLp ((V ●[B] M) b) 2 P :=
      V.memLp_integral_apply fun u hu ↦ hM.memLp_of_le (hu.trans hb) one_le_two ht
    have hA' := 𝓕.mono ham A hA
    rw [(V.martingale_integral hM).setLIntegral_eNorm_sub_sq_eq_add ham hmb hNb hA,
      ← Ioc_union_Ioc_eq_Ioc ham hmb, union_prod, lintegral_union
        (measurableSet_Ioc.prod (𝓕.le a A hA))
        ((Ioc_disjoint_Ioc_of_le le_rfl).set_prod_left _ _), mul_add]
    exact hr _ _ _ _ (h₁ A hA) (h₂ A hA')

/-- **Second moment of the increments of the elementary integral.** Let `M` be a martingale with
values in a Banach space, square integrable at time `t`, and let `ν` be a measure on `ι × Ω` with
`E[1_A ‖M v - M u‖²] ≤ ν ((u, v] × A)` for all `u ≤ v ≤ t` and `A ∈ 𝓕 u`. For a simple process `V`,
a continuous bilinear map `B` with values in a Hilbert space, `s ≤ t` and `A ∈ 𝓕 s`,
`E[1_A ‖(V ●[B] M) t - (V ●[B] M) s‖²] ≤ ‖B‖² ∫_{(s, t] × A} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_integral_sub_sq_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hst : s ≤ t) (ht : MemLp (M t) 2 P) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  refine V.setLIntegral_eNorm_integral_sub_sq_rel hM hst ht hA (· ≤ ·)
    (fun _ _ _ _ ↦ add_le_add) _ fun a b hab hb v hv A hA ↦ ?_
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
      exact setLIntegral_mul_le (𝓕.le a) (hν a b hab hb) (hv.eNorm.pow_const 2) hg hA

/-- **Isometry for the increments of the elementary integral.** Let `M` be a martingale with values
in a Banach space, square integrable at time `t`, and let `ν` be a measure on `ι × Ω` with
`ν ((u, v] × A) = E[1_A ‖M v - M u‖²]` for all `u ≤ v ≤ t` and `A ∈ 𝓕 u`. For a simple process `V`,
a continuous bilinear map `B` with values in a Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`, `s ≤ t`
and `A ∈ 𝓕 s`, `E[1_A ‖(V ●[B] M) t - (V ●[B] M) s‖²] = ∫_{(s, t] × A} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_integral_sub_sq_eq (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (hst : s ≤ t) (ht : MemLp (M t) 2 P) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  rw [← one_mul (∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν)]
  refine V.setLIntegral_eNorm_integral_sub_sq_rel hM hst ht hA (· = ·)
    (fun _ _ _ _ ↦ congrArg₂ _) _ fun a b hab hb v hv A hA ↦ ?_
  have hg : AEMeasurable (fun ω ↦ ‖M b ω - M a ω‖ₑ ^ 2) P :=
    ((hM.integrable b).aestronglyMeasurable.sub
      (hM.integrable a).aestronglyMeasurable).eNorm.pow_const 2
  rw [one_mul, ← setLIntegral_mul_eq (𝓕.le a) (hν a b hab hb) (hv.eNorm.pow_const 2) hg hA]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, hB, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_pow]

/-- **Second moment of the elementary integral.** Let `M` be a martingale with values in a Banach
space, square integrable at time `t`, and let `ν` be a measure on `ι × Ω` with
`E[1_A ‖M v - M u‖²] ≤ ν ((u, v] × A)` for all `u ≤ v ≤ t` and `A ∈ 𝓕 u`. For a simple process `V`
and a continuous bilinear map `B` with values in a Hilbert space,
`E‖(V ●[B] M) t‖² ≤ ‖B‖² ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_eNorm_integral_sq_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (ht : MemLp (M t) 2 P) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using V.setLIntegral_eNorm_integral_sub_sq_le (B := B) hM hν bot_le ht .univ

/-- **The Itô isometry for simple processes.** Let `M` be a martingale with values in a Banach
space, square integrable at time `t`, and let `ν` be a measure on `ι × Ω` with
`ν ((u, v] × A) = E[1_A ‖M v - M u‖²]` for all `u ≤ v ≤ t` and `A ∈ 𝓕 u`. For a simple process `V`
and a continuous bilinear map `B` with values in a Hilbert space such that `‖B e x‖ = ‖e‖ ‖x‖`,
`E‖(V ●[B] M) t‖² = ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_eNorm_integral_sq_eq (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P) (ht : MemLp (M t) 2 P) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P = ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  simpa using V.setLIntegral_eNorm_integral_sub_sq_eq (B := B) hM hB hν bot_le ht .univ

/-- The elementary integral at time `t` is bounded from the `L²(ν)` seminorm to the `L²` seminorm,
with constant `‖B‖`, if `ν` dominates the masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles
`(u, v] × A` with `v ≤ t`. -/
theorem eLpNorm_integral_apply_le (V : SimpleProcess E 𝓕) (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (ht : MemLp (M t) 2 P) :
    eLpNorm ((V ●[B] M) t) 2 P ≤ ‖B‖ₑ * eLpNorm (uncurry ⇑V) 2 ν := by
  have hN : AEStronglyMeasurable ((V ●[B] M) t) P :=
    (V.integrable_integral_apply fun u _ ↦ hM.integrable u).aestronglyMeasurable
  have hV : AEStronglyMeasurable (uncurry ⇑V) ν :=
    (V.isStronglyPredictable.mono 𝓕.predictable_le_prod).aestronglyMeasurable
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq_eq_lintegral hN,
    eLpNorm_two_sq_eq_lintegral hV]
  exact (V.lintegral_eNorm_integral_sq_le hM hν ht).trans
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

/-- Two simple processes that are equal `ν`-almost everywhere have almost surely equal elementary
integrals at time `t`, if `ν` dominates the masses `E[1_A ‖M v - M u‖²]` on the predictable
rectangles `(u, v] × A` with `v ≤ t`. -/
theorem integral_apply_ae_eq_of_ae_eq {V W : SimpleProcess E 𝓕} (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → v ≤ t → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (ht : MemLp (M t) 2 P)
    (hVW : uncurry ⇑V =ᵐ[ν] uncurry ⇑W) : (V ●[B] M) t =ᵐ[P] (W ●[B] M) t := by
  have h0 : uncurry ⇑(V - W) =ᵐ[ν] 0 := by
    filter_upwards [hVW] with q hq
    simpa [uncurry, sub_eq_zero] using hq
  have h := (V - W).eLpNorm_integral_apply_le (B := B) hM hν ht
  rw [eLpNorm_congr_ae h0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff two_ne_zero, integral_sub_left] at h
  filter_upwards [h] with ω hω
  simpa [sub_eq_zero] using hω

end TauCeti.SimpleProcess
