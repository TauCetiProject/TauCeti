/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Foelner.Expanding
public import TauCeti.MeasureTheory.Group.Doubling.Maximal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.Action.Fiber

/-!
# Maximal inequalities for expanding windows

A compact symmetric identity neighborhood has a fixed doubling ratio under
automorphisms. If the windows increase and the inverse automorphisms contract,
the Følner condition bounds the cost of transference by two. The resulting
inequality applies to every nonnegative measurable function, including the
absolute value of an integrable observable.

## References

* E. Lindenstrauss, *Pointwise theorems for amenable groups*, §3.
* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7, pp. 370–372.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise symmDiff

variable {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [SigmaCompactSpace H]
  [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
  {m : Measure H} [m.IsMulRightInvariant]

namespace TauCeti.MeasureTheory.IsTemperedFoelner

variable {F : ℕ → Set H} {C : ℝ≥0∞}

omit [IsTopologicalGroup H] [BorelSpace H] [T2Space H] [SigmaCompactSpace H]
    [m.IsMulRightInvariant] in
private theorem exists_mul_le_two (h : IsTemperedFoelner m F C)
    {K : Set H} (hk : IsCompact K) (h1 : 1 ∈ K) :
    ∃ j, m (K * F j) ≤ 2 * m (F j) := by
  obtain ⟨j, hj⟩ := ((h.tendsto_measure_mul_symmDiff K hk h1).eventually_lt_const
    zero_lt_one).exists
  have hs : F j ⊆ K * F j := fun x hx ↦ ⟨1, h1, x, hx, one_mul x⟩
  rw [symmDiff_of_ge hs, ENNReal.div_lt_iff (Or.inl (h.measure_pos j).ne')
    (Or.inl (h.measure_lt_top j).ne), one_mul] at hj
  refine ⟨j, ?_⟩
  rw [two_mul, ← measure_inter_add_sdiff (K * F j) (h.measurableSet j),
    inter_eq_self_of_subset_right hs]
  exact add_le_add_right hj.le _

variable [IsFiniteMeasureOnCompacts m]

/-- For tempered Følner windows with doubling constant D, the maximal bound has
constant 2D. The positive index n in a doubling family corresponds to window n − 1. -/
theorem maximal_ineq_of_doubling (h : IsTemperedFoelner m F C) {D : ℝ≥0∞}
    (hd : DoublingFamily m (fun n ↦ F (n - 1)) D)
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (F j) < ∫⁻ u in F j, f (u • x) ∂m} ≤
      2 * D * ∫⁻ x, f x ∂μ := by
  have ht (N) (hn : 0 < N) :
      ∃ K : Set H, IsCompact K ∧ 0 < m K ∧ m (F (N - 1) * K) ≤ 2 * m K := by
    obtain ⟨j, hj⟩ := h.exists_mul_le_two (h.isCompact (N - 1)) (mem_of_mem_nhds (hd.nhds N hn))
    exact ⟨_, h.isCompact j, h.measure_pos j, hj⟩
  rw [mul_comm 2 D]
  refine le_trans (mul_le_mul_right (measure_mono ?_) r) (hd.maximal_ineq_lintegral μ hf r ht)
  rintro x ⟨j, hj⟩
  exact ⟨j + 1, Nat.succ_pos j, hj⟩

end TauCeti.MeasureTheory.IsTemperedFoelner

namespace ContinuousMulEquiv

variable [LocallyCompactSpace H]
  {e : ℕ → H ≃ₜ* H} {B : Set H}

omit [SigmaCompactSpace H] [T2Space H] in
/-- Increasing automorphic images of a compact symmetric identity neighborhood
form a doubling family with the doubling ratio of the original neighborhood. -/
theorem doublingFamily_image (m : Measure H) [m.IsHaarMeasure] [m.Regular]
    (hb : IsCompact B) (h1 : B ∈ 𝓝 1) (hs : ∀ b ∈ B, b⁻¹ ∈ B)
    (hmono : Monotone (fun n ↦ e n '' B)) :
    DoublingFamily m (fun n ↦ e n '' B) (m (B * B) / m B) := by
  have hnh (n) : e n '' B ∈ 𝓝 1 := by
    have ho : IsOpenMap (e n) := (e n).toHomeomorph.isOpenMap
    simpa only [map_one] using ho.image_mem_nhds h1
  refine ⟨hmono.monotoneOn _, fun n _ ↦ hb.image (e n).continuous, fun n _ ↦ hnh n, ?_, ?_,
    ENNReal.div_ne_top (hb.mul hb).measure_lt_top.ne (m.measure_pos_of_mem_nhds h1).ne'⟩
  · rintro n _ _ ⟨b, h, rfl⟩
    exact ⟨_, hs b h, map_inv _ _⟩
  intro n _
  rw [← measure_image_div_measure_image m (e n) (B * B) B,
    ENNReal.div_mul_cancel (m.measure_pos_of_mem_nhds (hnh n)).ne'
      (hb.image (e n).continuous).measure_lt_top.ne]
  apply measure_mono
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, h, rfl⟩, rfl⟩
  exact ⟨a * b, mul_mem_mul ha h, map_mul _ _ _⟩

/-- Maximal inequality for expanding windows, including conjugates by powers
of an expanding element. The constant is twice the tempering bound for these
nested symmetric windows. All indices, including zero, enter the supremum. -/
theorem maximal_ineq_of_expanding (m : Measure H) [m.IsHaarMeasure] [m.Regular]
    [m.IsMulRightInvariant] (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hb : IsCompact B) (h1 : B ∈ 𝓝 1) (hs : ∀ b ∈ B, b⁻¹ ∈ B)
    (hmono : Monotone (fun n ↦ e n '' B))
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (e j '' B) < ∫⁻ u in e j '' B, f (u • x) ∂m} ≤
      2 * (m (B * B) / m B) * ∫⁻ x, f x ∂μ := by
  have ht := isTemperedFoelner_image_of_subset m he hb (m.measure_pos_of_mem_nhds h1) hb
    (fun k j hkj ↦ by
      intro x hx
      obtain ⟨b, hy, heq⟩ := mem_inv.mp hx
      exact hmono hkj.le ⟨_, hs b hy, by rw [map_inv, heq, inv_inv]⟩)
  have hd := doublingFamily_image (e := fun n ↦ e (n - 1)) m hb h1 hs
    (hmono.comp (fun _ _ h ↦ Nat.sub_le_sub_right h 1))
  exact ht.maximal_ineq_of_doubling hd μ hf r

/-- The weak maximal inequality for the norm of window averages. For an L¹ observable
the constant is twice the doubling ratio. In general, only the norm must be
measurable almost everywhere. -/
theorem maximal_ineq_integral_of_expanding (m : Measure H) [m.IsHaarMeasure] [m.Regular]
    [m.IsMulRightInvariant] (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hb : IsCompact B) (h1 : B ∈ 𝓝 1) (hs : ∀ b ∈ B, b⁻¹ ∈ B)
    (hmono : Monotone (fun n ↦ e n '' B))
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (e j '' B) < ‖∫ u in e j '' B, f (u • x) ∂m‖ₑ} ≤
      2 * (m (B * B) / m B) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [lintegral_congr_ae hf.ae_eq_mk]
  refine le_trans (mul_le_mul_right (measure_mono_ae ?_) r)
    (maximal_ineq_of_expanding m he hb h1 hs hmono μ hf.measurable_mk r)
  filter_upwards [ae_ae_smul_of_ae m hf.ae_eq_mk] with x hx
  rintro ⟨j, hj⟩
  refine ⟨j, hj.trans_le ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_)⟩
  exact lintegral_congr_ae (ae_restrict_of_ae hx)

end ContinuousMulEquiv
