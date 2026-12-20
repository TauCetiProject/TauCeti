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
  refine ⟨hmono, fun n ↦ hb.image (e n).continuous, hnh, ?_, ?_⟩
  · rintro n _ ⟨b, h, rfl⟩
    exact ⟨_, hs b h, map_inv _ _⟩
  intro n
  rw [div_mul_measure_image m (e n) (B * B) B (m.measure_pos_of_mem_nhds (hnh n)).ne'
    (hb.image (e n).continuous).measure_lt_top.ne, Set.image_mul]

/-- Maximal inequality for expanding windows, including conjugates by powers
of an expanding element. The constant is twice the doubling ratio for these
nested symmetric windows. All indices, including zero, enter the supremum. -/
theorem maximal_ineq_of_expanding (m : Measure H) [m.IsHaarMeasure] [m.Regular]
    [m.IsMulRightInvariant] (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hb : IsCompact B) (h1 : B ∈ 𝓝 1) (hs : ∀ b ∈ B, b⁻¹ ∈ B)
    (hmono : Monotone (fun n ↦ e n '' B))
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (e j '' B) < ∫⁻ u in e j '' B, f (u • x) ∂m} ≤
      2 * (m (B * B) / m B) * ∫⁻ x, f x ∂μ := by
  have hd := doublingFamily_image m hb h1 hs hmono
  refine hd.maximal_ineq_of_foelner ?_ μ hf r
  intro K hk hk1
  have hp (n : ℕ) : 0 < m (e n '' B) := m.measure_pos_of_mem_nhds (hd.nhds n)
  obtain ⟨j, hj⟩ := TauCeti.MeasureTheory.exists_measure_mul_le_two_of_tendsto
    (F := fun n ↦ e n '' B) hk1 (fun n ↦ (hd.compact n).measurableSet) hp
    (fun n ↦ (hd.compact n).measure_lt_top)
    (tendsto_measure_mul_symmDiff_image m he hb (m.measure_pos_of_mem_nhds h1) hk hk1)
  exact ⟨_, hd.compact j, hp j, hj⟩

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
  refine le_trans ?_ (maximal_ineq_of_expanding m he hb h1 hs hmono μ hf.measurable_mk r)
  gcongr r * ?_
  apply measure_mono_ae
  filter_upwards [ae_ae_smul_of_ae m hf.ae_eq_mk] with x hx
  rintro ⟨j, hj⟩
  refine ⟨j, hj.trans_le ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_)⟩
  exact lintegral_congr_ae (ae_restrict_of_ae hx)

end ContinuousMulEquiv
