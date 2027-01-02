/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Foelner.Expanding
public import TauCeti.MeasureTheory.Group.Doubling.Maximal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.Contracting
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Maximal inequalities for expanding windows

Let `B` be a compact set. Suppose a set `L` bounds the
inverse windows through index `j` in the coordinates of window `j`. The maximal
inequality holds with constant `m (L * B) / m B`. For nested windows, take `L = B⁻¹`.
Pointwise contraction of the inverses gives σ-compactness and right invariance of Haar measure.
Theorem `maximal_ineq_of_expanding` applies to almost everywhere measurable `ℝ≥0∞`-valued functions.
Theorem `maximal_ineq_integral_of_expanding` bounds the norm of each window integral
`‖∫ u in e j '' B, f (u • x) ∂m‖ₑ` for `f : X → E`. It requires only that the norm
of `f` is measurable almost everywhere. It does not require integrability.

## References

* E. Lindenstrauss, *Pointwise theorems for amenable groups*, §3.
* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7, pp. 370–372.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise symmDiff

variable {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H]
  [MeasurableSpace X] [SMul H X] [IsScalarTower H H X] [MeasurableSMul₂ H X]

namespace TauCeti.MeasureTheory

variable [LocallyCompactSpace H] {e : ℕ → H ≃ₜ* H} {B L : Set H}

omit [T2Space H] in
/-- A common bound on the earlier inverse windows and the current inverse
window gives a doubling family. For increasing images, one can use `L = B⁻¹`. -/
theorem isDoublingFamily_image (m : Measure H) [m.IsHaarMeasure]
    (hb : IsCompact B) (hp : 0 < m B)
    (hsub : ∀ k j, k ≤ j → (e k '' B)⁻¹ ⊆ e j '' L) :
    IsDoublingFamily m (fun n ↦ e n '' B) (m (L * B) / m B) := by
  have scale (n : ℕ) {S : Set H} (hs : IsCompact S) :
      m (e n '' S) = (Measure.haarScalarFactor (m.map (e n).symm) m : ℝ≥0∞) * m S := by
    have him : m (e n '' S) = m.map (e n).symm S :=
      (congrArg m ((e n).toHomeomorph.image_eq_preimage_symm S)).trans
        (MeasurableEquiv.map_apply (μ := m) (e n).symm.toMeasurableEquiv S).symm
    rw [him, Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure _ m hs.closure,
      ENNReal.smul_def, smul_eq_mul]
  have hpos (n : ℕ) : 0 < m (e n '' B) := by
    rw [scale n hb]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr
      (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne') hp.ne'
  refine ⟨fun n ↦ hb.image (e n).continuous, hpos, ?_⟩
  intro j
  let C := ⋃ k ≤ j, (e k '' B)⁻¹ * (e j '' B)
  have hc : IsCompact C := (finite_Iic j).isCompact_biUnion fun k _ ↦
    (hb.image (e k).continuous).inv.mul (hb.image (e j).continuous)
  have heq : e j '' ((e j).symm '' C) = C := (e j).toHomeomorph.toEquiv.image_symm_image C
  have hsmall : (e j).symm '' C ⊆ L * B := by
    rw [← image_subset_image_iff (e j).injective, heq, Set.image_mul]
    exact iUnion₂_subset fun k hk ↦ Set.mul_subset_mul (hsub k j hk) Subset.rfl
  rw [scale j hb, mul_left_comm, ENNReal.div_mul_cancel hp.ne' hb.measure_lt_top.ne]
  exact le_trans ((congrArg m heq.symm).trans (scale j (hc.image (e j).symm.continuous))).le
    (mul_le_mul_right (measure_mono hsmall) _)

/-- A maximal inequality for expanding windows with a common bound
on the inverse windows in the current coordinates. All indices enter the supremum. -/
theorem maximal_ineq_of_expanding (m : Measure H) [m.IsHaarMeasure]
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hb : IsCompact B)
    (hsub : ∀ k j, k ≤ j → (e k '' B)⁻¹ ⊆ e j '' L)
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (e j '' B) < ∫⁻ u in e j '' B, f (u • x) ∂m} ≤
      (m (L * B) / m B) * ∫⁻ x, f x ∂μ := by
  obtain ⟨_, hK, hU⟩ := exists_compact_mem_nhds (1 : H)
  have := hK.sigmaCompactSpace_of_tendsto_symm (e := fun n ↦ (e n).toHomeomorph) hU he
  have := m.isMulRightInvariant_of_tendsto_symm he
  rcases eq_zero_or_pos (m B) with hz | hp
  · have := m.regular_of_isMulLeftInvariant_of_sigmaCompactSpace
    have hnull (n) : m.restrict (e n '' B) = 0 := by
      rw [Measure.restrict_eq_zero, m.measure_image_eq_mulEquivHaarChar_mul, hz, mul_zero]
    simp [hnull]
  have hd := isDoublingFamily_image m hb hp hsub
  exact hd.maximal_ineq_of_tendsto_measure_mul_symmDiff
    (fun _ hk h ↦ tendsto_measure_mul_symmDiff_image m he hb hp hk h)
    μ hf r

/-- The weak maximal inequality for the norm of window averages has constant
`m (L * B) / m B` whenever the norm is measurable almost everywhere.
The inequality does not require integrability. -/
theorem maximal_ineq_integral_of_expanding (m : Measure H) [m.IsHaarMeasure]
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hb : IsCompact B)
    (hsub : ∀ k j, k ≤ j → (e k '' B)⁻¹ ⊆ e j '' L)
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (r : ℝ≥0∞) :
    r * μ {x | ∃ j, r * m (e j '' B) < ‖∫ u in e j '' B, f (u • x) ∂m‖ₑ} ≤
      (m (L * B) / m B) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine le_trans ?_ (maximal_ineq_of_expanding m he hb hsub μ hf r)
  gcongr r * ?_
  exact measure_mono (setOf_exists_lt_eNorm_integral_subset
    (fun j ↦ m.restrict (e j '' B)) (fun j ↦ r * m (e j '' B)) (fun _ x u ↦ f (u • x)))

end TauCeti.MeasureTheory
