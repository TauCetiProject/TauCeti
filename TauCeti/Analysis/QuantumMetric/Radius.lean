/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Diam
public import TauCeti.Analysis.Normed.Order.ScalarQuotient
public import TauCeti.Analysis.QuantumMetric.Topology
import TauCeti.LinearAlgebra.Dual.Line

/-!
# The radius of the state space

Let `L` be an extended Lipschitz seminorm for the order unit `e` of an order-unit space `E`, and
let `q : E → E ⧸ ℝ ∙ e` be the quotient map. The diameter of the state space for the state
distance of `L` is twice the supremum of the quotient norms `‖q a‖` over the unit ball of `L`:
the radius of the state space, half its diameter, measures how far the unit ball of `L` reaches
in the quotient norm. Equivalently, for `r : ℝ≥0∞` the diameter is at most `2 * r` exactly when
`‖q a‖ ≤ r * L a` for every `a`. These estimates turn bounds on the state distance into norm
bounds on the quotient and back, and they are the first step towards Rieffel's criterion for
the state distance to metrize the weak-star topology.

The state distance is the explicit extended metric `ExtendedLipschitzSeminorm.stateEMetricSpace`
on `OrderUnit.stateSpace e`, which is not an instance; the diameter is Mathlib's `Metric.ediam`
of the whole state space for it.

## Main statements

* `ediam_eq_two_mul_iSup_enorm_quotient_mk`: the diameter of the state space is
  `2 * ⨆ (a) (_ : L a ≤ 1), ‖q a‖ₑ`; its upper bound `ediam_le_two_mul_iSup_enorm_quotient_mk`
  needs no compatibility of the order with addition.
* `ediam_le_two_mul_iff`: the diameter is at most `2 * r` exactly when `‖q a‖ₑ ≤ r * L a` for
  every `a`; `ediam_le_two_mul_coe_iff` is the finite form on the finite domain of `L`.
* `ediam_eq_zero_iff`: the diameter vanishes exactly when `E` is the line spanned by `e`.
* `image_mk_centeredUnitBall`: for a functional `φ` with `φ e = 1`, the centered unit ball at `φ`
  has the same image modulo the scalar line as the unit ball of `L`.
* `enorm_le_ediam_of_mem_centeredUnitBall`: elements of the unit ball of `L` on which a fixed
  state vanishes have norm at most the diameter.

## References

* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), 559–600, Proposition 2.2.
-/

public section

open Set Metric
open scoped ENNReal NNReal

namespace TauCeti.ExtendedLipschitzSeminorm

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {e : E}
  (L : ExtendedLipschitzSeminorm e)

/-- The **centered unit ball** of `L` at a functional `φ`: the elements `a` with `L a ≤ 1` and
`φ a = 0`. -/
def centeredUnitBall (φ : WeakDual ℝ E) : Set E :=
  {a | L a ≤ 1 ∧ φ a = 0}

@[simp]
theorem mem_centeredUnitBall {φ : WeakDual ℝ E} {a : E} :
    a ∈ L.centeredUnitBall φ ↔ L a ≤ 1 ∧ φ a = 0 :=
  .rfl

/-- For a functional `φ` with `φ e = 1`, the unit sublevel of `L` and its centered unit ball at
`φ` have the same image modulo the scalar line: `a` and `a - φ a • e` have the same class and the
same seminorm. -/
theorem image_mk_centeredUnitBall {φ : WeakDual ℝ E} (hφ : φ e = 1) :
    Submodule.Quotient.mk (p := ℝ ∙ e) '' L.centeredUnitBall φ =
      Submodule.Quotient.mk (p := ℝ ∙ e) '' {a | L a ≤ 1} := by
  refine (image_mono fun a ha => (L.mem_centeredUnitBall.1 ha).1).antisymm ?_
  rintro _ ⟨a, ha, rfl⟩
  let f : Module.Dual ℝ E := (WeakDual.toStrongDual φ).toLinearMap
  refine ⟨f.lineSection hφ (Submodule.Quotient.mk a),
    L.mem_centeredUnitBall.2 ⟨?_, f.apply_lineSection hφ _⟩, f.mk_lineSection hφ _⟩
  rw [f.lineSection_mk hφ]
  exact (L.map_sub_smul_self a (φ a)).trans_le ha

variable [Preorder E]

/-- The diameter of the state space for the state distance of `L`, as a supremum of state
distances. -/
theorem ediam_eq_iSup_stateEDist :
    letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) =
      ⨆ (φ : OrderUnit.stateSpace e) (ψ : OrderUnit.stateSpace e), L.stateEDist φ ψ := by
  simp [ediam]

/-- The state distance of two states is at most the diameter of the state space. -/
theorem stateEDist_le_ediam (φ ψ : OrderUnit.stateSpace e) :
    letI := L.stateEMetricSpace
    L.stateEDist φ ψ ≤ ediam (univ : Set (OrderUnit.stateSpace e)) := by
  rw [ediam_eq_iSup_stateEDist]
  exact le_iSup₂ (f := fun φ ψ : OrderUnit.stateSpace e => L.stateEDist φ ψ) φ ψ

end Topological

section Normed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E] {e : E} (L : ExtendedLipschitzSeminorm e)

omit [PartialOrder E] [IsOrderedAddMonoid E] in
private theorem two_mul_enorm_quotient_mk_eq_ofReal (a : E) :
    2 * ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ =
      ENNReal.ofReal (2 * ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖) := by
  rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm, ENNReal.ofReal_ofNat]

private theorem exists_edist_eq_two_mul_enorm_quotient_mk (he : IsOrderUnitNorm e) (a : E) :
    ∃ φ ∈ OrderUnit.stateSpace e, ∃ ψ ∈ OrderUnit.stateSpace e,
      edist (φ a) (ψ a) = 2 * ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ := by
  obtain ⟨φ, hφ, ψ, hψ, hφψ⟩ := he.exists_apply_sub_apply_eq_two_mul_norm_quotient_mk a
  refine ⟨φ, hφ, ψ, hψ, ?_⟩
  rw [edist_dist, Real.dist_eq, hφψ, two_mul_enorm_quotient_mk_eq_ofReal,
    abs_of_nonneg (by positivity)]

omit [IsOrderedAddMonoid E] in
/-- **The radius bound from above.** The diameter of the state space for the state distance of `L`
is at most twice the supremum of the quotient norms modulo the order unit over the unit ball of
`L`. -/
theorem ediam_le_two_mul_iSup_enorm_quotient_mk (he : IsOrderUnitNorm e) :
    letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) ≤
      2 * ⨆ (a : E) (_ : L a ≤ 1), ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ := by
  rw [ediam_eq_iSup_stateEDist]
  refine iSup₂_le fun φ ψ => stateEDist_le_iff.2 fun a ha => ?_
  calc edist (φ.val a) (ψ.val a)
      ≤ 2 * ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ := by
        rw [edist_dist, Real.dist_eq, two_mul_enorm_quotient_mk_eq_ofReal]
        exact ENNReal.ofReal_le_ofReal
          (he.abs_apply_sub_apply_le_two_mul_norm_quotient_mk φ.property ψ.property a)
    _ ≤ 2 * ⨆ (a : E) (_ : L a ≤ 1), ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ := by
        gcongr
        exact le_iSup₂ (f := fun a (_ : L a ≤ 1) => ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ)
          a ha

/-- **The radius identity.** The diameter of the state space for the state distance of `L` is
twice the supremum of the quotient norms modulo the order unit over the unit ball of `L`. -/
theorem ediam_eq_two_mul_iSup_enorm_quotient_mk (he : IsOrderUnitNorm e) :
    letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) =
      2 * ⨆ (a : E) (_ : L a ≤ 1), ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ := by
  refine le_antisymm (L.ediam_le_two_mul_iSup_enorm_quotient_mk he) ?_
  rw [ediam_eq_iSup_stateEDist]
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun a ha => ?_
  obtain ⟨φ, hφ, ψ, hψ, hφψ⟩ := exists_edist_eq_two_mul_enorm_quotient_mk he a
  calc 2 * ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ = edist (φ a) (ψ a) := hφψ.symm
    _ ≤ L.stateEDist φ ψ := edist_apply_le_stateEDist ha
    _ ≤ ⨆ (φ : OrderUnit.stateSpace e) (ψ : OrderUnit.stateSpace e), L.stateEDist φ ψ :=
        le_iSup₂ (f := fun φ ψ : OrderUnit.stateSpace e => L.stateEDist φ ψ)
          ⟨φ, hφ⟩ ⟨ψ, hψ⟩

/-- **The radius bound.** The diameter of the state space for the state distance of `L` is at
most `2 * r` exactly when `‖q a‖ ≤ r * L a` for every `a`, where `q` is the quotient map modulo
the order unit, with the convention `0 * ∞ = 0`. -/
theorem ediam_le_two_mul_iff (he : IsOrderUnitNorm e) (r : ℝ≥0∞) :
    (letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) ≤ 2 * r) ↔
      ∀ a : E, ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ ≤ r * L a := by
  refine ⟨fun hd a => ?_, fun h => ?_⟩
  · obtain ⟨φ, hφ, ψ, hψ, hφψ⟩ := exists_edist_eq_two_mul_enorm_quotient_mk he a
    have h1 : φ e = ψ e := by
      rw [OrderUnit.apply_eq_one_of_mem_stateSpace hφ, OrderUnit.apply_eq_one_of_mem_stateSpace hψ]
    refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
    calc 2 * ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ = edist (φ a) (ψ a) := hφψ.symm
      _ ≤ L a * L.stateEDist φ ψ := L.edist_apply_le_mul_stateEDist h1 a
      _ ≤ L a * (2 * r) := by gcongr; exact (L.stateEDist_le_ediam ⟨φ, hφ⟩ ⟨ψ, hψ⟩).trans hd
      _ = 2 * (r * L a) := by ring
  · rw [L.ediam_eq_two_mul_iSup_enorm_quotient_mk he]
    gcongr
    exact iSup₂_le fun a ha => (h a).trans (mul_le_of_le_one_right' ha)

/-- **The radius bound on the finite domain.** For finite `r`, the diameter of the state space for
the state distance of `L` is at most `2 * r` exactly when `‖q a‖ ≤ r * L a` for every `a` of
finite seminorm, where `q` is the quotient map modulo the order unit. -/
theorem ediam_le_two_mul_coe_iff (he : IsOrderUnitNorm e) (r : ℝ≥0) :
    (letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) ≤ 2 * r) ↔
      ∀ a : L.domain, ‖(Submodule.Quotient.mk (a : E) : E ⧸ (ℝ ∙ e))‖ ≤ r * L.toSeminorm a := by
  have hofReal (a : L.domain) : (r : ℝ≥0∞) * L a = ENNReal.ofReal (r * L.toSeminorm a) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal, L.ofReal_toSeminorm]
  refine ⟨fun hd a => ?_, fun h => ?_⟩
  · have ha := (L.ediam_le_two_mul_iff he r).1 hd a
    rwa [hofReal, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at ha
  · rw [L.ediam_eq_two_mul_iSup_enorm_quotient_mk he]
    gcongr
    refine iSup₂_le fun a ha => ?_
    have hmem : a ∈ L.domain := L.mem_domain.2 (ha.trans_lt ENNReal.one_lt_top).ne
    calc ‖(Submodule.Quotient.mk a : E ⧸ (ℝ ∙ e))‖ₑ ≤ r * L a := by
          rw [hofReal ⟨a, hmem⟩, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (h ⟨a, hmem⟩)
      _ ≤ r := mul_le_of_le_one_right' ha

/-- **Radius zero.** The diameter of the state space for the state distance of `L` vanishes
exactly when the order unit spans the whole space. -/
theorem ediam_eq_zero_iff (he : IsOrderUnitNorm e) :
    (letI := L.stateEMetricSpace
    ediam (univ : Set (OrderUnit.stateSpace e)) = 0) ↔ (ℝ ∙ e) = ⊤ := by
  rw [← he.stateSpace_subsingleton_iff]
  refine ⟨fun h φ hφ ψ hψ => ?_, fun hs => ?_⟩
  · have hle := L.stateEDist_le_ediam ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    rw [h, nonpos_iff_eq_zero] at hle
    exact L.stateEDist_eq_zero_iff.1 hle
  · rw [ediam_eq_iSup_stateEDist, ← nonpos_iff_eq_zero]
    exact iSup₂_le fun φ ψ => by rw [hs φ.property ψ.property, stateEDist_self]

/-- The centered unit ball of `L` at a state lies in the closed ball of radius the diameter of the
state space for the state distance of `L`. -/
theorem enorm_le_ediam_of_mem_centeredUnitBall (he : IsOrderUnitNorm e) {φ : WeakDual ℝ E}
    (hφ : φ ∈ OrderUnit.stateSpace e) {a : E} (ha : a ∈ L.centeredUnitBall φ) :
    letI := L.stateEMetricSpace
    ‖a‖ₑ ≤ ediam (univ : Set (OrderUnit.stateSpace e)) := by
  set D := (letI := L.stateEMetricSpace; ediam (univ : Set (OrderUnit.stateSpace e)))
  rcases eq_or_ne D ∞ with hD | hD
  · exact hD ▸ le_top
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hD]
  refine ENNReal.ofReal_le_ofReal <| (he.norm_le_iff_forall_mem_stateSpace ENNReal.toReal_nonneg).2
    fun ψ hψ => ?_
  have hdist : edist (ψ a) (φ a) ≤ D :=
    (edist_apply_le_stateEDist ha.1).trans (L.stateEDist_le_ediam ⟨ψ, hψ⟩ ⟨φ, hφ⟩)
  calc |ψ a| = dist (ψ a) (φ a) := by rw [Real.dist_eq, ha.2, sub_zero]
    _ ≤ D.toReal := by rw [dist_edist]; exact ENNReal.toReal_mono hD hdist

end Normed

end TauCeti.ExtendedLipschitzSeminorm
