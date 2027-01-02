/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Convex.Gauge.Extended
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Variation measured in a gauge

For a set `D` in a vector space over `𝕜` and a function `f` on a preorder, the increments of `f` can
be measured by the extended gauge `egauge 𝕜 D` instead of a norm. This file defines

* `TauCeti.gaugeVariationOn 𝕜 D f s`: the supremum of the sums
  `∑ i < n, egauge 𝕜 D (f (u (i + 1)) - f (u i))` over monotone sequences `u` in `s`;
* `TauCeti.gaugeVariationNorm 𝕜 D f s`: the supremum of `egauge 𝕜 D (f t)` over `t ∈ s`, plus
  `gaugeVariationOn 𝕜 D f s`.

For operator-valued functions one takes for `D` an `R`-bounded family of operators. A bound in this
gauge is then stronger than bounded variation in the operator norm.

## Main results

* `Set.Nonempty.gaugeVariationOn_eq_zero_of_subsingleton_image`: for nonempty `D`, a function that
  is constant on `s` has zero variation on `s`.
* `TauCeti.gaugeVariationOn_unitClosedBall`: over a densely normed field, such as `ℚ`, `ℝ` or `ℂ`,
  and for the closed unit ball of a seminormed space, `gaugeVariationOn` is Mathlib's
  `eVariationOn` on every linear order.
* `TauCeti.iSup_eNorm_add_eVariationOn_le_mul_gaugeVariationNorm`: if `D` lies in the closed ball of
  radius `r ≠ 0`, then the supremum of the norm plus the variation in norm is at most `r` times the
  variation norm in the gauge of `D`.
* `Bornology.IsBounded.boundedVariationOn_of_gaugeVariationOn_ne_top`: if `D` is bounded, then
  finite gauge variation implies bounded variation in norm. In particular
  (`Bornology.IsBounded.countable_not_continuousWithinAt_of_gaugeVariationOn_ne_top`), for the order
  topology, such a function on a set `s` is continuous within `s` at all but countably many points
  of `s`.
* `AbsConvex.gaugeVariationNorm_smul_le`: over `ℝ` or `ℂ`, for a nonempty absolutely convex `D`,
  multiplying by a scalar function multiplies the variation norm by at most the variation norm of
  the scalar function for the closed unit ball.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, 8.3.2–8.3.3 and 8.3.7–8.3.8, pp. 193–196.
-/

public noncomputable section

open Metric Set
open scoped ENNReal NNReal ComplexOrder Pointwise

namespace TauCeti

section Definition

variable {α : Type*} [Preorder α] {𝕜 E : Type*} [ENorm 𝕜] [Sub E] [SMul 𝕜 E]
  {D D' : Set E} {f g : α → E} {s t : Set α}

variable (𝕜) in
/-- The variation of `f` on `s` with increments measured by the extended gauge of `D`: the
supremum of the sums of `egauge 𝕜 D (f (u (i + 1)) - f (u i))` over all finite monotone sequences
`u` in `s`. -/
def gaugeVariationOn (D : Set E) (f : α → E) (s : Set α) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : ℕ → α) (_ : Monotone u) (_ : ∀ i, u i ∈ s),
    ∑ i ∈ Finset.range n, egauge 𝕜 D (f (u (i + 1)) - f (u i))

/-- The supremum formula for `gaugeVariationOn`. -/
theorem gaugeVariationOn_def : gaugeVariationOn 𝕜 D f s =
    ⨆ (n : ℕ) (u : ℕ → α) (_ : Monotone u) (_ : ∀ i, u i ∈ s),
      ∑ i ∈ Finset.range n, egauge 𝕜 D (f (u (i + 1)) - f (u i)) := (rfl)

/-- A constant bounds `gaugeVariationOn` exactly when it bounds the sum of the gauges of the
increments along every finite monotone sequence. -/
theorem gaugeVariationOn_le_iff {C : ℝ≥0∞} : gaugeVariationOn 𝕜 D f s ≤ C ↔
    ∀ (n : ℕ) (u : ℕ → α), Monotone u → (∀ i, u i ∈ s) →
      ∑ i ∈ Finset.range n, egauge 𝕜 D (f (u (i + 1)) - f (u i)) ≤ C := by
  simp only [gaugeVariationOn_def, iSup_le_iff]

/-- The sum of the gauges of the increments along a monotone sequence is at most the variation. -/
theorem _root_.Monotone.sum_le_gaugeVariationOn {u : ℕ → α} (hu : Monotone u)
    (hus : ∀ i, u i ∈ s) (n : ℕ) :
    ∑ i ∈ Finset.range n, egauge 𝕜 D (f (u (i + 1)) - f (u i)) ≤ gaugeVariationOn 𝕜 D f s :=
  gaugeVariationOn_le_iff.1 le_rfl n u hu hus

/-- The gauge variation increases with the set of parameters. -/
theorem gaugeVariationOn_mono (h : s ⊆ t) :
    gaugeVariationOn 𝕜 D f s ≤ gaugeVariationOn 𝕜 D f t :=
  gaugeVariationOn_le_iff.2 fun n _ hu hus ↦ hu.sum_le_gaugeVariationOn (fun i ↦ h (hus i)) n

/-- The gauge variation on `s` only depends on the values of the function on `s`. -/
theorem _root_.Set.EqOn.gaugeVariationOn_eq (h : EqOn f g s) :
    gaugeVariationOn 𝕜 D f s = gaugeVariationOn 𝕜 D g s := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  simp only [gaugeVariationOn_le_iff]
  refine forall₄_congr fun n u _ hus ↦ ?_
  simp only [h (hus _)]

/-- The gauge variation on the empty set is zero. -/
@[simp]
theorem gaugeVariationOn_empty (f : α → E) : gaugeVariationOn 𝕜 D f ∅ = 0 := by
  simp [gaugeVariationOn_def]

variable (𝕜) in
/-- The variation norm of `f` on `s` in the extended gauge of `D`: the supremum of the gauges of
the values plus the variation `gaugeVariationOn 𝕜 D f s`. -/
def gaugeVariationNorm (D : Set E) (f : α → E) (s : Set α) : ℝ≥0∞ :=
  (⨆ t ∈ s, egauge 𝕜 D (f t)) + gaugeVariationOn 𝕜 D f s

/-- The defining formula for `gaugeVariationNorm`. -/
theorem gaugeVariationNorm_def : gaugeVariationNorm 𝕜 D f s =
    (⨆ t ∈ s, egauge 𝕜 D (f t)) + gaugeVariationOn 𝕜 D f s := (rfl)

/-- The gauge of a value is at most the variation norm. -/
theorem egauge_le_gaugeVariationNorm {x : α} (hx : x ∈ s) :
    egauge 𝕜 D (f x) ≤ gaugeVariationNorm 𝕜 D f s :=
  (le_biSup (fun t ↦ egauge 𝕜 D (f t)) hx).trans le_self_add

/-- The gauge variation is at most the variation norm. -/
theorem gaugeVariationOn_le_gaugeVariationNorm :
    gaugeVariationOn 𝕜 D f s ≤ gaugeVariationNorm 𝕜 D f s := le_add_self

/-- Along a monotone sequence, the gauge of the initial value plus the sum of the gauges of the
increments is at most the variation norm. -/
theorem _root_.Monotone.egauge_add_sum_le_gaugeVariationNorm {u : ℕ → α} (hu : Monotone u)
    (hus : ∀ i, u i ∈ s) (n : ℕ) :
    egauge 𝕜 D (f (u 0)) + ∑ i ∈ Finset.range n, egauge 𝕜 D (f (u (i + 1)) - f (u i)) ≤
      gaugeVariationNorm 𝕜 D f s :=
  add_le_add (le_biSup (fun t ↦ egauge 𝕜 D (f t)) (hus 0)) (hu.sum_le_gaugeVariationOn hus n)

/-- The variation norm increases with the set of parameters. -/
theorem gaugeVariationNorm_mono (h : s ⊆ t) :
    gaugeVariationNorm 𝕜 D f s ≤ gaugeVariationNorm 𝕜 D f t :=
  add_le_add (biSup_mono h) (gaugeVariationOn_mono h)

/-- The variation norm on `s` only depends on the values of the function on `s`. -/
theorem _root_.Set.EqOn.gaugeVariationNorm_eq (h : EqOn f g s) :
    gaugeVariationNorm 𝕜 D f s = gaugeVariationNorm 𝕜 D g s := by
  rw [gaugeVariationNorm_def, gaugeVariationNorm_def, h.gaugeVariationOn_eq]
  congr 1
  exact biSup_congr fun t ht ↦ by rw [h ht]

/-- The variation norm on the empty set is zero. -/
@[simp]
theorem gaugeVariationNorm_empty (f : α → E) : gaugeVariationNorm 𝕜 D f ∅ = 0 := by
  simp [gaugeVariationNorm_def]

/-- The gauge variation decreases when the set defining the gauge grows. -/
theorem gaugeVariationOn_anti (h : D ⊆ D') :
    gaugeVariationOn 𝕜 D' f s ≤ gaugeVariationOn 𝕜 D f s := by
  -- Mathlib's `egauge_anti` assumes `NNNorm 𝕜`, so compare the infima over dilates directly.
  have hle (x : E) : egauge 𝕜 D' x ≤ egauge 𝕜 D x := by
    unfold egauge
    exact biInf_mono fun _ hc ↦ smul_set_mono h hc
  exact gaugeVariationOn_le_iff.2 fun n _ hu hus ↦
    (Finset.sum_le_sum fun _ _ ↦ hle _).trans (hu.sum_le_gaugeVariationOn hus n)

/-- The variation norm decreases when the set defining the gauge grows. -/
theorem gaugeVariationNorm_anti (h : D ⊆ D') :
    gaugeVariationNorm 𝕜 D' f s ≤ gaugeVariationNorm 𝕜 D f s := by
  refine add_le_add (iSup₂_mono fun _ _ ↦ ?_) (gaugeVariationOn_anti h)
  unfold egauge
  exact biInf_mono fun _ hc ↦ smul_set_mono h hc

end Definition

section Constant

variable {α : Type*} [Preorder α] {𝕜 E : Type*} [TopologicalSpace 𝕜] [ESeminormedAddMonoid 𝕜]
  [AddGroup E] [SMulWithZero 𝕜 E] {D : Set E} {f : α → E} {s : Set α}

/-- A function that is constant on `s` has zero variation on `s` in the gauge of a nonempty set. -/
theorem _root_.Set.Nonempty.gaugeVariationOn_eq_zero_of_subsingleton_image (hD : D.Nonempty)
    (hf : (f '' s).Subsingleton) : gaugeVariationOn 𝕜 D f s = 0 := by
  have h0 : egauge 𝕜 D 0 = 0 := by
    have h : (0 : E) ∈ (0 : 𝕜) • D := by rw [zero_smul_set hD, mem_zero]
    unfold egauge
    exact nonpos_iff_eq_zero.1 (le_of_le_of_eq (iInf₂_le (0 : 𝕜) h) eNorm_zero)
  refine nonpos_iff_eq_zero.1 (gaugeVariationOn_le_iff.2 fun n u _ hus ↦ ?_)
  refine (Finset.sum_eq_zero fun i _ ↦ ?_).le
  rw [hf (mem_image_of_mem f (hus (i + 1))) (mem_image_of_mem f (hus i)), sub_self, h0]

/-- A constant function has zero variation in the gauge of a nonempty set. -/
@[simp]
theorem _root_.Set.Nonempty.gaugeVariationOn_const (hD : D.Nonempty) (c : E) (s : Set α) :
    gaugeVariationOn 𝕜 D (fun _ ↦ c) s = 0 :=
  hD.gaugeVariationOn_eq_zero_of_subsingleton_image <|
    subsingleton_singleton.anti (image_subset_iff.2 fun _ _ ↦ mem_singleton c)

/-- On a nonempty set, the variation norm of a constant function in the gauge of a nonempty set `D`
is the gauge of its value. -/
@[simp]
theorem _root_.Set.Nonempty.gaugeVariationNorm_const (hD : D.Nonempty) (c : E) (hs : s.Nonempty) :
    gaugeVariationNorm 𝕜 D (fun _ ↦ c) s = egauge 𝕜 D c := by
  rw [gaugeVariationNorm_def, hD.gaugeVariationOn_const, add_zero, biSup_const hs]

/-- Every function has zero variation on a singleton in the gauge of a nonempty set. -/
@[simp]
theorem _root_.Set.Nonempty.gaugeVariationOn_singleton (hD : D.Nonempty) (f : α → E) (x : α) :
    gaugeVariationOn 𝕜 D f {x} = 0 :=
  hD.gaugeVariationOn_eq_zero_of_subsingleton_image (subsingleton_singleton.image f)

/-- On a singleton, the variation norm in the gauge of a nonempty set `D` is the gauge of the value
of the function. -/
@[simp]
theorem _root_.Set.Nonempty.gaugeVariationNorm_singleton (hD : D.Nonempty) (f : α → E) (x : α) :
    gaugeVariationNorm 𝕜 D f {x} = egauge 𝕜 D (f x) := by
  rw [gaugeVariationNorm_def, hD.gaugeVariationOn_singleton, add_zero, iSup_singleton]

end Constant

section Seminormed

variable {α : Type*} [LinearOrder α] {𝕜 E : Type*} [SeminormedAddGroup 𝕜]
  [SeminormedAddCommGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {D : Set E} {f : α → E}
  {s : Set α}

/-- If `D` lies in the closed ball of radius `r ≠ 0`, then the norm variation is at most `r` times
the variation in the gauge of `D`. -/
theorem eVariationOn_le_mul_gaugeVariationOn {r : ℝ≥0} (hr : r ≠ 0) (hD : D ⊆ closedBall 0 r) :
    eVariationOn f s ≤ r * gaugeVariationOn 𝕜 D f s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, r * egauge 𝕜 D (f (u (i + 1)) - f (u i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [eDist_eq_eNorm_sub]
        exact eNorm_le_mul_egauge hr hD _
    _ = r * ∑ i ∈ Finset.range n, egauge 𝕜 D (f (u (i + 1)) - f (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ r * gaugeVariationOn 𝕜 D f s := by gcongr; exact hu.sum_le_gaugeVariationOn hus n

/-- If `D` lies in the closed ball of radius `r ≠ 0`, then the supremum of the norm plus the
variation in norm is at most `r` times the variation norm in the gauge of `D`. -/
theorem iSup_eNorm_add_eVariationOn_le_mul_gaugeVariationNorm {r : ℝ≥0} (hr : r ≠ 0)
    (hD : D ⊆ closedBall 0 r) :
    (⨆ t ∈ s, ‖f t‖ₑ) + eVariationOn f s ≤ r * gaugeVariationNorm 𝕜 D f s := by
  rw [gaugeVariationNorm_def, mul_add]
  refine add_le_add (iSup₂_le fun t ht ↦ (eNorm_le_mul_egauge (𝕜 := 𝕜) hr hD _).trans ?_)
    (eVariationOn_le_mul_gaugeVariationOn hr hD)
  gcongr
  exact le_biSup (fun t ↦ egauge 𝕜 D (f t)) ht

/-- If `D` is bounded, a function of finite variation in the gauge of `D` has bounded variation
in norm. -/
theorem _root_.Bornology.IsBounded.boundedVariationOn_of_gaugeVariationOn_ne_top
    (hD : Bornology.IsBounded D) (h : gaugeVariationOn 𝕜 D f s ≠ ∞) : BoundedVariationOn f s := by
  obtain ⟨r, hr, hDr⟩ := hD.subset_closedBall_lt 0 0
  lift r to ℝ≥0 using hr.le
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
    (eVariationOn_le_mul_gaugeVariationOn (by exact_mod_cast hr.ne') hDr)

/-- If `D` is bounded, a function of finite variation on `s` in the gauge of `D` is continuous
within `s` at all but countably many points of `s`. -/
theorem _root_.Bornology.IsBounded.countable_not_continuousWithinAt_of_gaugeVariationOn_ne_top
    [TopologicalSpace α] [OrderTopology α] (hD : Bornology.IsBounded D)
    (h : gaugeVariationOn 𝕜 D f s ≠ ∞) : {x ∈ s | ¬ContinuousWithinAt f s x}.Countable :=
  (hD.boundedVariationOn_of_gaugeVariationOn_ne_top h).locallyBoundedVariationOn
    |>.countable_not_continuousWithinAt

end Seminormed

section DenselyNormedField

variable {α : Type*} [LinearOrder α] {𝕜 E : Type*} [DenselyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For the closed unit ball of a seminormed space over a densely normed field, the gauge variation
is the usual variation `eVariationOn`. -/
@[simp]
theorem gaugeVariationOn_unitClosedBall (f : α → E) (s : Set α) :
    gaugeVariationOn 𝕜 (closedBall 0 1) f s = eVariationOn f s := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  simp only [gaugeVariationOn_le_iff, egauge_unitClosedBall, ← eDist_eq_eNorm_sub, eVariationOn,
    iSup_le_iff, Prod.forall, Subtype.forall, and_imp]

/-- For the closed unit ball of a seminormed space over a densely normed field, the variation norm
on a linear order is the supremum norm plus the variation. -/
theorem gaugeVariationNorm_unitClosedBall (f : α → E) (s : Set α) :
    gaugeVariationNorm 𝕜 (closedBall 0 1) f s = (⨆ t ∈ s, ‖f t‖ₑ) + eVariationOn f s := by
  simp only [gaugeVariationNorm_def, egauge_unitClosedBall, gaugeVariationOn_unitClosedBall]

end DenselyNormedField

section RCLike

variable {α : Type*} [Preorder α] {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {D : Set E}
  {s : Set α}

/-- **Product rule.** Over `ℝ` or `ℂ`, let `D` be nonempty and absolutely convex. Multiplying `f` by
a scalar function `φ` multiplies its variation norm in the gauge of `D` by at most the variation
norm of `φ` in the gauge of the closed unit ball. On a linear order the latter is the supremum of
`‖φ‖` plus the variation of `φ`. -/
theorem _root_.AbsConvex.gaugeVariationNorm_smul_le (hD : AbsConvex 𝕜 D) (hne : D.Nonempty)
    (φ : α → 𝕜) (f : α → E) :
    gaugeVariationNorm 𝕜 D (fun t ↦ φ t • f t) s ≤
      gaugeVariationNorm 𝕜 (closedBall 0 1) φ s * gaugeVariationNorm 𝕜 D f s := by
  have hsmul (c : 𝕜) (x : E) : egauge 𝕜 D (c • x) = ‖c‖ₑ * egauge 𝕜 D x :=
    egauge_smul_right (fun _ ↦ hne) x
  simp only [gaugeVariationNorm_def, egauge_unitClosedBall]
  set A := ⨆ t ∈ s, ‖φ t‖ₑ
  set B := ⨆ t ∈ s, egauge 𝕜 D (f t)
  set V := gaugeVariationOn 𝕜 (closedBall 0 1) φ s
  set W := gaugeVariationOn 𝕜 D f s
  have hA {t : α} (ht : t ∈ s) : ‖φ t‖ₑ ≤ A := le_biSup (fun t ↦ ‖φ t‖ₑ) ht
  have hB {t : α} (ht : t ∈ s) : egauge 𝕜 D (f t) ≤ B := le_biSup (fun t ↦ egauge 𝕜 D (f t)) ht
  have hsup : ⨆ t ∈ s, egauge 𝕜 D (φ t • f t) ≤ A * B := iSup₂_le fun t ht ↦ by
    rw [hsmul]
    exact mul_le_mul' (hA ht) (hB ht)
  have hvar : gaugeVariationOn 𝕜 D (fun t ↦ φ t • f t) s ≤ A * W + V * B := by
    refine gaugeVariationOn_le_iff.2 fun n u hu hus ↦ ?_
    -- Split each increment into an increment of `f` and an increment of `φ`.
    have hstep (i : ℕ) : egauge 𝕜 D (φ (u (i + 1)) • f (u (i + 1)) - φ (u i) • f (u i)) ≤
        A * egauge 𝕜 D (f (u (i + 1)) - f (u i)) +
          egauge 𝕜 (closedBall 0 1) (φ (u (i + 1)) - φ (u i)) * B := by
      have h : φ (u (i + 1)) • f (u (i + 1)) - φ (u i) • f (u i) =
          φ (u (i + 1)) • (f (u (i + 1)) - f (u i)) + (φ (u (i + 1)) - φ (u i)) • f (u i) := by
        rw [smul_sub, sub_smul, sub_add_sub_cancel]
      rw [h, egauge_unitClosedBall]
      refine (hD.egauge_add_le _ _).trans ?_
      rw [hsmul, hsmul]
      exact add_le_add (mul_le_mul_left (hA (hus _)) _) (mul_le_mul_right (hB (hus _)) _)
    refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    gcongr
    · exact hu.sum_le_gaugeVariationOn hus n
    · exact hu.sum_le_gaugeVariationOn hus n
  calc _ ≤ A * B + (A * W + V * B) := add_le_add hsup hvar
    _ ≤ A * B + (A * W + V * B) + V * W := le_self_add
    _ = _ := by ring

end RCLike

end TauCeti
