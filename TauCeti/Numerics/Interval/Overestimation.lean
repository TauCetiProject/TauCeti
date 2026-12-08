/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Numerics.Interval.Expression
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Topology

/-!
# Linear overestimation of the natural interval extension

For finitely indexed boxes, suppose the natural interval extension of an expression is
admissible on a reference box and every unary function is Lipschitz on its argument enclosure.
On every sub-box, the width of the extension is at most a constant times the sup norm of the
coordinate widths. This norm is zero when the index type is empty. Every value of the extension
is within the same bound of every value attained by the expression on the sub-box.

The constant is uniform over all sub-boxes of the reference box. Thus refining the box so that
the sup norm of its coordinate widths tends to zero also makes the enclosure width and its
distance from any attained value tend to zero.

## Main definitions

* `TauCeti.IntervalExpr.LipschitzOnEnclosures`: each unary function is Lipschitz on its argument
  enclosure over a box.

## Main results

* `TauCeti.IntervalExpr.exists_enclosure_width_le`: any two values of the extension over a
  sub-box `Y ≤ X` differ by at most `L ‖w(Y)‖_∞`.
* `TauCeti.IntervalExpr.exists_diam_enclosure_le`: the diameter of the extension over a
  sub-box `Y ≤ X` is at most `L ‖w(Y)‖_∞`.
* `TauCeti.IntervalExpr.exists_abs_sub_eval_le`: every value of the extension over a sub-box
  is within `L ‖w(Y)‖_∞` of every value attained by the expression on that sub-box.

The linear order of overestimation for small radii is illustrated by the bounded ratios of
widths in S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
Acta Numerica 19 (2010), Tables 11.1–11.2, pp. 370–371.

The proofs are adapted from `NASC/VerifiedComputation/IntervalArithmetic.lean`
(`LipschitzOnEnclosures`, `exists_diam_enclosure_le`, `exists_enclosure_width_le`) in
[lean-NASC](https://github.com/bjbraams/lean-NASC).
-/

public section

noncomputable section

namespace TauCeti

namespace IntervalExpr

variable {ι : Type*}

/-- Every unary function of the expression is Lipschitz, with some constant, on the natural
extension of its argument over the box `X`. -/
def LipschitzOnEnclosures (X : ι → NonemptyInterval ℝ) : IntervalExpr ι → Prop
  | .var _ | .const _ => True
  | .add a b | .sub a b | .mul a b | .div a b =>
    a.LipschitzOnEnclosures X ∧ b.LipschitzOnEnclosures X
  | .unary f _ a => a.LipschitzOnEnclosures X ∧ ∃ K, LipschitzOnWith K f (a.enclosure X)

section Unfold

variable (X : ι → NonemptyInterval ℝ)

/-- A variable satisfies the Lipschitz condition. -/
@[simp] theorem lipschitzOnEnclosures_var (i : ι) : (var i).LipschitzOnEnclosures X := trivial

/-- A constant satisfies the Lipschitz condition. -/
@[simp] theorem lipschitzOnEnclosures_const (c : ℝ) :
    (const c : IntervalExpr ι).LipschitzOnEnclosures X := trivial

/-- A sum satisfies the Lipschitz condition exactly when both summands do. -/
@[simp] theorem lipschitzOnEnclosures_add_iff (a b : IntervalExpr ι) :
    (add a b).LipschitzOnEnclosures X ↔
      a.LipschitzOnEnclosures X ∧ b.LipschitzOnEnclosures X := Iff.rfl

/-- A difference satisfies the Lipschitz condition exactly when both operands do. -/
@[simp] theorem lipschitzOnEnclosures_sub_iff (a b : IntervalExpr ι) :
    (sub a b).LipschitzOnEnclosures X ↔
      a.LipschitzOnEnclosures X ∧ b.LipschitzOnEnclosures X := Iff.rfl

/-- A product satisfies the Lipschitz condition exactly when both factors do. -/
@[simp] theorem lipschitzOnEnclosures_mul_iff (a b : IntervalExpr ι) :
    (mul a b).LipschitzOnEnclosures X ↔
      a.LipschitzOnEnclosures X ∧ b.LipschitzOnEnclosures X := Iff.rfl

/-- A quotient satisfies the Lipschitz condition exactly when both operands do. -/
@[simp] theorem lipschitzOnEnclosures_div_iff (a b : IntervalExpr ι) :
    (div a b).LipschitzOnEnclosures X ↔
      a.LipschitzOnEnclosures X ∧ b.LipschitzOnEnclosures X := Iff.rfl

/-- `f a` satisfies the Lipschitz condition exactly when `a` does and `f` is Lipschitz on
the extension of `a`. -/
@[simp] theorem lipschitzOnEnclosures_unary_iff (f : ℝ → ℝ) (dom : Set ℝ) (a : IntervalExpr ι) :
    (unary f dom a).LipschitzOnEnclosures X ↔
      a.LipschitzOnEnclosures X ∧ ∃ K, LipschitzOnWith K f (a.enclosure X) := Iff.rfl

end Unfold

/-- The Lipschitz condition passes to smaller boxes. -/
theorem LipschitzOnEnclosures.mono {e : IntervalExpr ι} {X Y : ι → NonemptyInterval ℝ}
    (h : e.LipschitzOnEnclosures Y) (hXY : ∀ i, X i ≤ Y i) :
    e.LipschitzOnEnclosures X := by
  induction e with
  | var i => exact lipschitzOnEnclosures_var X i
  | const c => exact lipschitzOnEnclosures_const X c
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    simp only [lipschitzOnEnclosures_add_iff, lipschitzOnEnclosures_sub_iff,
      lipschitzOnEnclosures_mul_iff, lipschitzOnEnclosures_div_iff] at h ⊢
    exact ⟨ha h.1, hb h.2⟩
  | unary f dom a ha =>
    simp only [lipschitzOnEnclosures_unary_iff] at h ⊢
    obtain ⟨K, hK⟩ := h.2
    exact ⟨ha h.1, K, hK.mono (a.enclosure_mono hXY)⟩

/-- A binary operation that is `C¹` on the product of the natural extensions of two admissible
expressions is Lipschitz there, since these extensions are compact intervals. -/
private theorem exists_lipschitzOnWith_image2 {g : ℝ → ℝ → ℝ} {a b : IntervalExpr ι}
    {X : ι → NonemptyInterval ℝ} (ha : a.Admissible X) (hb : b.Admissible X)
    (hg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) (a.enclosure X ×ˢ b.enclosure X)) :
    ∃ K, LipschitzOnWith K (fun p : ℝ × ℝ ↦ g p.1 p.2) (a.enclosure X ×ˢ b.enclosure X) :=
  hg.exists_lipschitzOnWith one_ne_zero
    (ha.isConnected_enclosure.isPreconnected.convex.prod
      hb.isConnected_enclosure.isPreconnected.convex)
    (ha.isCompact_enclosure.prod hb.isCompact_enclosure)

variable [Fintype ι]

/-- A binary operation that is Lipschitz on the product of the natural extensions of two
expressions over `X` preserves a linear bound of the width of the extension by the sup norm
of the coordinate widths on the sub-boxes of `X`. -/
private theorem exists_image2_width_le {g : ℝ → ℝ → ℝ} {a b : IntervalExpr ι}
    {X : ι → NonemptyInterval ℝ}
    (hg : ∃ K, LipschitzOnWith K (fun p : ℝ × ℝ ↦ g p.1 p.2) (a.enclosure X ×ˢ b.enclosure X))
    (hA : ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : ι → NonemptyInterval ℝ, (∀ i, Y i ≤ X i) →
      ∀ s ∈ a.enclosure Y, ∀ t ∈ a.enclosure Y, |s - t| ≤ L * ‖fun i ↦ (Y i).length‖)
    (hB : ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : ι → NonemptyInterval ℝ, (∀ i, Y i ≤ X i) →
      ∀ s ∈ b.enclosure Y, ∀ t ∈ b.enclosure Y, |s - t| ≤ L * ‖fun i ↦ (Y i).length‖) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : ι → NonemptyInterval ℝ, (∀ i, Y i ≤ X i) →
      ∀ s ∈ Set.image2 g (a.enclosure Y) (b.enclosure Y),
      ∀ t ∈ Set.image2 g (a.enclosure Y) (b.enclosure Y),
        |s - t| ≤ L * ‖fun i ↦ (Y i).length‖ := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨C, hC, hCa⟩ := hA
  obtain ⟨D, -, hDb⟩ := hB
  refine ⟨K * max C D, by positivity, ?_⟩
  intro Y hY s hs t ht
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_image2.mp hs
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_image2.mp ht
  have hd : dist (x, y) (u, v) ≤ max C D * ‖fun i ↦ (Y i).length‖ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le
      ((hCa Y hY x hx u hu).trans (by gcongr; exact le_max_left C D))
      ((hDb Y hY y hy v hv).trans (by gcongr; exact le_max_right C D))
  rw [← Real.dist_eq, mul_assoc]
  exact (hK.dist_le_mul (x, y)
    (Set.mem_prod.mpr ⟨a.enclosure_mono hY hx, b.enclosure_mono hY hy⟩)
    (u, v) (Set.mem_prod.mpr ⟨a.enclosure_mono hY hu, b.enclosure_mono hY hv⟩)).trans
      (by gcongr)

/-- **Linear overestimation of the natural extension.** Let the natural extension of `e` be
admissible on the reference box `X`, with every unary function Lipschitz on its argument
enclosure over `X`. Then there is `L ≥ 0` such that, on every sub-box `Y ≤ X`, any two values
of the natural extension differ by at most `L` times the sup norm of the coordinate widths
of `Y`. -/
theorem exists_enclosure_width_le (e : IntervalExpr ι) (X : ι → NonemptyInterval ℝ)
    (h : e.Admissible X) (hL : e.LipschitzOnEnclosures X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : ι → NonemptyInterval ℝ, (∀ i, Y i ≤ X i) →
      ∀ s ∈ e.enclosure Y, ∀ t ∈ e.enclosure Y, |s - t| ≤ L * ‖fun i ↦ (Y i).length‖ := by
  induction e with
  | var i =>
    refine ⟨1, zero_le_one, fun Y _ s hs t ht ↦ ?_⟩
    simp only [enclosure_var, NonemptyInterval.coe_def] at hs ht
    have hd : dist s t ≤ (Y i).length := by
      simpa only [NonemptyInterval.length] using Real.dist_le_of_mem_Icc hs ht
    rw [one_mul, ← Real.dist_eq]
    exact hd.trans
      ((le_abs_self _).trans (norm_le_pi_norm (fun j ↦ (Y j).length) i))
  | const c =>
    refine ⟨0, le_rfl, fun Y _ s hs t ht ↦ ?_⟩
    simp only [enclosure_const, Set.mem_singleton_iff] at hs ht
    simp [hs, ht]
  | add a b ha hb =>
    simp only [admissible_add_iff, lipschitzOnEnclosures_add_iff, enclosure_add] at h hL ⊢
    exact exists_image2_width_le
      ⟨_, (LipschitzWith.prod_fst.add LipschitzWith.prod_snd).lipschitzOnWith⟩
      (ha h.1 hL.1) (hb h.2 hL.2)
  | sub a b ha hb =>
    simp only [admissible_sub_iff, lipschitzOnEnclosures_sub_iff, enclosure_sub] at h hL ⊢
    exact exists_image2_width_le
      ⟨_, (LipschitzWith.prod_fst.sub LipschitzWith.prod_snd).lipschitzOnWith⟩
      (ha h.1 hL.1) (hb h.2 hL.2)
  | mul a b ha hb =>
    simp only [admissible_mul_iff, lipschitzOnEnclosures_mul_iff, enclosure_mul] at h hL ⊢
    exact exists_image2_width_le (exists_lipschitzOnWith_image2 h.1 h.2
      (contDiff_fst.mul contDiff_snd).contDiffOn) (ha h.1 hL.1) (hb h.2 hL.2)
  | div a b ha hb =>
    simp only [admissible_div_iff, lipschitzOnEnclosures_div_iff, enclosure_div] at h hL ⊢
    exact exists_image2_width_le (exists_lipschitzOnWith_image2 h.1 h.2.1
      (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn fun p hp hz ↦
        h.2.2 (hz ▸ (Set.mem_prod.mp hp).2)))
      (ha h.1 hL.1) (hb h.2.1 hL.2)
  | unary f dom a ha =>
    simp only [admissible_unary_iff, lipschitzOnEnclosures_unary_iff] at h hL
    obtain ⟨C, hC, hCa⟩ := ha h.1 hL.1
    obtain ⟨K, hK⟩ := hL.2
    refine ⟨K * C, by positivity, ?_⟩
    intro Y hY s hs t ht
    simp only [enclosure_unary, Set.mem_image] at hs ht
    obtain ⟨x, hx, rfl⟩ := hs
    obtain ⟨y, hy, rfl⟩ := ht
    rw [← Real.dist_eq, mul_assoc]
    refine (hK.dist_le_mul x (a.enclosure_mono hY hx) y (a.enclosure_mono hY hy)).trans ?_
    rw [Real.dist_eq]
    gcongr
    exact hCa Y hY x hx y hy

/-- Under the hypotheses of `exists_enclosure_width_le`, there is `L ≥ 0` such that, on every
sub-box `Y ≤ X`, the diameter of the natural extension is at most `L` times the sup norm
of the coordinate widths of `Y`. -/
theorem exists_diam_enclosure_le (e : IntervalExpr ι) (X : ι → NonemptyInterval ℝ)
    (h : e.Admissible X) (hL : e.LipschitzOnEnclosures X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : ι → NonemptyInterval ℝ, (∀ i, Y i ≤ X i) →
      Metric.diam (e.enclosure Y) ≤ L * ‖fun i ↦ (Y i).length‖ := by
  obtain ⟨L, hL0, hLe⟩ := e.exists_enclosure_width_le X h hL
  refine ⟨L, hL0, fun Y hY ↦ ?_⟩
  exact Metric.diam_le_of_forall_dist_le (by positivity) fun s hs t ht ↦
    (Real.dist_eq s t).symm ▸ hLe Y hY s hs t ht

/-- **Distance from the natural extension to the range.** Under the hypotheses of
`exists_enclosure_width_le`, there is `L ≥ 0` such that every value of the natural extension
on a sub-box `Y ≤ X` differs from every value attained by `e` on that sub-box by at most `L`
times the sup norm of the coordinate widths of `Y`. -/
theorem exists_abs_sub_eval_le (e : IntervalExpr ι)
    (X : ι → NonemptyInterval ℝ) (h : e.Admissible X) (hL : e.LipschitzOnEnclosures X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : ι → NonemptyInterval ℝ, (∀ i, Y i ≤ X i) →
      ∀ s ∈ e.enclosure Y, ∀ x ∈ box Y,
        |s - e.eval x| ≤ L * ‖fun i ↦ (Y i).length‖ := by
  obtain ⟨L, hL0, hLe⟩ := e.exists_enclosure_width_le X h hL
  exact ⟨L, hL0, fun Y hY s hs x hx ↦ hLe Y hY s hs _ (e.eval_mem_enclosure hx)⟩

end IntervalExpr

end TauCeti
