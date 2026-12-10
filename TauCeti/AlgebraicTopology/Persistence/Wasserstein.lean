/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Bottleneck
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.MeanInequalities

/-!
# Wasserstein distances between persistence diagrams

For `q > 0` the `q`-cost of a matching `M` of two persistence diagrams is the `ℓ^q` norm of its
distances: the `q`-th root of the sum of the `q`-th powers of the `ℓ^∞` distances between matched
points and of the distances of the unmatched points of either diagram to the diagonal. The sums
are unconditional sums in `ℝ≥0∞`, so diagrams with infinitely many points are allowed. The
`q`-Wasserstein distance between two diagrams is the infimum of the `q`-costs of their matchings
(Dey–Wang, Definition 3.10, p. 75; Oudot, p. 63). Points are compared in `ℓ^∞`, where Dey–Wang use
the `ℓ^q` norm of the plane; the `ℓ^∞` distance is the smaller.

## Main definitions

* `TauCeti.Matching.qCost M q`: the `q`-cost of a matching.
* `TauCeti.wassersteinDist q D E`: the `q`-Wasserstein distance between two diagrams.

## Main results

* `TauCeti.Matching.cost_le_qCost`: for `q > 0` the bottleneck cost is at most the `q`-cost.
* `TauCeti.Matching.qCost_symm`, `TauCeti.Matching.qCost_refl`: the inverse matching has the same
  `q`-cost, and the identity matching has `q`-cost `0` for `q > 0`.
* `TauCeti.Matching.qCost_trans_le`: for `q ≥ 1`, composing matchings adds at most their
  `q`-costs (Minkowski's inequality).
* `TauCeti.bottleneckDist_le_wassersteinDist`: for `q > 0`, `d_B ≤ W_q`.
* `TauCeti.wassersteinDist_triangle`, `TauCeti.wassersteinDist_comm`,
  `TauCeti.wassersteinDist_self`: for `q ≥ 1` the `q`-Wasserstein distance is an extended
  pseudometric on diagrams.

## References

* T. K. Dey and Y. Wang, *Computational Topology for Data Analysis*, Cambridge University Press,
  2022, Definition 3.10, p. 75.
* S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, Mathematical
  Surveys and Monographs 209, American Mathematical Society, 2015, p. 63.

The composition argument follows B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Geometry/Persistence/DiagramDistances.lean` (`diagramWassersteinEDist_triangle`, for
finite diagrams), here for unconditional sums.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

namespace Matching

variable {D E F : Diagram}

/-- The `q`-cost of a matching: the `q`-th root of the sum, over the points `x` of the first
diagram, of the `q`-th power of the distance from `x` to its matched point, or to the diagonal
when `x` is unmatched, plus the sum of the `q`-th powers of the distances of the unmatched points
of the second diagram to the diagonal. The sums are unconditional sums in `ℝ≥0∞`. -/
def qCost (M : Matching D E) (q : ℝ) : ℝ≥0∞ :=
  ((∑' x : D.Pt, (M x).elim (diagDist x.point ^ q) fun y ↦ pointDist x.point y.point ^ q) +
    ∑' y : E.Pt, (M.symm y).elim (diagDist y.point ^ q) fun _ ↦ 0) ^ (1 / q)

/-- Unfolding `TauCeti.Matching.qCost`. -/
theorem qCost_def (M : Matching D E) (q : ℝ) :
    qCost M q =
      ((∑' x : D.Pt, (M x).elim (diagDist x.point ^ q) fun y ↦ pointDist x.point y.point ^ q) +
        ∑' y : E.Pt, (M.symm y).elim (diagDist y.point ^ q) fun _ ↦ 0) ^ (1 / q) :=
  (rfl)

/-- The sum over the matched pairs, read from either diagram. -/
private theorem tsum_elim_zero_comm (M : Matching D E) (g : D.Pt → E.Pt → ℝ≥0∞) :
    ∑' x, (M x).elim 0 (g x) = ∑' y, (M.symm y).elim 0 fun x ↦ g x y := by
  classical
  have h1 (x : D.Pt) : (M x).elim 0 (g x) = ∑' y, if M x = some y then g x y else 0 := by
    rcases M x with _ | y <;> simp
  have h2 (y : E.Pt) :
      (M.symm y).elim 0 (fun x ↦ g x y) = ∑' x, if M x = some y then g x y else 0 := by
    rcases hy : M.symm y with _ | x
    · refine (tsum_eq_zero_iff.2 fun x ↦ ite_eq_right_iff.2 fun h ↦ ?_).symm
      simp [(PEquiv.eq_some_iff M).2 h] at hy
    · have hx : M x = some y := (PEquiv.eq_some_iff M).1 hy
      rw [Option.elim_some, tsum_eq_single x fun x' hx' ↦ ite_eq_right_iff.2 fun h ↦ ?_]
      · simp [hx]
      · exact absurd (Option.some_injective _ (((PEquiv.eq_some_iff M).2 h).symm.trans hy)) hx'
  simp only [h1, h2]
  exact tsum_comm

/-- Splitting `Option.elim` into its two branches. -/
private theorem elim_eq_add {α : Type*} (o : Option α) (a : ℝ≥0∞) (f : α → ℝ≥0∞) :
    o.elim a f = o.elim a (fun _ ↦ 0) + o.elim 0 f := by
  rcases o with _ | v <;> simp

/-- The sum inside the `q`-cost, with the matched pairs read from the second diagram. -/
private theorem tsum_add_tsum_eq_symm (M : Matching D E) (q : ℝ) :
    (∑' x : D.Pt, (M x).elim (diagDist x.point ^ q) fun y ↦ pointDist x.point y.point ^ q) +
        ∑' y : E.Pt, (M.symm y).elim (diagDist y.point ^ q) (fun _ ↦ 0) =
      (∑' y : E.Pt, (M.symm y).elim (diagDist y.point ^ q) fun x ↦
          pointDist x.point y.point ^ q) +
        ∑' x : D.Pt, (M x).elim (diagDist x.point ^ q) fun _ ↦ 0 := by
  have hL : (∑' x : D.Pt, (M x).elim (diagDist x.point ^ q) fun y ↦
      pointDist x.point y.point ^ q) = (∑' x : D.Pt, (M x).elim (diagDist x.point ^ q) fun _ ↦ 0) +
        ∑' x : D.Pt, (M x).elim 0 fun y ↦ pointDist x.point y.point ^ q := by
    rw [← tsum_add]
    exact tsum_congr fun x ↦ elim_eq_add _ _ _
  have hR : (∑' y : E.Pt, (M.symm y).elim (diagDist y.point ^ q) fun x ↦
      pointDist x.point y.point ^ q) =
        (∑' y : E.Pt, (M.symm y).elim (diagDist y.point ^ q) fun _ ↦ 0) +
          ∑' y : E.Pt, (M.symm y).elim 0 fun x ↦ pointDist x.point y.point ^ q := by
    rw [← tsum_add]
    exact tsum_congr fun y ↦ elim_eq_add _ _ _
  rw [hL, hR, tsum_elim_zero_comm M fun x y ↦ pointDist x.point y.point ^ q]
  ring

/-- The inverse of a matching has the same `q`-cost. -/
@[simp]
theorem qCost_symm (M : Matching D E) (q : ℝ) : qCost M.symm q = qCost M q := by
  have h (y : E.Pt) : ((M.symm y).elim (diagDist y.point ^ q) fun x ↦
      pointDist y.point x.point ^ q) =
        (M.symm y).elim (diagDist y.point ^ q) fun x ↦ pointDist x.point y.point ^ q :=
    congrArg ((M.symm y).elim _) (funext fun x ↦ by rw [pointDist_comm])
  rw [qCost_def, qCost_def, PEquiv.symm_symm, tsum_add_tsum_eq_symm M q, tsum_congr h]

/-- The distances of a matching, indexed by the points of both diagrams: a point of the first
diagram carries its distance to its matched point, or to the diagonal when it is unmatched, and a
point of the second diagram carries its distance to the diagonal when it is unmatched, and `0`
otherwise. -/
private def qVec (M : Matching D E) : D.Pt ⊕ E.Pt → ℝ≥0∞ :=
  Sum.elim (fun x ↦ (M x).elim (diagDist x.point) fun y ↦ pointDist x.point y.point)
    fun y ↦ (M.symm y).elim (diagDist y.point) fun _ ↦ 0

/-- A power of `Option.elim` is the `Option.elim` of the powers. -/
private theorem elim_rpow {α : Type*} (o : Option α) (a : ℝ≥0∞) (f : α → ℝ≥0∞) (q : ℝ) :
    o.elim a f ^ q = o.elim (a ^ q) fun v ↦ f v ^ q := by
  rcases o with _ | v <;> simp

/-- For `q > 0` the `q`-cost is the `ℓ^q` norm of `qVec`. -/
private theorem qCost_eq_tsum_qVec (M : Matching D E) {q : ℝ} (hq : 0 < q) :
    qCost M q = (∑' s, qVec M s ^ q) ^ (1 / q) := by
  rw [qCost_def, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp only [qVec, Sum.elim_inl, Sum.elim_inr, elim_rpow, ENNReal.zero_rpow_of_pos hq]

/-- For `q > 0` the bottleneck cost of a matching is at most its `q`-cost. -/
theorem cost_le_qCost (M : Matching D E) {q : ℝ} (hq : 0 < q) : M.cost ≤ qCost M q := by
  have key (s : D.Pt ⊕ E.Pt) : qVec M s ≤ qCost M q := by
    rw [qCost_eq_tsum_qVec M hq]
    calc qVec M s = (qVec M s ^ q) ^ (1 / q) := by rw [one_div, ENNReal.rpow_rpow_inv hq.ne']
      _ ≤ _ := ENNReal.rpow_le_rpow (le_tsum (fun s ↦ qVec M s ^ q) s) (by positivity)
  refine cost_le_iff.2 ⟨fun x y h ↦ ?_, fun x h ↦ ?_, fun y h ↦ ?_⟩
  · simpa [qVec, h] using key (.inl x)
  · simpa [qVec, h] using key (.inl x)
  · simpa [qVec, h] using key (.inr y)

/-- For `q > 0` the identity matching of a diagram with itself has `q`-cost `0`. -/
@[simp]
theorem qCost_refl (D : Diagram) {q : ℝ} (hq : 0 < q) : qCost (PEquiv.refl D.Pt) q = 0 := by
  simp [qCost_def, PEquiv.refl_apply, PEquiv.symm_refl, ENNReal.zero_rpow_of_pos hq, hq]

/-- The composite of two matchings, evaluated at a point that the first matching leaves
unmatched. -/
private theorem trans_apply_of_eq_none (M : Matching D E) (N : Matching E F) {x : D.Pt}
    (h : M x = none) : M.trans N x = none :=
  (PEquiv.trans_eq_none M N x).2 fun _ _ ↦ Or.inl (by simp [h])

/-- The composite of two matchings, evaluated at a point that the first matching sends to `y`. -/
private theorem trans_apply_of_eq_some (M : Matching D E) (N : Matching E F) {x : D.Pt}
    {y : E.Pt} (h : M x = some y) : M.trans N x = N y :=
  Option.ext fun z ↦ by rw [PEquiv.trans_eq_some]; simp [h]

/-- The index of a term of the `q`-cost of a composite matching `M.trans N` among the points of
the three diagrams: a point of the first diagram matched by `M` to `y` goes to `y`, and an
unmatched point of the third diagram that `N` matches to a point `y` left unmatched by `M` goes to
`y`. -/
private def transIndex (M : Matching D E) (N : Matching E F) :
    D.Pt ⊕ F.Pt → D.Pt ⊕ (E.Pt ⊕ F.Pt) :=
  Sum.elim (fun x ↦ (M x).elim (.inl x) fun y ↦ .inr (.inl y))
    fun z ↦ (N.symm z).elim (.inr (.inr z)) fun y ↦
      (M.symm y).elim (.inr (.inl y)) fun _ ↦ .inr (.inr z)

/-- Distinct terms of the composite go to distinct indices. -/
private theorem transIndex_injective (M : Matching D E) (N : Matching E F) :
    Function.Injective (transIndex M N) := by
  have key : ∀ (x : D.Pt) (z : F.Pt), transIndex M N (.inl x) ≠ transIndex M N (.inr z) := by
    intro x z h
    simp only [transIndex, Sum.elim_inl, Sum.elim_inr] at h
    rcases hz : N.symm z with _ | y'
    · rcases hx : M x with _ | y <;>
        simp only [hx, hz, Option.elim_none, Option.elim_some, Sum.inr.injEq, reduceCtorEq] at h
    · rcases hy : M.symm y' with _ | x'' <;> rcases hx : M x with _ | y <;>
        simp only [hx, hz, hy, Option.elim_none, Option.elim_some, Sum.inr.injEq,
          Sum.inl.injEq, reduceCtorEq] at h
      subst h
      simp [(PEquiv.eq_some_iff M).2 hx] at hy
  rintro (x | z) (x' | z') h
  · simp only [transIndex, Sum.elim_inl] at h
    rcases hx : M x with _ | y <;> rcases hx' : M x' with _ | y' <;>
      simp only [hx, hx', Option.elim_none, Option.elim_some, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h
    · rw [h]
    · subst h
      exact congrArg _ (Option.some_injective _
        (((PEquiv.eq_some_iff M).2 hx).symm.trans ((PEquiv.eq_some_iff M).2 hx')))
  · exact absurd h (key x z')
  · exact absurd h.symm (key x' z)
  · simp only [transIndex, Sum.elim_inr] at h
    rcases hz : N.symm z with _ | y <;> rcases hz' : N.symm z' with _ | y'
    · simp only [hz, hz', Option.elim_none, Sum.inr.injEq] at h
      rw [h]
    · rcases hy' : M.symm y' with _ | x' <;>
        simp only [hz, hz', hy', Option.elim_none, Option.elim_some, Sum.inr.injEq,
          reduceCtorEq] at h
      rw [h]
    · rcases hy : M.symm y with _ | x <;>
        simp only [hz, hz', hy, Option.elim_none, Option.elim_some, Sum.inr.injEq,
          reduceCtorEq] at h
      rw [h]
    · rcases hy : M.symm y with _ | x <;> rcases hy' : M.symm y' with _ | x' <;>
        simp only [hz, hz', hy, hy', Option.elim_none, Option.elim_some, Sum.inr.injEq,
          Sum.inl.injEq, reduceCtorEq] at h
      · subst h
        exact congrArg _ (Option.some_injective _
          (((PEquiv.eq_some_iff N).1 hz).symm.trans ((PEquiv.eq_some_iff N).1 hz')))
      · rw [h]

/-- The terms of the `q`-cost of `M`, with the matched pairs read from the second diagram, as a
vector on the points of the three diagrams. -/
private def transLeft (M : Matching D E) : D.Pt ⊕ (E.Pt ⊕ F.Pt) → ℝ≥0∞ :=
  Sum.elim (fun x ↦ (M x).elim (diagDist x.point) fun _ ↦ 0)
    (Sum.elim (fun y ↦ (M.symm y).elim (diagDist y.point) fun x ↦ pointDist x.point y.point) 0)

/-- The terms of the `q`-cost of `N` as a vector on the points of the three diagrams. -/
private def transRight (N : Matching E F) : D.Pt ⊕ (E.Pt ⊕ F.Pt) → ℝ≥0∞ :=
  Sum.elim 0 (qVec N)

/-- The `q`-th powers of `transLeft M` sum to those of `qVec M`. -/
private theorem tsum_transLeft_rpow (M : Matching D E) {q : ℝ} (hq : 0 < q) :
    ∑' t, transLeft (F := F) M t ^ q = ∑' s, qVec M s ^ q := by
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp only [transLeft, qVec, Sum.elim_inl, Sum.elim_inr, elim_rpow, Pi.zero_apply,
    ENNReal.zero_rpow_of_pos hq, tsum_zero, add_zero]
  rw [tsum_add_tsum_eq_symm M q, add_comm]

/-- The `q`-th powers of `transRight N` sum to those of `qVec N`. -/
private theorem tsum_transRight_rpow (N : Matching E F) {q : ℝ} (hq : 0 < q) :
    ∑' t, transRight (D := D) N t ^ q = ∑' s, qVec N s ^ q := by
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp only [transRight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ENNReal.zero_rpow_of_pos hq,
    tsum_zero, zero_add]

/-- Each term of the `q`-cost of `M.trans N` is at most the sum of the terms of the `q`-costs of
`M` and `N` at its index. -/
private theorem qVec_trans_le (M : Matching D E) (N : Matching E F) (s : D.Pt ⊕ F.Pt) :
    qVec (M.trans N) s ≤
      transLeft M (transIndex M N s) + transRight N (transIndex M N s) := by
  rcases s with x | z
  · rcases hx : M x with _ | y
    · simp [qVec, transIndex, transLeft, transRight, hx, trans_apply_of_eq_none M N hx]
    · have hy : M.symm y = some x := (PEquiv.eq_some_iff M).2 hx
      rcases hNy : N y with _ | z
      · simpa [qVec, transIndex, transLeft, transRight, hx, hy, hNy,
          trans_apply_of_eq_some M N hx] using diagDist_le_pointDist_add x.point y.point
      · simpa [qVec, transIndex, transLeft, transRight, hx, hy, hNy,
          trans_apply_of_eq_some M N hx] using pointDist_triangle x.point y.point z.point
  · have hP : (M.trans N).symm z = (N.symm z).bind M.symm := by
      rw [PEquiv.symm_trans_rev]
      rfl
    rcases hz : N.symm z with _ | y
    · simp [qVec, transIndex, transLeft, transRight, hz, hP]
    · have hNy : N y = some z := (PEquiv.eq_some_iff N).1 hz
      rcases hy : M.symm y with _ | x
      · simpa [qVec, transIndex, transLeft, transRight, hz, hy, hNy, hP, pointDist_comm,
          add_comm] using diagDist_le_pointDist_add z.point y.point
      · simp [qVec, transIndex, transLeft, transRight, hz, hy, hP]

/-- For `q ≥ 1`, composing matchings adds at most their `q`-costs: the terms of the composite are
bounded by sums of terms of the two matchings, and Minkowski's inequality applies. -/
theorem qCost_trans_le (M : Matching D E) (N : Matching E F) {q : ℝ} (hq : 1 ≤ q) :
    qCost (M.trans N) q ≤ qCost M q + qCost N q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [qCost_eq_tsum_qVec _ hq0, qCost_eq_tsum_qVec M hq0, qCost_eq_tsum_qVec N hq0,
    ← tsum_transLeft_rpow (F := F) M hq0, ← tsum_transRight_rpow (D := D) N hq0]
  calc (∑' s, qVec (M.trans N) s ^ q) ^ (1 / q)
      ≤ (∑' t, (transLeft M t + transRight N t) ^ q) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow ((tsum_le_tsum fun s ↦
          ENNReal.rpow_le_rpow (qVec_trans_le M N s) hq0.le).trans ?_) (by positivity)
        exact tsum_comp_le_tsum_of_injective (transIndex_injective M N)
          fun t ↦ (transLeft M t + transRight N t) ^ q
    _ ≤ _ := ENNReal.Lp_add_le_tsum _ _ hq

end Matching

/-- The `q`-Wasserstein distance between two persistence diagrams: the infimum of the `q`-costs of
their matchings. -/
def wassersteinDist (q : ℝ) (D E : Diagram) : ℝ≥0∞ :=
  ⨅ M : Matching D E, M.qCost q

/-- Unfolding `TauCeti.wassersteinDist`. -/
theorem wassersteinDist_def (q : ℝ) (D E : Diagram) :
    wassersteinDist q D E = ⨅ M : Matching D E, M.qCost q :=
  (rfl)

variable {D E F : Diagram}

/-- The `q`-Wasserstein distance is at most the `q`-cost of any matching. -/
theorem wassersteinDist_le_qCost (q : ℝ) (M : Matching D E) : wassersteinDist q D E ≤ M.qCost q :=
  iInf_le _ M

/-- For `q > 0` the bottleneck distance is at most the `q`-Wasserstein distance. -/
theorem bottleneckDist_le_wassersteinDist {q : ℝ} (hq : 0 < q) (D E : Diagram) :
    bottleneckDist D E ≤ wassersteinDist q D E :=
  le_iInf fun M ↦ (bottleneckDist_le_cost M).trans (M.cost_le_qCost hq)

/-- The `q`-Wasserstein distance is symmetric. -/
theorem wassersteinDist_comm (q : ℝ) (D E : Diagram) :
    wassersteinDist q D E = wassersteinDist q E D :=
  le_antisymm (le_iInf fun M ↦ by simpa using wassersteinDist_le_qCost q M.symm)
    (le_iInf fun M ↦ by simpa using wassersteinDist_le_qCost q M.symm)

/-- For `q > 0` the `q`-Wasserstein distance from a diagram to itself is `0`. -/
@[simp]
theorem wassersteinDist_self {q : ℝ} (hq : 0 < q) (D : Diagram) : wassersteinDist q D D = 0 :=
  le_antisymm ((wassersteinDist_le_qCost q (PEquiv.refl D.Pt)).trans_eq
    (Matching.qCost_refl D hq)) bot_le

/-- The triangle inequality for the `q`-Wasserstein distance, `q ≥ 1`. -/
theorem wassersteinDist_triangle {q : ℝ} (hq : 1 ≤ q) (D E F : Diagram) :
    wassersteinDist q D F ≤ wassersteinDist q D E + wassersteinDist q E F :=
  ENNReal.le_iInf_add_iInf fun M N ↦
    (wassersteinDist_le_qCost q (M.trans N)).trans (M.qCost_trans_le N hq)

end TauCeti
