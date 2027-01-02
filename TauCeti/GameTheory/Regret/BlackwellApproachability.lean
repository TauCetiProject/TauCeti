/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Combination
import TauCeti.Geometry.Convex.Cone.Farkas

/-!
# Blackwell approachability

In a repeated two-player game with vector payoffs `r : ι → κ → E` over finite action sets `ι` and
`κ`, the expected payoff of mixed strategies `p ∈ simplex ι` and `q ∈ simplex κ` is
`TauCeti.mixedPayoff r p q = ∑ i, ∑ j, (p i * q j) • r i j`. A target set `S ⊆ E` is
response-satisfiable (`TauCeti.ResponseSatisfiable r S`) if against every mixed `q` there is a
mixed `p` with `mixedPayoff r p q ∈ S`, and approachable (`TauCeti.Approachable r S`) if some
history-dependent mixed strategy drives `Metric.infDist` of the time-averaged expected payoff to
`S` to `0` against every opponent sequence.

For convex response-satisfiable `S` in any real inner product space `E`, Farkas's lemma yields the
halfspace step (`TauCeti.exists_mem_simplex_inner_sub_le_zero`), giving the quadratic potential
recurrence `TauCeti.sq_mul_infDist_avg_succ_le` and explicit rate `D / √T`
(`TauCeti.blackwell_approachability`), where `D` is the diameter of
`Set.range (Function.uncurry r)`. Intersecting `closure S` with the compact convex hull of the pure
payoffs avoids assuming finite-dimensionality or completeness of `E`, as well as closedness or
nonemptiness of `S`.

Conversely, for any nonempty closed target `S` in a real seminormed space (not necessarily convex),
failure of response-satisfiability yields a fixed mixed `q₀` and `δ > 0` keeping every time average
at distance at least `δ` from `S` (`TauCeti.blackwell_converse`), giving Blackwell's equivalence
`TauCeti.approachable_iff_responseSatisfiable` for nonempty closed convex sets.

## Main definitions and results

* `TauCeti.mixedPayoff`, `TauCeti.ResponseSatisfiable`, `TauCeti.Approachable`.
* `TauCeti.mixedPayoff_mem_convexHull`, `TauCeti.norm_mixedPayoff_sub_le_diam`.
* `TauCeti.exists_mem_simplex_inner_sub_le_zero`: halfspace step from Farkas's lemma.
* `TauCeti.sq_mul_infDist_avg_succ_le`: one-step squared-distance recurrence.
* `TauCeti.blackwell_approachability`, `TauCeti.approachable_of_responseSatisfiable`.
* `TauCeti.blackwell_converse`, `TauCeti.approachable_iff_responseSatisfiable`.

## References

* D. Blackwell, *An analog of the minimax theorem for vector payoffs*, Pacific J. Math. **6**
  (1956), 1-8, Theorems 1 and 3.
-/

public section

open Finset Filter Topology
open scoped InnerProductSpace Matrix

namespace TauCeti

/-! ### Mixed vector payoffs and response-satisfiability -/

section MixedPayoff

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]

/-- The mixed extension of a vector payoff `r : ι → κ → E`: the expected payoff vector when the
player mixes with weights `p` and the opponent with weights `q`. -/
def mixedPayoff [AddCommMonoid E] [Module ℝ E] (r : ι → κ → E) (p : ι → ℝ) (q : κ → ℝ) : E :=
  ∑ i, ∑ j, (p i * q j) • r i j

/-- The mixed payoff is the weighted sum `∑ i, ∑ j, (p i * q j) • r i j`. -/
theorem mixedPayoff_def [AddCommMonoid E] [Module ℝ E] (r : ι → κ → E) (p : ι → ℝ) (q : κ → ℝ) :
    mixedPayoff r p q = ∑ i, ∑ j, (p i * q j) • r i j :=
  (rfl)

section Module

variable [AddCommMonoid E] [Module ℝ E]

/-- Playing pure action `i` against mixed `q` gives the `q`-average of row `i`. -/
@[simp]
theorem mixedPayoff_single_left [DecidableEq ι] (r : ι → κ → E) (i : ι) (q : κ → ℝ) :
    mixedPayoff r (Pi.single i 1) q = ∑ j, q j • r i j := by
  simp [mixedPayoff_def, Pi.single_apply]

/-- Playing mixed `p` against pure action `j` gives the `p`-average of column `j`. -/
@[simp]
theorem mixedPayoff_single_right [DecidableEq κ] (r : ι → κ → E) (p : ι → ℝ) (j : κ) :
    mixedPayoff r p (Pi.single j 1) = ∑ i, p i • r i j := by
  simp [mixedPayoff_def, Pi.single_apply]

/-- Playing pure actions `i` and `j` yields the pure payoff vector `r i j`. -/
theorem mixedPayoff_single_single [DecidableEq ι] [DecidableEq κ] (r : ι → κ → E) (i : ι) (j : κ) :
    mixedPayoff r (Pi.single i 1) (Pi.single j 1) = r i j := by
  simp [Pi.single_apply]

@[simp]
theorem mixedPayoff_zero_left (r : ι → κ → E) (q : κ → ℝ) : mixedPayoff r 0 q = 0 := by
  simp [mixedPayoff_def]

@[simp]
theorem mixedPayoff_zero_right (r : ι → κ → E) (p : ι → ℝ) : mixedPayoff r p 0 = 0 := by
  simp [mixedPayoff_def]

@[simp]
theorem mixedPayoff_add_left (r : ι → κ → E) (p p' : ι → ℝ) (q : κ → ℝ) :
    mixedPayoff r (p + p') q = mixedPayoff r p q + mixedPayoff r p' q := by
  simp only [mixedPayoff_def, Pi.add_apply, add_mul, add_smul, sum_add_distrib]

@[simp]
theorem mixedPayoff_add_right (r : ι → κ → E) (p : ι → ℝ) (q q' : κ → ℝ) :
    mixedPayoff r p (q + q') = mixedPayoff r p q + mixedPayoff r p q' := by
  simp only [mixedPayoff_def, Pi.add_apply, mul_add, add_smul, sum_add_distrib]

@[simp]
theorem mixedPayoff_smul_left (r : ι → κ → E) (c : ℝ) (p : ι → ℝ) (q : κ → ℝ) :
    mixedPayoff r (c • p) q = c • mixedPayoff r p q := by
  simp only [mixedPayoff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, smul_sum]

@[simp]
theorem mixedPayoff_smul_right (r : ι → κ → E) (c : ℝ) (p : ι → ℝ) (q : κ → ℝ) :
    mixedPayoff r p (c • q) = c • mixedPayoff r p q := by
  simp only [mixedPayoff_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_smul, smul_sum]

@[simp]
theorem mixedPayoff_sum_left {α : Type*} (r : ι → κ → E) (s : Finset α) (p : α → ι → ℝ)
    (q : κ → ℝ) : mixedPayoff r (∑ a ∈ s, p a) q = ∑ a ∈ s, mixedPayoff r (p a) q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, ih]

@[simp]
theorem mixedPayoff_sum_right {α : Type*} (r : ι → κ → E) (p : ι → ℝ) (s : Finset α)
    (q : α → κ → ℝ) : mixedPayoff r p (∑ a ∈ s, q a) = ∑ a ∈ s, mixedPayoff r p (q a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, ih]

/-- A target set `S` is response-satisfiable for `r` if against every mixed strategy `q` of the
opponent there is a mixed strategy `p` whose expected payoff lies in `S`. -/
def ResponseSatisfiable (r : ι → κ → E) (S : Set E) : Prop :=
  ∀ q ∈ simplex κ, ∃ p ∈ simplex ι, mixedPayoff r p q ∈ S

/-- Response-satisfiability is monotone in the target set. -/
theorem ResponseSatisfiable.mono {r : ι → κ → E} {S T : Set E} (hST : S ⊆ T)
    (h : ResponseSatisfiable r S) : ResponseSatisfiable r T := fun q hq ↦
  let ⟨p, hp, hmem⟩ := h q hq
  ⟨p, hp, hST hmem⟩

end Module

/-- Every mixed payoff of strategies in the simplices lies in the convex hull of the pure
payoffs. -/
theorem mixedPayoff_mem_convexHull [AddCommGroup E] [Module ℝ E] (r : ι → κ → E) {p : ι → ℝ}
    {q : κ → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ simplex κ) :
    mixedPayoff r p q ∈ convexHull ℝ (Set.range (Function.uncurry r)) := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.mp hp
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.mp hq
  have hrew : mixedPayoff r p q = ∑ i, p i • ∑ j, q j • r i j := by
    simp only [mixedPayoff_def, smul_sum, smul_smul]
  rw [hrew]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hp0 i) hp1 fun i _ ↦
    (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hq0 j) hq1 fun j _ ↦
      subset_convexHull ℝ _ ⟨(i, j), rfl⟩

/-- The mixed payoff is jointly continuous in the two mixed strategies. -/
@[fun_prop]
theorem continuous_mixedPayoff [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module ℝ E] [ContinuousSMul ℝ E] (r : ι → κ → E) :
    Continuous fun pq : (ι → ℝ) × (κ → ℝ) ↦ mixedPayoff r pq.fst pq.snd := by
  unfold mixedPayoff
  refine continuous_finsetSum univ fun i _ ↦ continuous_finsetSum univ fun j _ ↦ ?_
  fun_prop

/-- Any two points in the convex hull of the pure payoffs are at distance at most the diameter of
the pure payoff set. -/
theorem dist_le_diam_of_mem_convexHull_range {ι κ E : Type*} [Finite ι] [Finite κ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (r : ι → κ → E) {x y : E}
    (hx : x ∈ convexHull ℝ (Set.range (Function.uncurry r)))
    (hy : y ∈ convexHull ℝ (Set.range (Function.uncurry r))) :
    dist x y ≤ Metric.diam (Set.range (Function.uncurry r)) := by
  have hbdd : Bornology.IsBounded (convexHull ℝ (Set.range (Function.uncurry r))) :=
    isBounded_convexHull.mpr (Set.finite_range _).isBounded
  exact (Metric.dist_le_diam_of_mem hbdd hx hy).trans_eq (convexHull_diam _)

/-- Norm form of `dist_le_diam_of_mem_convexHull_range`. -/
theorem norm_sub_le_diam_of_mem_convexHull_range {ι κ E : Type*} [Finite ι] [Finite κ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (r : ι → κ → E) {x y : E}
    (hx : x ∈ convexHull ℝ (Set.range (Function.uncurry r)))
    (hy : y ∈ convexHull ℝ (Set.range (Function.uncurry r))) :
    ‖x - y‖ ≤ Metric.diam (Set.range (Function.uncurry r)) :=
  dist_eq_norm x y ▸ dist_le_diam_of_mem_convexHull_range r hx hy

section Seminormed

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any two mixed payoffs differ in norm by at most the diameter of the pure payoff set. -/
theorem norm_mixedPayoff_sub_le_diam (r : ι → κ → E) {p p' : ι → ℝ} {q q' : κ → ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex κ) (hp' : p' ∈ simplex ι) (hq' : q' ∈ simplex κ) :
    ‖mixedPayoff r p q - mixedPayoff r p' q'‖ ≤ Metric.diam (Set.range (Function.uncurry r)) :=
  norm_sub_le_diam_of_mem_convexHull_range r (mixedPayoff_mem_convexHull r hp hq)
    (mixedPayoff_mem_convexHull r hp' hq')

/-- For a response-satisfiable target `S`, every mixed payoff lies within the diameter of the pure
payoffs from `S`. -/
theorem infDist_mixedPayoff_le_diam (r : ι → κ → E) {S : Set E} (hresp : ResponseSatisfiable r S)
    {p : ι → ℝ} {q : κ → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ simplex κ) :
    Metric.infDist (mixedPayoff r p q) S ≤ Metric.diam (Set.range (Function.uncurry r)) := by
  obtain ⟨p', hp', hmem⟩ := hresp q hq
  exact (Metric.infDist_le_dist_of_mem hmem).trans
    (dist_le_diam_of_mem_convexHull_range r (mixedPayoff_mem_convexHull r hp hq)
      (mixedPayoff_mem_convexHull r hp' hq))

/-- If a convex target `S` contains every pure payoff, then every time-averaged expected payoff
lies in `S` and has distance `0` to `S`. -/
theorem infDist_avg_eq_zero_of_range_subset (r : ι → κ → E) {S : Set E} (hcv : Convex ℝ S)
    (hsub : Set.range (Function.uncurry r) ⊆ S) {p : ℕ → ι → ℝ} {q : ℕ → κ → ℝ}
    (hp : ∀ t, p t ∈ simplex ι) (hq : ∀ t, q t ∈ simplex κ) {T : ℕ} (hT : 1 ≤ T) :
    Metric.infDist ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) (q t)) S = 0 := by
  have hmem : (T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) (q t) ∈ S :=
    hcv.inv_smul_sum_range_mem (Nat.one_le_iff_ne_zero.mp hT) fun t _ ↦
      convexHull_min hsub hcv (mixedPayoff_mem_convexHull r (hp t) (hq t))
  exact Metric.infDist_zero_of_mem hmem

end Seminormed

end MixedPayoff

/-! ### The halfspace step -/

section HalfspaceStep

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]

private theorem inner_mixedPayoff_sub_eq_sum [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ι → κ → E) {p : ι → ℝ} {q : κ → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) (v π : E) :
    ⟪v, mixedPayoff r p q - π⟫_ℝ = ∑ i, ∑ j, p i * q j * ⟪v, r i j - π⟫_ℝ := by
  have hsum : ∑ i, ∑ j, p i * q j = 1 := by simp only [← mul_sum, hq, mul_one, hp]
  have hsub : mixedPayoff r p q - π = ∑ i, ∑ j, (p i * q j) • (r i j - π) := by
    simp only [mixedPayoff_def, smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul]
  rw [hsub]
  simp only [inner_sum, real_inner_smul_right]

private theorem exists_simplex_col_nonpos_or_row_pos [Nonempty ι] (M : Matrix κ ι ℝ) :
    (∃ p ∈ simplex ι, ∀ j : κ, ∑ i, p i * M j i ≤ 0) ∨
      ∃ q ∈ simplex κ, ∀ i : ι, 0 < ∑ j, q j * M j i := by
  classical
  by_cases hsol : ∃ p ∈ simplex ι, ∀ j : κ, ∑ i, p i * M j i ≤ 0
  · exact Or.inl hsol
  right
  let A : Matrix (κ ⊕ ι) ι ℝ := fun s i ↦
    match s with
    | Sum.inl j => M j i
    | Sum.inr k => if k = i then -1 else 0
  let Emat : Matrix Unit ι ℝ := fun _ _ ↦ 1
  have hinfeas : ¬ ∃ p : ι → ℝ, A *ᵥ p ≤ 0 ∧ Emat *ᵥ p = fun _ ↦ 1 := by
    rintro ⟨p, hA, hE⟩
    have hp1 : ∑ i, p i = 1 := by simpa [Emat, Matrix.mulVec, dotProduct] using congrFun hE ()
    have hp0 : ∀ i, 0 ≤ p i := fun i ↦ by
      simpa [A, Matrix.mulVec, dotProduct] using hA (Sum.inr i)
    refine hsol ⟨p, mem_simplex_iff.mpr ⟨hp0, hp1⟩, fun j ↦ ?_⟩
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hA (Sum.inl j)
  obtain ⟨y, hy, z, h0, hlt⟩ :=
    (Matrix.not_exists_mulVec_le_and_mulVec_eq_iff A 0 Emat (fun _ ↦ 1)).mp hinfeas
  have hz : z () < 0 := by simpa [dotProduct] using hlt
  let u : κ → ℝ := fun j ↦ y (Sum.inl j)
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦ hy (Sum.inl j)
  have hcoord : ∀ i, -z () ≤ ∑ j, u j * M j i := fun i ↦ by
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A,
      Emat, mul_ite, mul_neg, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
      Fintype.sum_unique] at hi
    change ∑ j, u j * M j i + -y (Sum.inr i) + z () = 0 at hi
    have hwi : 0 ≤ y (Sum.inr i) := hy (Sum.inr i)
    linarith
  have husum : 0 < ∑ j, u j := lt_of_le_of_ne (sum_nonneg fun j _ ↦ hu0 j) fun hzero ↦ by
    have huz := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hu0 j).mp hzero.symm
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0' := hcoord i₀
    simp only [huz _ (mem_univ _), zero_mul, sum_const_zero] at h0'
    linarith
  refine ⟨normalizeWeights u, normalizeWeights_mem_simplex hu0 husum.ne', fun i ↦ ?_⟩
  have hrew : ∑ j, normalizeWeights u j * M j i = (∑ j, u j)⁻¹ * ∑ j, u j * M j i := by
    simp only [normalizeWeights_apply, div_eq_inv_mul, mul_sum, mul_assoc]
  exact hrew ▸ mul_pos (inv_pos.mpr husum) (lt_of_lt_of_le (neg_pos.mpr hz) (hcoord i))

/-- **The halfspace step (variational form).** If `S` is response-satisfiable and every point
`w ∈ S` lies in the closed halfspace `⟪g - π, w - π⟫_ℝ ≤ 0`, then Farkas's lemma gives a mixed
strategy `p ∈ simplex ι` keeping `⟪g - π, mixedPayoff r p q - π⟫_ℝ ≤ 0` against every mixed
`q ∈ simplex κ`. -/
theorem exists_mem_simplex_inner_sub_le_zero_of_forall_inner_le [Nonempty ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ι → κ → E) {S : Set E}
    (hresp : ResponseSatisfiable r S) {g π : E} (hπ : ∀ w ∈ S, ⟪g - π, w - π⟫_ℝ ≤ 0) :
    ∃ p ∈ simplex ι, ∀ q ∈ simplex κ, ⟪g - π, mixedPayoff r p q - π⟫_ℝ ≤ 0 := by
  let M : Matrix κ ι ℝ := fun j i ↦ ⟪g - π, r i j - π⟫_ℝ
  rcases exists_simplex_col_nonpos_or_row_pos M with ⟨p, hp, hcol⟩ | ⟨q₀, hq₀, hrow⟩
  · refine ⟨p, hp, fun q hq ↦ ?_⟩
    obtain ⟨hq0, hq1⟩ := mem_simplex_iff.mp hq
    rw [inner_mixedPayoff_sub_eq_sum r (mem_simplex_iff.mp hp).right hq1, sum_comm]
    refine sum_nonpos fun j _ ↦ ?_
    have hrew : ∑ i, p i * q j * M j i = q j * ∑ i, p i * M j i := by
      simp only [mul_sum, mul_left_comm, mul_assoc]
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (hq0 j) (hcol j)
  · exfalso
    obtain ⟨p₁, hp₁, hmem⟩ := hresp q₀ hq₀
    obtain ⟨hp₁0, hp₁1⟩ := mem_simplex_iff.mp hp₁
    have hle : ⟪g - π, mixedPayoff r p₁ q₀ - π⟫_ℝ ≤ 0 := hπ _ hmem
    rw [inner_mixedPayoff_sub_eq_sum r hp₁1 (mem_simplex_iff.mp hq₀).right] at hle
    have hpos : 0 < ∑ i, ∑ j, p₁ i * q₀ j * M j i := by
      have hrew : ∑ i, ∑ j, p₁ i * q₀ j * M j i = ∑ i, p₁ i * ∑ j, q₀ j * M j i := by
        simp only [mul_sum, mul_assoc]
      rw [hrew]
      have hex : ∃ i ∈ (univ : Finset ι), 0 < p₁ i := by
        by_contra hall
        push Not at hall
        have hz : ∑ i : ι, p₁ i = 0 :=
          sum_eq_zero fun i _ ↦ le_antisymm (hall i (mem_univ i)) (hp₁0 i)
        linarith
      obtain ⟨i₀, hi₀, hpi₀⟩ := hex
      exact sum_pos' (fun i _ ↦ mul_nonneg (hp₁0 i) (hrow i).le)
        ⟨i₀, hi₀, mul_pos hpi₀ (hrow i₀)⟩
    linarith

/-- **The halfspace step.** For a convex response-satisfiable target `S` and a metric projection
`π ∈ S` of `g` onto `S`, there is a mixed strategy `p ∈ simplex ι` with
`⟪g - π, mixedPayoff r p q - π⟫_ℝ ≤ 0` for every mixed `q ∈ simplex κ`. -/
theorem exists_mem_simplex_inner_sub_le_zero [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : ι → κ → E) {S : Set E} (hcv : Convex ℝ S)
    (hresp : ResponseSatisfiable r S) {g π : E} (hπS : π ∈ S)
    (hπ : ‖g - π‖ = Metric.infDist g S) :
    ∃ p ∈ simplex ι, ∀ q ∈ simplex κ, ⟪g - π, mixedPayoff r p q - π⟫_ℝ ≤ 0 := by
  have hinf : ‖g - π‖ = ⨅ w : S, ‖g - w‖ := by
    simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using hπ
  exact exists_mem_simplex_inner_sub_le_zero_of_forall_inner_le r hresp
    ((norm_eq_iInf_iff_real_inner_le_zero hcv hπS).mp hinf)

end HalfspaceStep

/-! ### Quadratic recurrence and Blackwell's approachability theorem -/

section Approachability

/-- A target set `S` is approachable for the vector payoff `r` if the player has a
history-dependent mixed strategy whose time-averaged expected payoff has distance to `S` tending
to `0` against every opponent sequence of mixed strategies. -/
def Approachable {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ι → κ → E) (S : Set E) : Prop :=
  ∃ σ : (t : ℕ) → (Fin t → κ → ℝ) → (ι → ℝ),
    (∀ t h, σ t h ∈ simplex ι) ∧
    ∀ q : ℕ → κ → ℝ, (∀ t, q t ∈ simplex κ) →
      Tendsto (fun T : ℕ ↦ Metric.infDist
        ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (σ t fun s ↦ q s) (q t)) S)
        atTop (𝓝 0)

private theorem norm_smul_sub_add_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g π y : E} {t : ℝ} (ht : 0 ≤ t) (hinner : ⟪g - π, y - π⟫_ℝ ≤ 0) :
    ‖t • (g - π) + (y - π)‖ ^ 2 ≤ t ^ 2 * ‖g - π‖ ^ 2 + ‖y - g‖ ^ 2 := by
  have h1 : ‖t • (g - π) + (y - π)‖ ^ 2 =
      t ^ 2 * ‖g - π‖ ^ 2 + 2 * t * ⟪g - π, y - π⟫_ℝ + ‖y - π‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  have h2 : ‖y - g‖ ^ 2 = ‖y - π‖ ^ 2 - 2 * ⟪g - π, y - π⟫_ℝ + ‖g - π‖ ^ 2 := by
    have hsub : y - g = (y - π) - (g - π) := by abel
    rw [hsub, norm_sub_sq_real, real_inner_comm]
  nlinarith [sq_nonneg ‖g - π‖]

/-- **One-step squared-distance recurrence.** Let `g` be the average of the first `t` vectors
`x 0, ..., x (t - 1)` (with `g = 0` when `t = 0`) and `g'` the average of the first `t + 1`. If
`π ∈ S` attains the distance from `g` to `S` and `x t` satisfies the halfspace condition
`⟪g - π, x t - π⟫_ℝ ≤ 0` with `‖x t - g‖ ≤ D`, then
`((t + 1) * infDist g' S) ^ 2 ≤ (t * infDist g S) ^ 2 + D ^ 2`. -/
theorem sq_mul_infDist_avg_succ_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {x : ℕ → E} {t : ℕ} {π : E} (hπS : π ∈ S)
    (hπ : ‖((t : ℝ)⁻¹ • ∑ s ∈ range t, x s) - π‖ =
      Metric.infDist ((t : ℝ)⁻¹ • ∑ s ∈ range t, x s) S)
    (hinner : ⟪((t : ℝ)⁻¹ • ∑ s ∈ range t, x s) - π, x t - π⟫_ℝ ≤ 0) {D : ℝ}
    (hD : ‖x t - ((t : ℝ)⁻¹ • ∑ s ∈ range t, x s)‖ ≤ D) :
    (((t + 1 : ℕ) : ℝ) *
        Metric.infDist (((t + 1 : ℕ) : ℝ)⁻¹ • ∑ s ∈ range (t + 1), x s) S) ^ 2 ≤
      ((t : ℝ) * Metric.infDist ((t : ℝ)⁻¹ • ∑ s ∈ range t, x s) S) ^ 2 + D ^ 2 := by
  set g := (t : ℝ)⁻¹ • ∑ s ∈ range t, x s
  set g' := ((t + 1 : ℕ) : ℝ)⁻¹ • ∑ s ∈ range (t + 1), x s
  have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  have hg : (t : ℝ) • g = ∑ s ∈ range t, x s := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [g]
    · exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr ht0) _
  have hvec : ((t + 1 : ℕ) : ℝ) • (g' - π) = (t : ℝ) • (g - π) + (x t - π) := by
    have hg' : ((t + 1 : ℕ) : ℝ) • g' = (t : ℝ) • g + x t := by
      simp only [g', smul_inv_smul₀ ht1, sum_range_succ, hg]
    rw [smul_sub, hg', Nat.cast_succ, add_smul, one_smul, smul_sub]
    abel
  have hd' : ((t + 1 : ℕ) : ℝ) * Metric.infDist g' S ≤ ‖((t + 1 : ℕ) : ℝ) • (g' - π)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hπS) (Nat.cast_nonneg _)
  have hsq1 : (((t + 1 : ℕ) : ℝ) * Metric.infDist g' S) ^ 2 ≤
      ‖((t + 1 : ℕ) : ℝ) • (g' - π)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg) hd' 2
  have hsq2 : ‖x t - g‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  calc
    (((t + 1 : ℕ) : ℝ) * Metric.infDist g' S) ^ 2
        ≤ ‖(t : ℝ) • (g - π) + (x t - π)‖ ^ 2 := hvec ▸ hsq1
    _ ≤ (t : ℝ) ^ 2 * ‖g - π‖ ^ 2 + ‖x t - g‖ ^ 2 :=
        norm_smul_sub_add_sub_sq_le (Nat.cast_nonneg t) hinner
    _ ≤ ((t : ℝ) * Metric.infDist g S) ^ 2 + D ^ 2 := by
        rw [hπ, mul_pow]
        linarith

private theorem sq_mul_le_mul_sq_of_succ_le {d : ℕ → ℝ} {D : ℝ} (hd : ∀ T, 0 ≤ d T) (h1 : d 1 ≤ D)
    (hstep : ∀ t, 1 ≤ t → (((t + 1 : ℕ) : ℝ) * d (t + 1)) ^ 2 ≤ ((t : ℝ) * d t) ^ 2 + D ^ 2)
    {T : ℕ} (hT : 1 ≤ T) : ((T : ℝ) * d T) ^ 2 ≤ (T : ℝ) * D ^ 2 := by
  induction T with
  | zero => exact absurd hT (by decide)
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · simpa only [zero_add, Nat.cast_one, one_mul] using pow_le_pow_left₀ (hd 1) h1 2
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
      have h' : (((t + 1 : ℕ) : ℝ) * d (t + 1)) ^ 2 ≤ (t : ℝ) * D ^ 2 + D ^ 2 :=
        (hstep t ht1).trans (by linarith [ih ht1])
      exact h'.trans_eq (by push_cast; ring)

private theorem le_div_sqrt_of_sq_mul_succ_le {d : ℕ → ℝ} {D : ℝ} (hd : ∀ T, 0 ≤ d T)
    (h1 : d 1 ≤ D)
    (hstep : ∀ t, 1 ≤ t → (((t + 1 : ℕ) : ℝ) * d (t + 1)) ^ 2 ≤ ((t : ℝ) * d t) ^ 2 + D ^ 2)
    {T : ℕ} (hT : 1 ≤ T) : d T ≤ D / Real.sqrt T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmul : (T : ℝ) * (d T * Real.sqrt T) ^ 2 ≤ (T : ℝ) * D ^ 2 := by
    have heq : (T : ℝ) * (d T * Real.sqrt T) ^ 2 = ((T : ℝ) * d T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hTpos.le]; ring
    exact heq ▸ sq_mul_le_mul_sq_of_succ_le hd h1 hstep hT
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hTpos)]
  exact (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left hmul hTpos) ((hd 1).trans h1)).right

/-- Cumulative payoff vector and next mixed strategy generated by a feedback rule `step` from a
finite history of opponent plays. -/
private noncomputable def blackwellState {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (p₀ : ι → ℝ) (step : E → ι → ℝ) (r : ι → κ → E) :
    (t : ℕ) → (Fin t → κ → ℝ) → E × (ι → ℝ)
  | 0, _ => (0, p₀)
  | t + 1, h =>
    let prev := blackwellState p₀ step r t (Fin.init h)
    let sum := prev.fst + mixedPayoff r prev.snd (h (Fin.last t))
    (sum, step (((t + 1 : ℕ) : ℝ)⁻¹ • sum))

private theorem blackwellState_snd_mem_simplex {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] {p₀ : ι → ℝ} {step : E → ι → ℝ} (r : ι → κ → E)
    (hp₀ : p₀ ∈ simplex ι) (hstep : ∀ g, step g ∈ simplex ι) :
    ∀ t h, (blackwellState p₀ step r t h).snd ∈ simplex ι
  | 0, _ => hp₀
  | _ + 1, _ => hstep _

private theorem blackwellState_fst_eq_sum {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (p₀ : ι → ℝ) (step : E → ι → ℝ) (r : ι → κ → E)
    (q : ℕ → κ → ℝ) (t : ℕ) :
    (blackwellState p₀ step r t fun s ↦ q s).fst =
      ∑ s ∈ range t, mixedPayoff r (blackwellState p₀ step r s fun u ↦ q u).snd (q s) := by
  induction t with
  | zero => simp [blackwellState]
  | succ t ih => simp only [blackwellState, sum_range_succ, ← ih]; rfl

private theorem blackwellState_snd_succ {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (p₀ : ι → ℝ) (step : E → ι → ℝ) (r : ι → κ → E)
    (q : ℕ → κ → ℝ) (k : ℕ) :
    (blackwellState p₀ step r (k + 1) fun s ↦ q s).snd =
      step (((k + 1 : ℕ) : ℝ)⁻¹ •
        ∑ s ∈ range (k + 1), mixedPayoff r (blackwellState p₀ step r s fun u ↦ q u).snd (q s)) := by
  have hfst := blackwellState_fst_eq_sum p₀ step r q k
  simp only [blackwellState, sum_range_succ, ← hfst]; rfl

private theorem blackwell_approachability_of_isComplete {ι κ E : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ι → κ → E) {S : Set E}
    (hne : S.Nonempty) (hcomp : IsComplete S) (hcv : Convex ℝ S)
    (hresp : ResponseSatisfiable r S) :
    ∃ σ : (t : ℕ) → (Fin t → κ → ℝ) → (ι → ℝ),
      (∀ t h, σ t h ∈ simplex ι) ∧
      ∀ q : ℕ → κ → ℝ, (∀ t, q t ∈ simplex κ) → ∀ T : ℕ, 1 ≤ T →
        Metric.infDist ((T : ℝ)⁻¹ • ∑ t ∈ range T,
            mixedPayoff r (σ t fun s ↦ q s) (q t)) S ≤
          Metric.diam (Set.range (Function.uncurry r)) / Real.sqrt T := by
  have hex : ∀ g : E, ∃ π ∈ S, ‖g - π‖ = Metric.infDist g S := fun g ↦ by
    obtain ⟨π, hπS, hπ⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp hcv g
    exact ⟨π, hπS, by simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using hπ⟩
  choose proj hprojS hprojDist using hex
  have hhalf : ∀ g : E, ∃ p ∈ simplex ι, ∀ q ∈ simplex κ,
      ⟪g - proj g, mixedPayoff r p q - proj g⟫_ℝ ≤ 0 := fun g ↦
    exists_mem_simplex_inner_sub_le_zero r hcv hresp (hprojS g) (hprojDist g)
  choose step hstepMem hstepInner using hhalf
  obtain ⟨p₀, hp₀⟩ := simplex_nonempty ι
  let σ : (t : ℕ) → (Fin t → κ → ℝ) → (ι → ℝ) := fun t h ↦ (blackwellState p₀ step r t h).snd
  refine ⟨σ, blackwellState_snd_mem_simplex r hp₀ hstepMem, fun q hq T hT ↦ ?_⟩
  let x : ℕ → E := fun t ↦ mixedPayoff r (σ t fun s ↦ q s) (q t)
  have hx : ∀ t, x t ∈ convexHull ℝ (Set.range (Function.uncurry r)) := fun t ↦
    mixedPayoff_mem_convexHull r (blackwellState_snd_mem_simplex r hp₀ hstepMem t _) (hq t)
  refine le_div_sqrt_of_sq_mul_succ_le (d := fun n ↦ Metric.infDist
      ((n : ℝ)⁻¹ • ∑ s ∈ range n, x s) S) (fun _ ↦ Metric.infDist_nonneg) ?_ (fun t ht ↦ ?_) hT
  · simpa [x] using infDist_mixedPayoff_le_diam r hresp
      (blackwellState_snd_mem_simplex r hp₀ hstepMem 0 _) (hq 0)
  · set g := (t : ℝ)⁻¹ • ∑ s ∈ range t, x s
    have hσt : σ t (fun s ↦ q s) = step g := by
      cases t with
      | zero => exact absurd ht (by decide)
      | succ k => exact blackwellState_snd_succ p₀ step r q k
    have hinner : ⟪g - proj g, x t - proj g⟫_ℝ ≤ 0 := by
      simpa only [x, hσt] using hstepInner g (q t) (hq t)
    have hg : g ∈ convexHull ℝ (Set.range (Function.uncurry r)) :=
      (convex_convexHull ℝ _).inv_smul_sum_range_mem (Nat.one_le_iff_ne_zero.mp ht) fun s _ ↦ hx s
    exact sq_mul_infDist_avg_succ_le (hprojS g) (hprojDist g) hinner
      (norm_sub_le_diam_of_mem_convexHull_range r (hx t) hg)

/-- **Blackwell's approachability theorem** with explicit rate `D / √T`. For any convex
response-satisfiable target `S` in a real inner product space, there is a history-dependent mixed
strategy whose time-averaged expected payoff after every `T ≥ 1` rounds lies within `D / √T` of
`S` against every opponent sequence, where `D` is the diameter of the pure payoff set. -/
theorem blackwell_approachability {ι κ E : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ι → κ → E) {S : Set E}
    (hcv : Convex ℝ S) (hresp : ResponseSatisfiable r S) :
    ∃ σ : (t : ℕ) → (Fin t → κ → ℝ) → (ι → ℝ),
      (∀ t h, σ t h ∈ simplex ι) ∧
      ∀ q : ℕ → κ → ℝ, (∀ t, q t ∈ simplex κ) → ∀ T : ℕ, 1 ≤ T →
        Metric.infDist ((T : ℝ)⁻¹ • ∑ t ∈ range T,
            mixedPayoff r (σ t fun s ↦ q s) (q t)) S ≤
          Metric.diam (Set.range (Function.uncurry r)) / Real.sqrt T := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · obtain ⟨p₀, hp₀⟩ := simplex_nonempty ι
    exact ⟨fun _ _ ↦ p₀, fun _ _ ↦ hp₀,
      fun q hq _ _ ↦ absurd (nonempty_of_mem_simplex (hq 0)) (not_nonempty_iff.mpr hκ)⟩
  let K : Set E := closure S ∩ convexHull ℝ (Set.range (Function.uncurry r))
  have hKresp : ResponseSatisfiable r K := fun q hq ↦
    let ⟨p, hp, hmem⟩ := hresp q hq
    ⟨p, hp, subset_closure hmem, mixedPayoff_mem_convexHull r hp hq⟩
  obtain ⟨q₀, hq₀⟩ := simplex_nonempty κ
  obtain ⟨p₀, _, hmem₀⟩ := hKresp q₀ hq₀
  have hKne : K.Nonempty := ⟨_, hmem₀⟩
  have hKcomp : IsComplete K :=
    (((Set.finite_range _).isCompact_convexHull ℝ).inter_left isClosed_closure).isComplete
  have hKcv : Convex ℝ K := hcv.closure.inter (convex_convexHull ℝ _)
  obtain ⟨σ, hσ, hbound⟩ := blackwell_approachability_of_isComplete r hKne hKcomp hKcv hKresp
  refine ⟨σ, hσ, fun q hq T hT ↦ ?_⟩
  calc
    Metric.infDist ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (σ t fun s ↦ q s) (q t)) S
        = Metric.infDist _ (closure S) := (Metric.infDist_closure).symm
    _ ≤ Metric.infDist _ K := Metric.infDist_le_infDist_of_subset Set.inter_subset_left hKne
    _ ≤ Metric.diam (Set.range (Function.uncurry r)) / Real.sqrt T := hbound q hq T hT

/-- Any sequence whose distance to `S` is `O(1 / √T)` for `T ≥ 1` has distance to `S` tending
to `0`. -/
theorem tendsto_infDist_of_le_div_sqrt {E : Type*} [PseudoMetricSpace E] {f : ℕ → E} {S : Set E}
    {C : ℝ} (h : ∀ T : ℕ, 1 ≤ T → Metric.infDist (f T) S ≤ C / Real.sqrt T) :
    Tendsto (fun T : ℕ ↦ Metric.infDist (f T) S) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil ((max C 0 / ε) ^ 2) + 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (Nat.le_add_left 1 _) hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hsq : (max C 0 / ε) ^ 2 < T :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hT)
  have hsqrt : max C 0 / ε < Real.sqrt T := by
    rw [← Real.sqrt_sq (div_nonneg (le_max_right C 0) hε.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hltε : C / Real.sqrt T < ε :=
    (div_le_div_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)).trans_lt
      ((div_lt_iff₀ (Real.sqrt_pos.mpr hTpos)).mpr
        (((div_lt_iff₀ hε).mp hsqrt).trans_eq (mul_comm _ _)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (h T hT1).trans_lt hltε

/-- Asymptotic form of Blackwell's approachability theorem: every convex response-satisfiable
target set in a real inner product space is approachable. -/
theorem approachable_of_responseSatisfiable {ι κ E : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ι → κ → E) {S : Set E}
    (hcv : Convex ℝ S) (hresp : ResponseSatisfiable r S) : Approachable r S := by
  obtain ⟨σ, hσ, hbound⟩ := blackwell_approachability r hcv hresp
  exact ⟨σ, hσ, fun q hq ↦ tendsto_infDist_of_le_div_sqrt (hbound q hq)⟩

/-- If a convex target `S` contains every pure payoff, then `S` is approachable (in fact every
strategy achieves distance `0` at every round `T ≥ 1`). -/
theorem approachable_of_range_subset {ι κ E : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (r : ι → κ → E) {S : Set E}
    (hcv : Convex ℝ S) (hsub : Set.range (Function.uncurry r) ⊆ S) : Approachable r S := by
  obtain ⟨p₀, hp₀⟩ := simplex_nonempty ι
  refine ⟨fun _ _ ↦ p₀, fun _ _ ↦ hp₀, fun q hq ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (infDist_avg_eq_zero_of_range_subset r hcv hsub (fun _ ↦ hp₀) hq hT).symm

end Approachability

/-! ### Blackwell's converse and characterization -/

section Converse

/-- **Converse of Blackwell's approachability theorem.** Let `S` be a nonempty closed subset of a
real seminormed space (not necessarily convex). If `S` is not response-satisfiable for `r`, then
there exist a fixed mixed strategy `q₀ ∈ simplex κ` and a margin `δ > 0` such that every
time-averaged expected payoff against `q₀` stays at distance at least `δ` from `S`. -/
theorem blackwell_converse {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ι → κ → E) {S : Set E} (hne : S.Nonempty) (hcl : IsClosed S)
    (hresp : ¬ ResponseSatisfiable r S) :
    ∃ q₀ ∈ simplex κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → ι → ℝ, (∀ t, p t ∈ simplex ι) → ∀ T : ℕ, 1 ≤ T →
        δ ≤ Metric.infDist ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) q₀) S := by
  unfold ResponseSatisfiable at hresp; push Not at hresp
  obtain ⟨q₀, hq₀, hdisj⟩ := hresp
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨q₀, hq₀, 1, one_pos,
      fun p hp _ _ ↦ absurd (nonempty_of_mem_simplex (hp 0)) (not_nonempty_iff.mpr hι)⟩
  have hcont : Continuous fun p ↦ mixedPayoff r p q₀ :=
    (continuous_mixedPayoff r).comp (continuous_id.prodMk continuous_const)
  obtain ⟨_, ⟨p₀, hp₀, rfl⟩, hmin⟩ := ((isCompact_simplex ι).image hcont).exists_isMinOn
    ((simplex_nonempty ι).image _) (Metric.continuous_infDist_pt S).continuousOn
  refine ⟨q₀, hq₀, Metric.infDist (mixedPayoff r p₀ q₀) S,
    (hcl.notMem_iff_infDist_pos hne).mp (hdisj p₀ hp₀), fun p hp T hT ↦ ?_⟩
  have hpbar : (T : ℝ)⁻¹ • ∑ t ∈ range T, p t ∈ simplex ι :=
    (convex_simplex ι).inv_smul_sum_range_mem (Nat.one_le_iff_ne_zero.mp hT) fun t _ ↦ hp t
  have havg : (T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) q₀ =
      mixedPayoff r ((T : ℝ)⁻¹ • ∑ t ∈ range T, p t) q₀ := by
    simp only [mixedPayoff_smul_left, mixedPayoff_sum_left]
  exact havg ▸ hmin ⟨_, hpbar, rfl⟩

/-- A nonempty closed set that is not response-satisfiable is not approachable. -/
theorem not_approachable_of_not_responseSatisfiable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (r : ι → κ → E) {S : Set E}
    (hne : S.Nonempty) (hcl : IsClosed S) (hresp : ¬ ResponseSatisfiable r S) :
    ¬ Approachable r S := by
  intro ⟨σ, hσ, hlim⟩
  obtain ⟨q₀, hq₀, δ, hδ, hdist⟩ := blackwell_converse r hne hcl hresp
  have hge : ∀ᶠ T : ℕ in atTop, δ ≤ Metric.infDist
      ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (σ t fun _ ↦ q₀) q₀) S := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact hdist (fun t ↦ σ t fun _ ↦ q₀) (fun t ↦ hσ t _) T hT
  have hle : δ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hlim (fun _ ↦ q₀) fun _ ↦ hq₀) hge
  linarith

/-- **Blackwell's approachability equivalence.** A nonempty closed convex subset of a real inner
product space is approachable if and only if it is response-satisfiable. -/
theorem approachable_iff_responseSatisfiable {ι κ E : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ι → κ → E) {S : Set E}
    (hne : S.Nonempty) (hcl : IsClosed S) (hcv : Convex ℝ S) :
    Approachable r S ↔ ResponseSatisfiable r S :=
  ⟨fun h ↦ by_contra fun hn ↦ not_approachable_of_not_responseSatisfiable r hne hcl hn h,
    approachable_of_responseSatisfiable r hcv⟩

end Converse

/-! ### Concrete checks and sharpness examples -/

section Examples

/-- Check: in `E = ℝ` with `S = (-∞, 0]` and payoff column `[1, -1]`, response-satisfiability
holds via `p = (0, 1)`, hence `S` is approachable. -/
example :
    let r : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
    ResponseSatisfiable r (Set.Iic 0) ∧ Approachable r (Set.Iic 0) := by
  intro r
  have hresp : ResponseSatisfiable r (Set.Iic 0) := by
    intro q hq
    refine ⟨Pi.single 1 1, single_mem_simplex 1, ?_⟩
    have hq1 : q 0 = 1 := by simpa using (mem_simplex_iff.mp hq).right
    simp [r, hq1]
  exact ⟨hresp, approachable_of_responseSatisfiable r (convex_Iic 0) hresp⟩

/-- Check: in `E = ℝ` with `S = (-∞, 0]` and payoff column `[1, 1]`, response-satisfiability fails
and the converse holds with explicit margin `δ = 1`. -/
example :
    let r : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    ¬ ResponseSatisfiable r (Set.Iic 0) ∧
      ∀ p : ℕ → Fin 2 → ℝ, (∀ t, p t ∈ simplex (Fin 2)) → ∀ T : ℕ, 1 ≤ T →
        (1 : ℝ) ≤ Metric.infDist
          ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) (Pi.single 0 1)) (Set.Iic 0) := by
  intro r
  have heval (p : Fin 2 → ℝ) (q : Fin 1 → ℝ) (hp : p ∈ simplex (Fin 2))
      (hq : q ∈ simplex (Fin 1)) : mixedPayoff r p q = 1 := by
    simp only [mixedPayoff_def, r, smul_eq_mul, mul_one, ← mul_sum, (mem_simplex_iff.mp hq).right,
      (mem_simplex_iff.mp hp).right]
  refine ⟨fun h ↦ ?_, fun p hp T hT ↦ ?_⟩
  · obtain ⟨p, hp, hmem⟩ := h (Pi.single 0 1) (single_mem_simplex 0)
    rw [heval p _ hp (single_mem_simplex 0)] at hmem
    norm_num at hmem
  · have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT)
    have havg : (T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) (Pi.single 0 1) = 1 := by
      simp only [heval _ _ (hp _) (single_mem_simplex 0), sum_const, card_range, nsmul_eq_mul,
        mul_one, smul_eq_mul, inv_mul_cancel₀ hT0]
    rw [havg, Metric.le_infDist ⟨(0 : ℝ), le_rfl⟩]
    intro y hy
    rw [Real.dist_eq, abs_of_nonneg (by linarith [Set.mem_Iic.mp hy])]
    linarith [Set.mem_Iic.mp hy]

/-- Sharpness of `S.Nonempty` in `blackwell_converse`: for `S = ∅`, response-satisfiability fails
yet `Metric.infDist x ∅ = 0` for every `x`, so no positive margin `δ` exists. -/
example :
    let r : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    IsClosed (∅ : Set ℝ) ∧ ¬ ResponseSatisfiable r ∅ ∧
      ¬ ∃ q₀ ∈ simplex (Fin 1), ∃ δ : ℝ, 0 < δ ∧
        ∀ p : ℕ → Fin 1 → ℝ, (∀ t, p t ∈ simplex (Fin 1)) → ∀ T : ℕ, 1 ≤ T →
          δ ≤ Metric.infDist ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) q₀) ∅ := by
  refine ⟨isClosed_empty, fun h ↦ let ⟨_, _, hmem⟩ := h _ (single_mem_simplex 0); hmem, ?_⟩
  rintro ⟨_, _, δ, hδ, hbound⟩
  have := hbound (fun _ ↦ Pi.single 0 1) (fun _ ↦ single_mem_simplex 0) 1 le_rfl
  rw [Metric.infDist_empty] at this; linarith

/-- Sharpness of `IsClosed S` in `blackwell_converse`: for `S = (0, 1)` and constant payoff `0`,
`S` is nonempty and not response-satisfiable, yet `Metric.infDist 0 (0, 1) = 0`. -/
example :
    let r : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    (Set.Ioo (0 : ℝ) 1).Nonempty ∧ ¬ ResponseSatisfiable r (Set.Ioo 0 1) ∧
      ¬ ∃ q₀ ∈ simplex (Fin 1), ∃ δ : ℝ, 0 < δ ∧
        ∀ p : ℕ → Fin 1 → ℝ, (∀ t, p t ∈ simplex (Fin 1)) → ∀ T : ℕ, 1 ≤ T →
          δ ≤ Metric.infDist
            ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff r (p t) q₀) (Set.Ioo 0 1) := by
  refine ⟨⟨1 / 2, by norm_num⟩, fun h ↦ ?_, ?_⟩
  · obtain ⟨_, _, hmem⟩ := h _ (single_mem_simplex 0); simp [mixedPayoff_def] at hmem
  · rintro ⟨_, _, δ, hδ, hbound⟩
    have h0 := hbound (fun _ ↦ Pi.single 0 1) (fun _ ↦ single_mem_simplex 0) 1 le_rfl
    have hinf : Metric.infDist (0 : ℝ) (Set.Ioo 0 1) = 0 := by
      rw [← Metric.infDist_closure, closure_Ioo (zero_ne_one' ℝ)]
      exact Metric.infDist_zero_of_mem (by norm_num)
    simp only [mixedPayoff_def, smul_zero, sum_const_zero, hinf] at h0; linarith

/-- Sharpness of `Convex ℝ S` in `exists_mem_simplex_inner_sub_le_zero`: for the non-convex set
`S = {0, 2}` and `g = 1 / 2`, `π = 0 ∈ S` attains `Metric.infDist g S`, yet every mixed payoff `2`
gives `⟪g - π, 2 - π⟫_ℝ = 1 > 0`. -/
example :
    let r : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
    let S : Set ℝ := {0, 2}
    ResponseSatisfiable r S ∧ (0 : ℝ) ∈ S ∧
      ‖(1 / 2 : ℝ) - 0‖ = Metric.infDist (1 / 2 : ℝ) S ∧
      ¬ ∃ p ∈ simplex (Fin 1), ∀ q ∈ simplex (Fin 1),
        ⟪(1 / 2 : ℝ) - 0, mixedPayoff r p q - 0⟫_ℝ ≤ 0 := by
  intro r S
  refine ⟨fun q hq ↦ ⟨Pi.single 0 1, single_mem_simplex 0, ?_⟩, Set.mem_insert 0 _, ?_, ?_⟩
  · have hq1 : q 0 = 1 := by simpa using (mem_simplex_iff.mp hq).right
    simp [r, S, hq1]
  · refine le_antisymm ?_ ?_
    · rw [Metric.le_infDist ⟨0, Set.mem_insert 0 _⟩]
      rintro y (rfl | rfl)
      · simp
      · simp only [Real.dist_eq]; norm_num
    · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := (1 / 2 : ℝ))
        (Set.mem_insert 0 {2})
  · rintro ⟨p, hp, hle⟩
    have hp1 : p 0 = 1 := by simpa using (mem_simplex_iff.mp hp).right
    have := hle (Pi.single 0 1) (single_mem_simplex 0)
    simp only [r, mixedPayoff_single_right, Fin.sum_univ_one, hp1, one_smul, sub_zero,
      RCLike.inner_apply, conj_trivial] at this
    norm_num at this

private def nonconvexPayoff : Fin 2 → Fin 2 → ℝ
  | 0, 0 => -1
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 4

private theorem nonconvexPayoff_eval {p q : Fin 2 → ℝ} (hp : p ∈ simplex (Fin 2))
    (hq : q ∈ simplex (Fin 2)) : mixedPayoff nonconvexPayoff p q = 1 - 2 * q 0 + 3 * p 1 := by
  have hp1 : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using (mem_simplex_iff.mp hp).right
  have hq1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using (mem_simplex_iff.mp hq).right
  have hp0 : p 0 = 1 - p 1 := by linarith
  have hq1' : q 1 = 1 - q 0 := by linarith
  simp only [mixedPayoff_def, Fin.sum_univ_two, nonconvexPayoff, smul_eq_mul, hp0, hq1']
  ring

private noncomputable def nonconvexOpponent (σ : (t : ℕ) → (Fin t → Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    (t : ℕ) → ℝ × (Fin t → Fin 2 → ℝ)
  | 0 => (0, Fin.elim0)
  | t + 1 =>
    let prev := nonconvexOpponent σ t
    let qNext : Fin 2 → ℝ := if prev.fst ≤ (3 / 2 : ℝ) * t then Pi.single 1 1 else Pi.single 0 1
    (prev.fst + mixedPayoff nonconvexPayoff (σ t prev.snd) qNext, Fin.snoc prev.snd qNext)

private theorem nonconvexOpponent_bounds (σ : (t : ℕ) → (Fin t → Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hσ : ∀ t h, σ t h ∈ simplex (Fin 2)) (t : ℕ) :
    let q : ℕ → Fin 2 → ℝ := fun s ↦
      if (nonconvexOpponent σ s).fst ≤ (3 / 2 : ℝ) * s then Pi.single 1 1 else Pi.single 0 1
    (nonconvexOpponent σ t).snd = (fun s : Fin t ↦ q s) ∧
    (nonconvexOpponent σ t).fst =
      ∑ s ∈ range t, mixedPayoff nonconvexPayoff (σ s fun u ↦ q u) (q s) ∧
    ((t : ℝ) - 5 / 2 ≤ (nonconvexOpponent σ t).fst ∧
      (nonconvexOpponent σ t).fst ≤ 2 * (t : ℝ) + 5 / 2) := by
  intro q
  induction t with
  | zero =>
    exact ⟨funext fun s ↦ s.elim0, by simp [nonconvexOpponent], by norm_num [nonconvexOpponent]⟩
  | succ t ih =>
    obtain ⟨hsnd, hfst, hlo, hhi⟩ := ih
    have hsnoc : Fin.snoc (nonconvexOpponent σ t).snd (q t) = fun s : Fin (t + 1) ↦ q s :=
      funext fun s ↦ Fin.lastCases (by simp) (fun i ↦ by simp [Fin.snoc_castSucc, hsnd]) s
    have hp := hσ t (nonconvexOpponent σ t).snd
    have hp0 : 0 ≤ (σ t (nonconvexOpponent σ t).snd) 1 := (mem_simplex_iff.mp hp).left 1
    have hp1 : (σ t (nonconvexOpponent σ t).snd) 1 ≤ 1 := by
      have hsum : (σ t (nonconvexOpponent σ t).snd) 0 + (σ t (nonconvexOpponent σ t).snd) 1 = 1 :=
        by simpa [Fin.sum_univ_two] using (mem_simplex_iff.mp hp).right
      linarith [(mem_simplex_iff.mp hp).left 0]
    refine ⟨hsnoc, by simp only [nonconvexOpponent, sum_range_succ, ← hfst, hsnd, q], ?_⟩
    dsimp only [nonconvexOpponent]
    split_ifs with hcond
    · have hval := nonconvexPayoff_eval hp (single_mem_simplex (1 : Fin 2))
      simp only [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hval
      push_cast; constructor <;> linarith
    · have hval := nonconvexPayoff_eval hp (single_mem_simplex (0 : Fin 2))
      simp only [Pi.single_eq_same] at hval
      push_cast; constructor <;> linarith

private theorem nonconvexPayoff_responseSatisfiable :
    ResponseSatisfiable nonconvexPayoff ({0, 3} : Set ℝ) := by
  intro q hq
  have hq0 : 0 ≤ q 0 := (mem_simplex_iff.mp hq).left 0
  have hq1 : q 0 ≤ 1 := by
    have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using (mem_simplex_iff.mp hq).right
    linarith [(mem_simplex_iff.mp hq).left 1]
  let p1 : ℝ := if q 0 ≤ 1 / 2 then (2 + 2 * q 0) / 3 else (2 * q 0 - 1) / 3
  let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 - p1 else p1
  have hp1_bounds : 0 ≤ p1 ∧ p1 ≤ 1 := by
    dsimp only [p1]; split_ifs <;> constructor <;> linarith
  have hp : p ∈ simplex (Fin 2) := mem_simplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [p] <;> linarith [hp1_bounds.left, hp1_bounds.right],
      by simp [Fin.sum_univ_two, p]⟩
  refine ⟨p, hp, ?_⟩
  rw [nonconvexPayoff_eval hp hq]
  simp only [p, (by decide : (1 : Fin 2) ≠ 0), ite_false, p1]
  split_ifs
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by ring))
  · exact Set.mem_insert_iff.mpr (Or.inl (by ring))

/-- Sharpness of `Convex ℝ S` in `blackwell_approachability` and
`approachable_iff_responseSatisfiable`: the two-point set `{0, 3} ⊆ ℝ` is nonempty, closed, and
response-satisfiable for `nonconvexPayoff`, yet not approachable. -/
example :
    let S : Set ℝ := {0, 3}
    S.Nonempty ∧ IsClosed S ∧ ResponseSatisfiable nonconvexPayoff S ∧
      ¬ Approachable nonconvexPayoff S := by
  intro S
  refine ⟨⟨0, Set.mem_insert 0 _⟩, (Set.toFinite S).isClosed,
    nonconvexPayoff_responseSatisfiable, fun ⟨σ, hσ, hlim⟩ ↦ ?_⟩
  let q : ℕ → Fin 2 → ℝ := fun s ↦
    if (nonconvexOpponent σ s).fst ≤ (3 / 2 : ℝ) * s then Pi.single 1 1 else Pi.single 0 1
  have hq : ∀ s, q s ∈ simplex (Fin 2) := fun s ↦ by
    dsimp only [q]; split_ifs <;> exact single_mem_simplex _
  have hge : ∀ᶠ T : ℕ in atTop, (1 / 2 : ℝ) ≤ Metric.infDist
      ((T : ℝ)⁻¹ • ∑ t ∈ range T, mixedPayoff nonconvexPayoff (σ t fun u ↦ q u) (q t)) S := by
    filter_upwards [eventually_ge_atTop 5] with T hT
    obtain ⟨_, hfst, hlo, hhi⟩ := nonconvexOpponent_bounds σ hσ T
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hT5 : (5 : ℝ) ≤ T := by exact_mod_cast hT
    rw [← hfst, Metric.le_infDist ⟨0, Set.mem_insert 0 _⟩]
    rintro y (rfl | rfl)
    · rw [Real.dist_eq, sub_zero, smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity)
        (by linarith)), inv_mul_eq_div, le_div_iff₀ hTpos]; linarith
    · rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hTpos).mpr (by linarith)))]
      linarith [(div_le_iff₀ hTpos).mpr (by linarith : (nonconvexOpponent σ T).fst ≤ 5 / 2 * T)]
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds (hlim q hq) hge]

/-- Check: in `EuclideanSpace ℝ ι`, the metric projection of `g` onto the nonpositive orthant
`{x | ∀ a, x a ≤ 0}` is coordinatewise `min (g a) 0`, with residual `(g - π) a = max (g a) 0`. -/
example {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ ι) :
    let S : Set (EuclideanSpace ℝ ι) := {x | ∀ a, x a ≤ 0}
    let π : EuclideanSpace ℝ ι := WithLp.toLp 2 fun a ↦ min (g a) 0
    π ∈ S ∧ (∀ a, (g - π) a = max (g a) 0) ∧ ‖g - π‖ = Metric.infDist g S := by
  intro S π
  have hcv : Convex ℝ S := fun x hx y hy a b ha hb _ c ↦
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx c)) (mul_nonpos_of_nonneg_of_nonpos hb (hy c))
  have hπS : π ∈ S := fun a ↦ min_le_right (g a) 0
  have hdiff : ∀ a, (g - π) a = max (g a) 0 := fun a ↦ by
    change g a - min (g a) 0 = max (g a) 0
    rcases le_total (g a) 0 with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]
  refine ⟨hπS, hdiff, ?_⟩
  rw [Metric.infDist_eq_iInf]; simp only [dist_eq_norm]
  rw [norm_eq_iInf_iff_real_inner_le_zero hcv hπS]
  intro w hw
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
  refine sum_nonpos fun a _ ↦ ?_
  change (w a - min (g a) 0) * (g a - min (g a) 0) ≤ 0
  rcases le_total (g a) 0 with h | h
  · simp [min_eq_left h]
  · rw [min_eq_right h, sub_zero, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg (hw a) h

end Examples

end TauCeti
