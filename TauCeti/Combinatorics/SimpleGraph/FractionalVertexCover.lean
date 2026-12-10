/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Fractional vertex covers: half-integrality and persistency

A *fractional vertex cover* of a simple graph `G` is a function `x : V → ℝ` that is nonnegative
at every vertex and satisfies `1 ≤ x u + x v` along every edge `uv`. These functions form the
convex set `G.fractionalVertexCovers`, the feasible region of the linear programming relaxation
of the minimum weight vertex cover problem. The indicator function of a set of vertices lies in
it exactly when the set is a vertex cover.

The extreme points of this set take only the values `0`, `1/2` and `1` (Nemhauser and Trotter).
No finiteness of the graph is needed.

For a finite graph and nonnegative vertex weights, the least weight of a fractional vertex cover
is attained at one with values in `{0, 1/2, 1}`. Such a minimizer `x` is a lower bound for the
weight of every vertex cover, and *persistency* (Nemhauser and Trotter) says how it guides the
search for an optimal one: some vertex cover of least weight contains every vertex with
`1/2 < x v` and no vertex with `x v < 1/2`. This holds for every minimizer, extreme or not.

## Main definitions

* `SimpleGraph.fractionalVertexCovers G`: the fractional vertex covers of `G`.

## Main statements

* `SimpleGraph.indicator_one_mem_fractionalVertexCovers_iff`: the indicator function of a set of
  vertices is a fractional vertex cover if and only if the set is a vertex cover.
* `SimpleGraph.eq_zero_or_half_or_one_of_mem_extremePoints`: half-integrality of the extreme
  points.
* `SimpleGraph.exists_half_integral_minimizer`: for a finite graph and nonnegative weights, a
  fractional vertex cover of least weight with values in `{0, 1/2, 1}` exists.
* `SimpleGraph.exists_isVertexCover_between`: persistency.

## Implementation notes

For half-integrality on an infinite graph there need not be a uniform step by which every value
strictly between `0` and `1/2`, or between `1/2` and `1`, can be moved. Instead each value `t` is
moved by its distance `δ(t)` to the set `{0, 1/2, 1}`, upwards for `t > 1/2` and downwards for
`t < 1/2`; both the result and its reflection through `x` are fractional vertex covers. An edge
with ends on both sides of `1/2` stays covered because `δ` is `1`-Lipschitz and
`δ(1 - t) = δ(t)`.

## References

* G. L. Nemhauser and L. E. Trotter, Jr., *Vertex packings: structural properties and
  algorithms*, Math. Programming 8 (1975), 232–248.
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Exercise 1.5(a),
  p. 32 (half-integrality for finite graphs).
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The fractional vertex covers of `G`: the nonnegative real functions on the vertices whose
values at the two ends of every edge sum to at least `1`. -/
def fractionalVertexCovers : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v}

variable {G} {x : V → ℝ}

@[simp]
theorem mem_fractionalVertexCovers :
    x ∈ G.fractionalVertexCovers ↔ (∀ v, 0 ≤ x v) ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v :=
  Iff.rfl

/-- Without edges, the fractional vertex covers are the nonnegative functions. -/
@[simp]
theorem fractionalVertexCovers_bot :
    (⊥ : SimpleGraph V).fractionalVertexCovers = Ici 0 := by
  ext x
  simp [mem_fractionalVertexCovers, Pi.le_def]

variable (G) in
theorem convex_fractionalVertexCovers : Convex ℝ G.fractionalVertexCovers := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
  · have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2 huv) ha)
      (mul_le_mul_of_nonneg_left (hy.2 huv) hb)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

variable (G) in
theorem isClosed_fractionalVertexCovers : IsClosed G.fractionalVertexCovers := by
  have h : G.fractionalVertexCovers =
      (⋂ v, {x : V → ℝ | 0 ≤ x v}) ∩ ⋂ u, ⋂ v, ⋂ (_ : G.Adj u v), {x | 1 ≤ x u + x v} := by
    ext x
    simp [mem_fractionalVertexCovers]
  rw [h]
  exact (isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter <|
    isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((continuous_apply u).add (continuous_apply v))

/-- The indicator function of a set of vertices is a fractional vertex cover if and only if the
set is a vertex cover. So a bound against all fractional vertex covers is a bound against all
vertex covers. -/
theorem indicator_one_mem_fractionalVertexCovers_iff {C : Set V} :
    C.indicator 1 ∈ G.fractionalVertexCovers ↔ G.IsVertexCover C := by
  classical
  simp only [mem_fractionalVertexCovers, indicator_apply, Pi.one_apply]
  refine ⟨fun h u v huv ↦ ?_, fun h ↦ ⟨fun v ↦ by split_ifs <;> norm_num, fun u v huv ↦ ?_⟩⟩
  · by_contra hC
    rw [not_or] at hC
    have := h.2 huv
    simp only [hC.1, hC.2, ite_false] at this
    norm_num at this
  · rcases h huv with hu | hv <;> split_ifs <;> norm_num

/-- Lowering every value above `1` to `1` keeps a fractional vertex cover. -/
theorem inf_one_mem_fractionalVertexCovers (hx : x ∈ G.fractionalVertexCovers) :
    x ⊓ 1 ∈ G.fractionalVertexCovers := by
  refine ⟨fun v ↦ le_min (hx.1 v) zero_le_one, fun u v huv ↦ ?_⟩
  have h := hx.2 huv
  have hu := hx.1 u
  have hv := hx.1 v
  simp only [Pi.inf_apply, Pi.one_apply]
  rcases le_total (x u) 1 with hu1 | hu1 <;> rcases le_total (x v) 1 with hv1 | hv1 <;>
    simp only [min_eq_left, min_eq_right, hu1, hv1] <;> linarith

/-! ### The perturbation -/

/-- The distance from `t` to the set `{0, 1/2, 1}`. -/
private noncomputable def defect (t : ℝ) : ℝ :=
  min |t| (min |t - 1 / 2| |t - 1|)

private theorem defect_le_abs (t : ℝ) : defect t ≤ |t| :=
  min_le_left _ _

private theorem defect_le_abs_sub_half (t : ℝ) : defect t ≤ |t - 1 / 2| :=
  (min_le_right _ _).trans (min_le_left _ _)

private theorem defect_le_abs_sub_one (t : ℝ) : defect t ≤ |t - 1| :=
  (min_le_right _ _).trans (min_le_right _ _)

private theorem defect_one_sub (t : ℝ) : defect (1 - t) = defect t := by
  have h₁ : |1 - t| = |t - 1| := abs_sub_comm _ _
  have h₂ : |1 - t - 1 / 2| = |t - 1 / 2| := by
    rw [abs_sub_comm]
    ring_nf
  have h₃ : |1 - t - 1| = |t| := by
    rw [sub_sub_cancel_left, abs_neg]
  simp only [defect, h₁, h₂, h₃]
  ac_rfl

private theorem abs_defect_sub_defect_le (a b : ℝ) : |defect a - defect b| ≤ |a - b| := by
  have h (c : ℝ) : |(|a - c| - |b - c|)| ≤ |a - b| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h 0) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h _) (h _))

private theorem defect_eq_zero_iff {t : ℝ} : defect t = 0 ↔ t = 0 ∨ t = 1 / 2 ∨ t = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases min_choice |t| (min |t - 1 / 2| |t - 1|) with h' | h' <;> rw [defect, h'] at h
    · exact .inl (abs_eq_zero.1 h)
    · rcases min_choice |t - 1 / 2| |t - 1| with h'' | h'' <;> rw [h''] at h
      · exact .inr (.inl (sub_eq_zero.1 (abs_eq_zero.1 h)))
      · exact .inr (.inr (sub_eq_zero.1 (abs_eq_zero.1 h)))
  · rintro (rfl | rfl | rfl) <;> norm_num [defect]

private theorem defect_nonneg (t : ℝ) : 0 ≤ defect t :=
  le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))

/-- The signed move of a value `t`: by `defect t` upwards when `1/2 < t`, downwards otherwise. -/
private noncomputable def shift (t : ℝ) : ℝ :=
  if 1 / 2 < t then defect t else -defect t

private theorem abs_mul_shift_le {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) : |s * shift t| ≤ defect t := by
  have : |shift t| = defect t := by
    unfold shift
    split_ifs <;> simp [abs_of_nonneg (defect_nonneg t)]
  rw [abs_mul, this]
  exact mul_le_of_le_one_left (defect_nonneg t) hs

private theorem add_mul_shift_nonneg {s : ℝ} (hs : |s| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t + s * shift t := by
  have h₁ := abs_mul_shift_le hs t
  have h₂ := defect_le_abs t
  rw [abs_of_nonneg ht] at h₂
  linarith [neg_abs_le (s * shift t)]

private theorem add_mul_shift_le_one {s : ℝ} (hs : |s| ≤ 1) {t : ℝ} (ht : t ≤ 1) :
    t + s * shift t ≤ 1 := by
  have h₁ := abs_mul_shift_le hs t
  have h₂ := defect_le_abs_sub_one t
  rw [abs_of_nonpos (sub_nonpos.2 ht)] at h₂
  linarith [le_abs_self (s * shift t)]

private theorem half_le_add_mul_shift {s : ℝ} (hs : |s| ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ t) :
    1 / 2 ≤ t + s * shift t := by
  have h₁ := abs_mul_shift_le hs t
  have h₂ := defect_le_abs_sub_half t
  rw [abs_of_nonneg (sub_nonneg.2 ht)] at h₂
  linarith [neg_abs_le (s * shift t)]

/-- An edge with one end below `1/2` stays covered: the two ends move in opposite directions,
by amounts that differ by at most the slack of the edge. -/
private theorem one_le_add_mul_shift_of_lt_half {s : ℝ} (hs : |s| ≤ 1) {a b : ℝ}
    (ha : a < 1 / 2) (hab : 1 ≤ a + b) : 1 ≤ a + s * shift a + (b + s * shift b) := by
  have hb : 1 / 2 < b := by linarith
  have hlip := abs_defect_sub_defect_le b (1 - a)
  rw [defect_one_sub, abs_of_nonneg (by linarith : 0 ≤ b - (1 - a))] at hlip
  have key : a + s * shift a + (b + s * shift b) = a + b + s * (defect b - defect a) := by
    simp only [shift, not_lt.2 ha.le, hb, ite_true, ite_false]
    ring
  have h₁ : |s * (defect b - defect a)| ≤ |defect b - defect a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  rw [key]
  linarith [neg_abs_le (s * (defect b - defect a))]

private theorem one_le_add_mul_shift {s : ℝ} (hs : |s| ≤ 1) {a b : ℝ} (hab : 1 ≤ a + b) :
    1 ≤ a + s * shift a + (b + s * shift b) := by
  rcases lt_or_ge a (1 / 2) with ha | ha
  · exact one_le_add_mul_shift_of_lt_half hs ha hab
  rcases lt_or_ge b (1 / 2) with hb | hb
  · rw [add_comm]
    exact one_le_add_mul_shift_of_lt_half hs hb (by linarith)
  · linarith [half_le_add_mul_shift hs ha, half_le_add_mul_shift hs hb]

/-- Moving every value of `x` by `shift` and scaling the move by `s` with `|s| ≤ 1` keeps a
fractional vertex cover. -/
private theorem add_smul_shift_mem (hx : x ∈ G.fractionalVertexCovers) {s : ℝ} (hs : |s| ≤ 1) :
    x + s • (shift ∘ x) ∈ G.fractionalVertexCovers :=
  ⟨fun v ↦ add_mul_shift_nonneg hs (hx.1 v), fun _ _ huv ↦ one_le_add_mul_shift hs (hx.2 huv)⟩

private theorem add_smul_shift_le_one (hx : x ≤ 1) {s : ℝ} (hs : |s| ≤ 1) :
    x + s • (shift ∘ x) ≤ 1 :=
  fun v ↦ add_mul_shift_le_one hs (hx v)

/-- If `x ± shift ∘ x` both lie in a set of which `x` is an extreme point, then `x` takes only
the values `0`, `1/2` and `1`. -/
private theorem eq_zero_or_half_or_one_of_add_sub_mem {A : Set (V → ℝ)}
    (hx : x ∈ A.extremePoints ℝ) (h₁ : x + shift ∘ x ∈ A) (h₂ : x - shift ∘ x ∈ A) (v : V) :
    x v = 0 ∨ x v = 1 / 2 ∨ x v = 1 := by
  have h := ((mem_extremePoints.1 hx).2 _ h₁ _ h₂ (mem_openSegment_add_sub x _)).1
  have hv : shift (x v) = 0 := by simpa using congr_fun h v
  rw [← defect_eq_zero_iff]
  have := abs_mul_shift_le (s := 1) (by simp) (x v)
  unfold shift at hv
  split_ifs at hv <;> linarith

private theorem sub_shift_eq (x : V → ℝ) : x - shift ∘ x = x + (-1 : ℝ) • (shift ∘ x) := by
  rw [neg_one_smul, sub_eq_add_neg]

/-! ### Half-integrality -/

/-- **Half-integrality** (Nemhauser and Trotter): an extreme point of the fractional vertex covers
of a graph takes only the values `0`, `1/2` and `1`. No finiteness is assumed. -/
theorem eq_zero_or_half_or_one_of_mem_extremePoints
    (hx : x ∈ G.fractionalVertexCovers.extremePoints ℝ) (v : V) :
    x v = 0 ∨ x v = 1 / 2 ∨ x v = 1 :=
  eq_zero_or_half_or_one_of_add_sub_mem hx
    (by simpa using add_smul_shift_mem hx.1 (s := 1) (by simp))
    (by simpa only [sub_shift_eq] using add_smul_shift_mem hx.1 (s := -1) (by simp)) v

variable (G) in
/-- For a finite graph and nonnegative vertex weights, the least weight of a fractional vertex
cover is attained at one with values in `{0, 1/2, 1}`. -/
theorem exists_half_integral_minimizer [Finite V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ x ∈ G.fractionalVertexCovers, (∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1) ∧
      ∀ y ∈ G.fractionalVertexCovers, ∑ᶠ v, w v * x v ≤ ∑ᶠ v, w v * y v := by
  have := Fintype.ofFinite V
  simp only [finsum_eq_sum_of_fintype]
  -- The weight is a continuous linear function.
  set W : (V → ℝ) → ℝ := fun y ↦ ∑ v, w v * y v
  have hWc : Continuous W :=
    continuous_finsetSum _ fun v _ ↦ continuous_const.mul (continuous_apply v)
  have hWadd (y z : V → ℝ) (s : ℝ) : W (y + s • z) = W y + s * W z := by
    simp [W, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  -- Minimize over the compact set `K` of fractional vertex covers with values at most `1`.
  set K := G.fractionalVertexCovers ∩ Icc 0 1
  have hKc : IsCompact K := isCompact_Icc.inter_left (isClosed_fractionalVertexCovers G)
  have hone : (1 : V → ℝ) ∈ K :=
    ⟨⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ by norm_num⟩, zero_le_one, le_rfl⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn ⟨1, hone⟩ hWc.continuousOn
  -- Take an extreme point `z` of the compact set `M` of minimizers over `K`.
  set M := K ∩ {y | W y ≤ W z₀}
  have hMc : IsCompact M := hKc.inter_right (isClosed_le hWc continuous_const)
  obtain ⟨z, hz⟩ := hMc.extremePoints_nonempty ⟨z₀, hz₀, le_refl (W z₀)⟩
  obtain ⟨⟨hzF, -, hz1⟩, hzW : W z ≤ W z₀⟩ := hz.1
  have hK' {s : ℝ} (hs : |s| ≤ 1) : z + s • (shift ∘ z) ∈ K :=
    ⟨add_smul_shift_mem hzF hs, (add_smul_shift_mem hzF hs).1, add_smul_shift_le_one hz1 hs⟩
  have hp := hK' (s := 1) (by simp)
  have hm := hK' (s := -1) (by simp)
  have hsum := congr_arg₂ (· + ·) (hWadd z (shift ∘ z) 1) (hWadd z (shift ∘ z) (-1))
  have hp' : W z₀ ≤ W (z + (1 : ℝ) • (shift ∘ z)) := hmin hp
  have hm' : W z₀ ≤ W (z + (-1 : ℝ) • (shift ∘ z)) := hmin hm
  have hpM : z + (1 : ℝ) • (shift ∘ z) ∈ M :=
    ⟨hp, (by linarith : W (z + (1 : ℝ) • (shift ∘ z)) ≤ W z₀)⟩
  have hmM : z + (-1 : ℝ) • (shift ∘ z) ∈ M :=
    ⟨hm, (by linarith : W (z + (-1 : ℝ) • (shift ∘ z)) ≤ W z₀)⟩
  rw [one_smul] at hpM
  rw [← sub_shift_eq] at hmM
  have hhalf := eq_zero_or_half_or_one_of_add_sub_mem hz hpM hmM
  refine ⟨z, hzF, hhalf, fun y hy ↦ ?_⟩
  -- Lowering the values of `y` above `1` gives a point of `K` of no larger weight.
  have hyK : y ⊓ 1 ∈ K :=
    ⟨inf_one_mem_fractionalVertexCovers hy, fun v ↦ le_min (hy.1 v) zero_le_one,
      fun _ ↦ min_le_right _ _⟩
  have hle : W (y ⊓ 1) ≤ W y :=
    Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hw v)
  exact hzW.trans ((hmin hyK).trans hle)

/-! ### Persistency -/

/-- The step of persistency: lowering `x` by `ε` on the vertices of value above `1/2`
outside a vertex cover `D`, and raising it by `ε` on the vertices of value below `1/2` in `D`,
gives a fractional vertex cover, as long as `ε` is at most the excess of `x` over `1/2` on the
lowered vertices. -/
private theorem add_smul_indicator_sub_indicator_mem {D : Set V} (hD : G.IsVertexCover D)
    (hx : x ∈ G.fractionalVertexCovers) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ v, 1 / 2 < x v → ε ≤ x v - 1 / 2) :
    x + ε • (({v | x v < 1 / 2} ∩ D).indicator 1 - ({v | 1 / 2 < x v} \ D).indicator 1) ∈
      G.fractionalVertexCovers := by
  classical
  set y := x + ε • (({v | x v < 1 / 2} ∩ D).indicator 1 - ({v | 1 / 2 < x v} \ D).indicator 1)
  have hy (v : V) : y v = x v + ε * ((if x v < 1 / 2 ∧ v ∈ D then 1 else 0) -
      (if 1 / 2 < x v ∧ v ∉ D then 1 else 0)) := by
    simp [y, indicator_apply]
  -- A lowered vertex keeps a value of at least `1/2`; every other vertex is not lowered.
  have hlow {v : V} (hv : 1 / 2 < x v) (hvD : v ∉ D) : 1 / 2 ≤ y v := by
    simp only [hy, hv, hvD, not_false_eq_true, and_self, and_false, ↓reduceIte]
    linarith [hε v hv]
  have hge {v : V} (hv : v ∈ D ∨ x v ≤ 1 / 2) : x v ≤ y v := by
    have h : ¬(1 / 2 < x v ∧ v ∉ D) := by
      rintro ⟨h₁, h₂⟩
      rcases hv with h | h
      exacts [h₂ h, by linarith]
    rw [hy]
    simp only [h, ↓reduceIte]
    split_ifs <;> linarith
  -- An edge with a lowered end has its other end in `D`.
  have hedge {u v : V} (huv : G.Adj u v) (hu : 1 / 2 < x u) (huD : u ∉ D) :
      1 ≤ y u + y v := by
    have hvD : v ∈ D := (hD huv).resolve_left huD
    rcases lt_or_ge (x v) (1 / 2) with hv | hv
    · simp only [hy, hu, huD, hv, hvD, not_true_eq_false, not_false_eq_true, and_self, and_false,
        ↓reduceIte]
      linarith [hx.2 huv]
    · linarith [hlow hu huD, hge (.inl hvD)]
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases hv : 1 / 2 < x v ∧ v ∉ D
    · linarith [hlow hv.1 hv.2]
    · rw [not_and_or, not_lt, not_not] at hv
      linarith [hge hv.symm, hx.1 v]
  · by_cases hu : 1 / 2 < x u ∧ u ∉ D
    · exact hedge huv hu.1 hu.2
    by_cases hv : 1 / 2 < x v ∧ v ∉ D
    · linarith [hedge huv.symm hv.1 hv.2]
    rw [not_and_or, not_lt, not_not] at hu hv
    linarith [hge hu.symm, hge hv.symm, hx.2 huv]

/-- For a minimizer `x` and a vertex cover `D`, the vertices of value above `1/2` outside `D`
weigh at most as much as the vertices of value below `1/2` in `D`: otherwise moving `x` slightly
towards the indicator function of `D` on these vertices would lower its weight. -/
private theorem sum_mul_indicator_le_of_forall_le [Fintype V] {w : V → ℝ} {D : Set V}
    (hD : G.IsVertexCover D) (hx : x ∈ G.fractionalVertexCovers)
    (hopt : ∀ y ∈ G.fractionalVertexCovers, ∑ v, w v * x v ≤ ∑ v, w v * y v) :
    ∑ v, w v * ({v | 1 / 2 < x v} \ D).indicator 1 v ≤
      ∑ v, w v * ({v | x v < 1 / 2} ∩ D).indicator 1 v := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ε, hε₀, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v, 1 / 2 < x v → ε ≤ x v - 1 / 2 := by
    by_cases hP : ∃ v, 1 / 2 < x v
    · obtain ⟨v₀, hv₀, hmin⟩ :=
        Set.exists_min_image {v | 1 / 2 < x v} (fun v ↦ x v - 1 / 2) (Set.toFinite _) hP
      exact ⟨x v₀ - 1 / 2, sub_pos.2 hv₀, fun v hv ↦ hmin v hv⟩
    · exact ⟨1, one_pos, fun v hv ↦ (hP ⟨v, hv⟩).elim⟩
  have hle := hopt _ (add_smul_indicator_sub_indicator_mem hD hx hε₀.le hε)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_left_comm _ ε, ← Finset.mul_sum] at hle
  nlinarith

/-- Replacing the vertices of value below `1/2` of a vertex cover `D` by the vertices of value
above `1/2` gives a vertex cover. -/
private theorem isVertexCover_diff_union {D : Set V} (hD : G.IsVertexCover D)
    (hx : x ∈ G.fractionalVertexCovers) :
    G.IsVertexCover ((D \ {v | x v < 1 / 2}) ∪ {v | 1 / 2 < x v}) := by
  -- An end of an edge with value below `1/2` has its other end above `1/2`.
  have hP {a b : V} (hab : G.Adj a b) (ha : a ∈ {v | x v < 1 / 2}) : b ∈ {v | 1 / 2 < x v} := by
    have := hx.2 hab
    simp only [mem_ofPred_eq] at ha ⊢
    linarith
  intro u v huv
  rcases hD huv with hu | hv
  · by_cases huR : u ∈ {v | x v < 1 / 2}
    · exact .inr (.inr (hP huv huR))
    · exact .inl (.inl ⟨hu, huR⟩)
  · by_cases hvR : v ∈ {v | x v < 1 / 2}
    · exact .inl (.inr (hP huv.symm hvR))
    · exact .inr (.inl ⟨hv, hvR⟩)

variable (G) in
/-- **Persistency** (Nemhauser and Trotter): if `x` is a fractional vertex cover of least weight
of a finite graph, some vertex cover of least weight contains every vertex with `1/2 < x v` and
no vertex with `x v < 1/2`. The minimizer `x` need not be an extreme point. No sign condition is
needed on `w`, since a minimizer exists only for nonnegative weights. -/
theorem exists_isVertexCover_between [Finite V] (w : V → ℝ)
    (hx : x ∈ G.fractionalVertexCovers)
    (hopt : ∀ y ∈ G.fractionalVertexCovers, ∑ᶠ v, w v * x v ≤ ∑ᶠ v, w v * y v) :
    ∃ C : Set V, G.IsVertexCover C ∧
      (∀ D : Set V, G.IsVertexCover D → ∑ᶠ v ∈ C, w v ≤ ∑ᶠ v ∈ D, w v) ∧
      {v | 1 / 2 < x v} ⊆ C ∧ C ⊆ {v | 1 / 2 ≤ x v} := by
  classical
  have := Fintype.ofFinite V
  -- Weights of sets of vertices are weights of their indicator functions.
  have hS (S : Set V) : ∑ᶠ v ∈ S, w v = ∑ v, w v * S.indicator 1 v := by
    rw [finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S <;> simp [hv]
  simp only [hS, finsum_eq_sum_of_fintype] at hopt ⊢
  set W : (V → ℝ) → ℝ := fun y ↦ ∑ v, w v * y v
  -- Start from a vertex cover `D` of least weight.
  obtain ⟨D, hD, hDmin⟩ := Set.exists_min_image {D : Set V | G.IsVertexCover D}
    (fun D ↦ W (D.indicator 1)) (Set.toFinite _) ⟨univ, isVertexCover_univ⟩
  set P := {v | 1 / 2 < x v}
  set R := {v | x v < 1 / 2}
  have hPR : W ((P \ D).indicator 1) ≤ W ((R ∩ D).indicator 1) :=
    sum_mul_indicator_le_of_forall_le hD hx hopt
  refine ⟨(D \ R) ∪ P, isVertexCover_diff_union hD hx, fun D' hD' ↦ ?_, subset_union_right, ?_⟩
  · -- `1_C = 1_D + 1_{P \ D} - 1_{R ∩ D}`, since `P` and `R` are disjoint.
    have hC : ((D \ R) ∪ P).indicator (1 : V → ℝ) =
        D.indicator 1 + (P \ D).indicator 1 - (R ∩ D).indicator 1 := by
      ext v
      by_cases hvP : v ∈ P
      · have hvR : v ∉ R := fun h ↦ by
          simp only [P, R, mem_ofPred_eq] at hvP h
          linarith
        by_cases hvD : v ∈ D <;> simp [hvP, hvR, hvD]
      · by_cases hvR : v ∈ R <;> by_cases hvD : v ∈ D <;> simp [hvP, hvR, hvD]
    have hW : W (((D \ R) ∪ P).indicator 1) =
        W (D.indicator 1) + W ((P \ D).indicator 1) - W ((R ∩ D).indicator 1) := by
      rw [hC]
      simp only [W, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    linarith [hDmin D' hD']
  · rintro v (⟨-, hv⟩ | hv) <;> simp only [R, P, mem_ofPred_eq, not_lt] at hv ⊢
    · exact hv
    · exact hv.le

end SimpleGraph
