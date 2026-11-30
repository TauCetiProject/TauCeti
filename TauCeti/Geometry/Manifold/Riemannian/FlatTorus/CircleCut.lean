/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
public import TauCeti.Topology.MetricSpace.CyclicDistanceCut
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Data.Fin.Basic
import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Distance

/-!
# The distance cuts of the flat circle and their winding numbers

The free loop space of a compact Riemannian manifold `Q` is approximated by Abouzaid's distance
cuts `𝓛ⁿQ = {q ∈ Qⁿ⁺¹ | d(qᵢ, qᵢ₋₁) ≤ δᵢ}` (`TauCeti.cyclicDistanceCut`), the vertices of closed
broken geodesics. This file determines the path components of these cuts for the flat circle
`S¹ = ℝ / ℤ` (`TauCeti.FlatTorus 1`), when every cut-off is less than `1 / 2`.

Write `π : ℝ → S¹` for the projection (`TauCeti.FlatTorus.circleMk`). Since the distance of `S¹`
is the distance of `ℝ` up to translations by integers
(`TauCeti.FlatTorus.exists_mk_eq_and_dist_eq`), a tuple `q` of the cut lifts to a tuple `y` of
reals with `π ∘ y = q`, each `yᵢ` within `δᵢ` of the preceding `yᵢ₋₁` for `i ≠ 0`, and `y₀ + k`
within `δ₀` of the last `yₙ` for some integer `k`: the lifts of winding number `k`
(`TauCeti.FlatTorus.cyclicDistanceCutLifts`). The integer `k` is the total displacement of the
closed polygon through `q`, its **winding number**
(`TauCeti.FlatTorus.cyclicDistanceCutWinding`). When every `δᵢ < 1 / 2` it does not depend on the
lift, since two lifts of one point differ by an integer, and the displacements `yᵢ - yᵢ₋₁` of two
lifts of `q` differ by an integer of absolute value less than `1`
(`TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_iff`).

The lifts of winding number `k` form a convex set, so the tuples of winding number `k` are joined
in the cut. Conversely, the tuples of winding number `k` form the image of a compact set of lifts,
normalized by `y₀ ∈ [0, 1]`, so the winding number is continuous on the cut. The winding number
`k` occurs exactly when `|k| ≤ ∑ᵢ δᵢ`, the integers reachable by `n + 1` steps of lengths `δᵢ`.
Hence:

* two tuples of the cut are joined in the cut exactly when they have the same winding number
  (`TauCeti.FlatTorus.joinedIn_cyclicDistanceCut_iff`);
* the path components of the cut correspond to the integers `k` with `|k| ≤ ∑ᵢ δᵢ`
  (`TauCeti.FlatTorus.cyclicDistanceCutZerothHomotopyEquiv`).

So when `∑ᵢ δᵢ < 1`, for instance with a single vertex, the only winding number is `0` and the cut
has a single path component.

## Main definitions

* `TauCeti.FlatTorus.circleMk`: the projection `ℝ → ℝ / ℤ` onto the flat circle.
* `TauCeti.FlatTorus.cyclicDistanceCutLifts δ k`: the tuples of reals lifting tuples of the cut,
  with winding number `k`.
* `TauCeti.FlatTorus.cyclicDistanceCutWinding δ`: the winding number of a tuple of the cut.

## Main results

* `TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_iff`: the winding number is the integer `k` of
  any lift.
* `TauCeti.FlatTorus.continuous_cyclicDistanceCutWinding`: it is continuous on the cut.
* `TauCeti.FlatTorus.joinedIn_cyclicDistanceCut_iff`: two tuples of the cut are joined in the cut
  exactly when they have the same winding number.
* `TauCeti.FlatTorus.exists_cyclicDistanceCutWinding_eq_iff`: the winding number `k` occurs
  exactly when `|k| ≤ ∑ᵢ δᵢ`.
* `TauCeti.FlatTorus.cyclicDistanceCutZerothHomotopyEquiv`: the path components of the cut are
  indexed by these integers.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

noncomputable section

open Function Metric Set

namespace TauCeti.FlatTorus

/-! ### The projection onto the flat circle -/

/-- The projection `ℝ → ℝ / ℤ` onto the flat circle. -/
def circleMk (t : ℝ) : FlatTorus 1 :=
  mk (EuclideanSpace.single 0 t)

theorem circleMk_def (t : ℝ) : circleMk t = mk (EuclideanSpace.single 0 t) :=
  (rfl)

theorem continuous_circleMk : Continuous circleMk :=
  continuous_mk.comp (Isometry.of_dist_eq fun s t ↦
    PiLp.dist_single_same 2 (fun _ : Fin 1 ↦ ℝ) 0 s t).continuous

/-- Every vector of `ℝ¹` is a multiple of the unit vector. -/
private theorem single_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single 0 (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

theorem circleMk_surjective : Surjective circleMk := fun b ↦ by
  obtain ⟨x, rfl⟩ := mk_surjective b
  exact ⟨x 0, congrArg mk (single_apply_zero x)⟩

/-- Two reals have the same image in the flat circle exactly when they differ by an integer. -/
theorem circleMk_eq_circleMk_iff {s t : ℝ} : circleMk s = circleMk t ↔ ∃ k : ℤ, s = t + k := by
  rw [circleMk, circleMk, mk_eq_mk_iff, ← PiLp.single_sub, mem_lattice_iff]
  constructor
  · rintro h
    obtain ⟨k, hk⟩ := h 0
    exact ⟨k, by simpa [sub_eq_iff_eq_add'] using hk⟩
  · rintro ⟨k, rfl⟩ i
    exact ⟨k, by rw [Subsingleton.elim i 0]; simp⟩

@[simp]
theorem circleMk_add_intCast (t : ℝ) (k : ℤ) : circleMk (t + k) = circleMk t :=
  circleMk_eq_circleMk_iff.2 ⟨k, rfl⟩

@[simp]
theorem circleMk_sub_intCast (t : ℝ) (k : ℤ) : circleMk (t - k) = circleMk t := by
  rw [sub_eq_add_neg, ← Int.cast_neg, circleMk_add_intCast]

/-- The projection onto the flat circle does not increase distances. -/
theorem dist_circleMk_circleMk_le (s t : ℝ) : dist (circleMk s) (circleMk t) ≤ |s - t| := by
  simpa [circleMk, Real.dist_eq] using dist_mk_mk_le (EuclideanSpace.single (0 : Fin 1) s)
    (EuclideanSpace.single (0 : Fin 1) t)

/-- **The distance of the flat circle is attained by lifts.** Every point `b` of the flat circle
lifts to a real `s` at distance `d(π t, b)` from `t`. -/
theorem exists_circleMk_eq_and_abs_sub_eq (t : ℝ) (b : FlatTorus 1) :
    ∃ s : ℝ, circleMk s = b ∧ |s - t| = dist (circleMk t) b := by
  obtain ⟨u, rfl⟩ := circleMk_surjective b
  obtain ⟨z, hz, htz⟩ := exists_mk_eq_and_dist_eq (EuclideanSpace.single (0 : Fin 1) t)
    (EuclideanSpace.single (0 : Fin 1) u)
  refine ⟨z 0, ?_, ?_⟩
  · rw [circleMk, single_apply_zero]
    exact hz
  · have hz' : dist (EuclideanSpace.single (0 : Fin 1) t) z = |z 0 - t| := by
      conv_lhs => rw [← single_apply_zero z]
      rw [PiLp.dist_single_same, Real.dist_eq, abs_sub_comm]
    exact hz'.symm.trans htz

/-! ### Lifts of tuples of the cut -/

variable {m : ℕ} (δ : Fin (m + 1) → ℝ)

/-- **The lifts of winding number `k`** of tuples of the distance cut of the flat circle: the
tuples `y` of reals with `|yᵢ - yᵢ₋₁| ≤ δᵢ` for every `i ≠ 0`, and `|y₀ + k - yₙ| ≤ δ₀` for the
closing step from the last vertex `yₙ = y₀₋₁` back to `y₀ + k`. -/
def cyclicDistanceCutLifts (k : ℤ) : Set (Fin (m + 1) → ℝ) :=
  {y | ∀ i, |y i - y (i - 1) + if i = 0 then (k : ℝ) else 0| ≤ δ i}

variable {δ}

@[simp]
theorem mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ} :
    y ∈ cyclicDistanceCutLifts δ k ↔
      ∀ i, |y i - y (i - 1) + if i = 0 then (k : ℝ) else 0| ≤ δ i :=
  Iff.rfl

variable (δ) in
theorem convex_cyclicDistanceCutLifts (k : ℤ) : Convex ℝ (cyclicDistanceCutLifts δ k) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_cyclicDistanceCutLifts] at hy hy' ⊢
  intro i
  set c : ℝ := if i = 0 then (k : ℝ) else 0
  have h : (a • y + b • y') i - (a • y + b • y') (i - 1) + c =
      a * (y i - y (i - 1) + c) + b * (y' i - y' (i - 1) + c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * hab.symm
  rw [h]
  calc _ ≤ |a * (y i - y (i - 1) + c)| + |b * (y' i - y' (i - 1) + c)| := abs_add_le _ _
    _ = a * |y i - y (i - 1) + c| + b * |y' i - y' (i - 1) + c| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * δ i + b * δ i :=
      add_le_add (mul_le_mul_of_nonneg_left (hy i) ha) (mul_le_mul_of_nonneg_left (hy' i) hb)
    _ = δ i := by rw [← add_mul, hab, one_mul]

variable (δ) in
theorem isClosed_cyclicDistanceCutLifts (k : ℤ) : IsClosed (cyclicDistanceCutLifts δ k) := by
  simp only [cyclicDistanceCutLifts, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

/-- Translating a lift keeps its winding number. -/
theorem add_const_mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) (c : ℝ) :
    (fun i ↦ y i + c) ∈ cyclicDistanceCutLifts δ k := fun i ↦ by
  simpa only [add_sub_add_right_eq_sub] using hy i

/-- **Lifts project into the cut.** -/
theorem circleMk_comp_mem_cyclicDistanceCut {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) : circleMk ∘ y ∈ cyclicDistanceCut δ :=
    mem_cyclicDistanceCut.2 fun i ↦ by
  -- The closing step `y₀₋₁ ↦ y₀` is read on the translate `y₀₋₁ - k` of the last vertex.
  have h : circleMk (y (i - 1)) = circleMk (y (i - 1) - if i = 0 then (k : ℝ) else 0) := by
    split_ifs
    · rw [circleMk_sub_intCast]
    · rw [sub_zero]
  rw [comp_apply, comp_apply, h]
  refine (dist_circleMk_circleMk_le _ _).trans (le_of_eq_of_le ?_ (hy i))
  rw [sub_sub_eq_add_sub, add_sub_right_comm]

/-- **Every tuple of the cut lifts**, with some winding number. -/
theorem exists_mem_cyclicDistanceCutLifts {q : Fin (m + 1) → FlatTorus 1}
    (hq : q ∈ cyclicDistanceCut δ) :
    ∃ k : ℤ, ∃ y ∈ cyclicDistanceCutLifts δ k, circleMk ∘ y = q := by
  choose g hg hgd using exists_circleMk_eq_and_abs_sub_eq
  obtain ⟨y₀, hy₀⟩ := circleMk_surjective (q 0)
  -- Lift the vertices one after the other, each at the least distance from the preceding lift.
  let y : Fin (m + 1) → ℝ := fun i ↦
    Fin.induction (motive := fun _ ↦ ℝ) y₀ (fun j yj ↦ g yj (q j.succ)) i
  have hy0 : y 0 = y₀ := Fin.induction_zero _ _
  have hysucc (j : Fin m) : y j.succ = g (y j.castSucc) (q j.succ) := Fin.induction_succ _ _ _
  have hyq : circleMk ∘ y = q := funext fun i ↦ Fin.cases (by rw [comp_apply, hy0, hy₀])
    (fun j ↦ by rw [comp_apply, hysucc, hg]) i
  -- The closing step lands on a lift of `q₀`, which is `y₀ + k` for an integer `k`.
  obtain ⟨k, hk⟩ := circleMk_eq_circleMk_iff.1
    ((hg (y (Fin.last m)) (q 0)).trans (congrFun hyq 0).symm)
  refine ⟨k, y, fun i ↦ ?_, hyq⟩
  induction i using Fin.cases with
  | zero =>
    have h := mem_cyclicDistanceCut.1 hq 0
    rw [Fin.zero_sub_one_eq_last, dist_comm, ← congrFun hyq (Fin.last m), comp_apply,
      ← hgd (y (Fin.last m)) (q 0), hk] at h
    rw [ite_eq_left rfl, Fin.zero_sub_one_eq_last]
    convert h using 2
    ring
  | succ j =>
    have h := mem_cyclicDistanceCut.1 hq j.succ
    rw [Fin.succ_sub_one_eq_castSucc, dist_comm, ← congrFun hyq j.castSucc, comp_apply] at h
    rwa [ite_eq_right (Fin.succ_ne_zero j), add_zero, Fin.succ_sub_one_eq_castSucc, hysucc,
      hgd]

/-- **The winding number of a lift is determined by the tuple it lifts**, when every cut-off is
less than `1 / 2`. -/
theorem eq_of_circleMk_comp_eq (hδ : ∀ i, δ i < 1 / 2) {k k' : ℤ} {y y' : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) (hy' : y' ∈ cyclicDistanceCutLifts δ k')
    (h : circleMk ∘ y = circleMk ∘ y') : k = k' := by
  -- The two lifts differ by integers `nᵢ`.
  choose n hn using fun i ↦ circleMk_eq_circleMk_iff.1 (congrFun h i).symm
  -- The displacements differ by the integers `nᵢ - nᵢ₋₁ (+ k' - k)`, of absolute value `< 1`.
  have hN (i : Fin (m + 1)) : n i - n (i - 1) + (if i = 0 then k' - k else 0) = 0 := by
    have hcast : (((n i - n (i - 1) + if i = 0 then k' - k else 0 : ℤ)) : ℝ) =
        (y' i - y' (i - 1) + if i = 0 then (k' : ℝ) else 0) -
          (y i - y (i - 1) + if i = 0 then (k : ℝ) else 0) := by
      rw [hn i, hn (i - 1)]
      split_ifs <;> push_cast <;> ring
    have hlt : |((n i - n (i - 1) + if i = 0 then k' - k else 0 : ℤ) : ℝ)| < 1 := by
      rw [hcast]
      linarith [abs_sub _ _ |>.trans_eq (add_comm _ _) |>.trans (add_le_add (hy i) (hy' i)),
        hδ i]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hlt
    exact Int.abs_lt_one_iff.1 hlt
  -- So all the `nᵢ` are equal, and the closing step gives `k = k'`.
  have hn0 (i : Fin (m + 1)) : n i = n 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have := hN j.succ
      rw [ite_eq_right (Fin.succ_ne_zero j), add_zero, Fin.succ_sub_one_eq_castSucc,
        sub_eq_zero] at this
      rw [this, ih]
  have := hN 0
  rw [ite_eq_left rfl, hn0 (0 - 1), sub_self, zero_add, sub_eq_zero] at this
  exact this.symm

/-- The winding number of a lift is bounded by the sum of the cut-offs: it is the sum of the
displacements `yᵢ - yᵢ₋₁ (+ k)`, of absolute values at most `δᵢ`. -/
theorem abs_le_sum_of_mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) : |(k : ℝ)| ≤ ∑ i, δ i := by
  have hshift : ∑ i, y (i - 1) = ∑ i, y i := Equiv.sum_comp (Equiv.subRight (1 : Fin (m + 1))) y
  have hsum : ∑ i, (y i - y (i - 1) + if i = 0 then (k : ℝ) else 0) = k := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, sub_self, zero_add,
      Finset.sum_ite_eq' Finset.univ (0 : Fin (m + 1)), ite_eq_left (Finset.mem_univ _)]
  rw [← hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hy i)

/-- The vertices of a lift stay within `m ∑ᵢ |δᵢ|` of the first one. -/
private theorem abs_sub_zero_le_of_mem_cyclicDistanceCutLifts {k : ℤ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ k) (i : Fin (m + 1)) :
    |y i - y 0| ≤ m * ∑ j, |δ j| := by
  have hB (j : Fin (m + 1)) : δ j ≤ ∑ j, |δ j| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (δ j)) (Finset.mem_univ j))
  have hB0 : 0 ≤ ∑ j, |δ j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (δ j)
  suffices h : |y i - y 0| ≤ (i : ℕ) * ∑ j, |δ j| from
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 i.isLt) hB0)
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hj := hy j.succ
    rw [ite_eq_right (Fin.succ_ne_zero j), add_zero, Fin.succ_sub_one_eq_castSucc] at hj
    calc |y j.succ - y 0| ≤ |y j.succ - y j.castSucc| + |y j.castSucc - y 0| :=
          abs_sub_le _ _ _
      _ ≤ ∑ j, |δ j| + (j.castSucc : ℕ) * ∑ j, |δ j| := add_le_add (hj.trans (hB _)) ih
      _ = (j.succ : ℕ) * ∑ j, |δ j| := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        push_cast
        ring

/-- The tuples of the cut with a lift of winding number `k` form a closed set: they are the images
of the compact set of lifts with `y₀ ∈ [0, 1]`. -/
private theorem isClosed_image_cyclicDistanceCutLifts (k : ℤ) :
    IsClosed ((circleMk ∘ ·) '' cyclicDistanceCutLifts δ k) := by
  let K := cyclicDistanceCutLifts δ k ∩ {y | y 0 ∈ Icc (0 : ℝ) 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_cyclicDistanceCutLifts δ k).inter
        (isClosed_Icc.preimage (continuous_apply 0)))
      ((isBounded_closedBall (x := 0) (r := 1 + m * ∑ j, |δ j|)).subset fun y hy ↦ ?_)
    rw [mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    have h0 : |y 0| ≤ 1 := abs_le.2 ⟨by linarith [hy.2.1], hy.2.2⟩
    linarith [abs_sub_abs_le_abs_sub (y i) (y 0),
      abs_sub_zero_le_of_mem_cyclicDistanceCutLifts hy.1 i]
  have hcont : Continuous fun y : Fin (m + 1) → ℝ ↦ circleMk ∘ y :=
    continuous_pi fun i ↦ continuous_circleMk.comp (continuous_apply i)
  convert (hK.image hcont).isClosed using 1
  refine Subset.antisymm ?_ (image_mono inter_subset_left)
  -- Translating a lift by the integer `-⌊y₀⌋` moves its first vertex into `[0, 1]`.
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨fun i ↦ y i + (-⌊y 0⌋ : ℤ), ⟨add_const_mem_cyclicDistanceCutLifts hy _, ?_⟩, ?_⟩
  · simp only [Int.cast_neg, mem_ofPred_eq, mem_Icc]
    constructor <;> linarith [Int.floor_le (y 0), Int.lt_floor_add_one (y 0)]
  · funext i
    simp only [comp_apply, circleMk_add_intCast]

/-! ### The winding number -/

/-- **The winding number of a tuple of the distance cut** of the flat circle: the integer `k` of
a lift of winding number `k` (`TauCeti.FlatTorus.cyclicDistanceCutLifts`), the total displacement
of the closed polygon through the tuple. It is well defined when every cut-off is less than
`1 / 2` (`TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_iff`). -/
def cyclicDistanceCutWinding (q : cyclicDistanceCut (X := FlatTorus 1) δ) : ℤ :=
  (exists_mem_cyclicDistanceCutLifts q.property).choose

theorem exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding
    (q : cyclicDistanceCut (X := FlatTorus 1) δ) :
    ∃ y ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q), circleMk ∘ y = q :=
  (exists_mem_cyclicDistanceCutLifts q.property).choose_spec

/-- **The winding number is the integer of any lift**, when every cut-off is less than `1 / 2`. -/
theorem cyclicDistanceCutWinding_eq_iff (hδ : ∀ i, δ i < 1 / 2)
    {q : cyclicDistanceCut (X := FlatTorus 1) δ} {k : ℤ} :
    cyclicDistanceCutWinding q = k ↔ ∃ y ∈ cyclicDistanceCutLifts δ k, circleMk ∘ y = q := by
  obtain ⟨y, hy, hyq⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q
  refine ⟨fun h ↦ h ▸ ⟨y, hy, hyq⟩, fun ⟨y', hy', hy'q⟩ ↦ ?_⟩
  exact eq_of_circleMk_comp_eq hδ hy hy' (hyq.trans hy'q.symm)

/-- The winding number of a tuple of the cut is bounded by the sum of the cut-offs. -/
theorem abs_cyclicDistanceCutWinding_le (q : cyclicDistanceCut (X := FlatTorus 1) δ) :
    |(cyclicDistanceCutWinding q : ℝ)| ≤ ∑ i, δ i :=
  let ⟨_, hy, _⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q
  abs_le_sum_of_mem_cyclicDistanceCutLifts hy

/-- **The winding number is continuous on the cut**, when every cut-off is less than `1 / 2`: the
tuples of any other winding number form finitely many closed sets. -/
theorem continuous_cyclicDistanceCutWinding (hδ : ∀ i, δ i < 1 / 2) :
    Continuous (cyclicDistanceCutWinding (δ := δ)) := by
  refine continuous_discrete_rng.2 fun k ↦ ?_
  have hfin : {k' : ℤ | k' ≠ k ∧ |(k' : ℝ)| ≤ ∑ i, δ i}.Finite := by
    refine (finite_Icc (-⌈∑ i, δ i⌉) ⌈∑ i, δ i⌉).subset fun k' hk' ↦ ?_
    have h := (abs_le.1 hk'.2)
    constructor
    · rw [neg_le, ← Int.cast_le (R := ℝ), Int.cast_neg]
      exact (neg_le.1 h.1).trans (Int.le_ceil _)
    · rw [← Int.cast_le (R := ℝ)]
      exact h.2.trans (Int.le_ceil _)
  have hset : (cyclicDistanceCutWinding (δ := δ) ⁻¹' {k})ᶜ =
      ⋃ k' ∈ {k' : ℤ | k' ≠ k ∧ |(k' : ℝ)| ≤ ∑ i, δ i},
        Subtype.val ⁻¹' ((circleMk ∘ ·) '' cyclicDistanceCutLifts δ k') := by
    ext q
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
      mem_image, exists_prop]
    constructor
    · intro hq
      exact ⟨_, ⟨hq, abs_cyclicDistanceCutWinding_le q⟩,
        exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q⟩
    · rintro ⟨k', ⟨hk', -⟩, hq⟩
      rwa [(cyclicDistanceCutWinding_eq_iff hδ).2 hq]
  rw [← isClosed_compl_iff, hset]
  exact hfin.isClosed_biUnion fun k' _ ↦
    (isClosed_image_cyclicDistanceCutLifts k').preimage continuous_subtypeVal

/-- **Two tuples of the cut are joined in the cut exactly when they have the same winding
number**, when every cut-off is less than `1 / 2`. -/
theorem joinedIn_cyclicDistanceCut_iff (hδ : ∀ i, δ i < 1 / 2) {q q' : Fin (m + 1) → FlatTorus 1}
    (hq : q ∈ cyclicDistanceCut δ) (hq' : q' ∈ cyclicDistanceCut δ) :
    JoinedIn (cyclicDistanceCut δ) q q' ↔
      cyclicDistanceCutWinding ⟨q, hq⟩ = cyclicDistanceCutWinding ⟨q', hq'⟩ := by
  constructor
  · -- The winding number is constant along a path in the cut.
    intro h
    obtain ⟨p⟩ := (joinedIn_iff_joined hq hq').1 h
    have := ((continuous_cyclicDistanceCutWinding hδ).comp
      p.continuous).isConst_of_preconnectedSpace 0 1
    simpa only [comp_apply, Path.source, Path.target] using this
  · -- Tuples of equal winding number are joined through the convex set of lifts.
    intro h
    obtain ⟨y, hy, rfl⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding ⟨q, hq⟩
    obtain ⟨y', hy', hy'q⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding ⟨q', hq'⟩
    rw [← h] at hy'
    simp only at hy'q
    rw [← hy'q]
    refine (((convex_cyclicDistanceCutLifts δ _).isPathConnected ⟨y, hy⟩).joinedIn y hy y'
      hy').map (f := (circleMk ∘ ·))
      (continuous_pi fun i ↦ continuous_circleMk.comp (continuous_apply i)).continuousOn
      |>.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact circleMk_comp_mem_cyclicDistanceCut hz

/-! ### The winding numbers that occur -/

/-- The partial sums `∑_{0 < l ≤ i} δ_l` step by `δᵢ`, closing up with `∑ δ`. -/
private theorem partialSum_sub_partialSum (i : Fin (m + 1)) :
    ((∑ l, if 0 < l ∧ l ≤ i then δ l else 0) -
        ∑ l, if 0 < l ∧ l ≤ i - 1 then δ l else 0) + (if i = 0 then ∑ l, δ l else 0) = δ i := by
  induction i using Fin.cases with
  | zero =>
    have h0 : (∑ l : Fin (m + 1), if 0 < l ∧ l ≤ 0 then δ l else 0) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun h ↦ lt_irrefl _ (h.1.trans_le h.2)
    have hlast : (∑ l : Fin (m + 1), if 0 < l ∧ l ≤ Fin.last m then δ l else 0) =
        ∑ l, δ l - δ 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := δ)]
      simp [Fin.succ_pos, Fin.le_last]
    rw [Fin.zero_sub_one_eq_last, ite_eq_left rfl, h0, hlast]
    ring
  | succ j =>
    rw [ite_eq_right (Fin.succ_ne_zero j), add_zero, Fin.succ_sub_one_eq_castSucc,
      ← Finset.sum_sub_distrib]
    have hδj : δ j.succ = ∑ l, if l = j.succ then δ l else 0 := by simp
    rw [hδj]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l = j.succ
    · have hj : ¬ j.succ ≤ j.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        omega
      simp [hl, Fin.succ_pos, hj]
    · have hj : l ≤ j.succ ↔ l ≤ j.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        simp only [Fin.ext_iff, Fin.val_succ] at hl
        omega
      simp [hl, hj]

/-- **The winding numbers that occur** are the integers `k` with `|k| ≤ ∑ᵢ δᵢ`, when the cut-offs
are nonnegative and less than `1 / 2`. -/
theorem exists_cyclicDistanceCutWinding_eq_iff (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2)
    (k : ℤ) :
    (∃ q : cyclicDistanceCut (X := FlatTorus 1) δ, cyclicDistanceCutWinding q = k) ↔
      |(k : ℝ)| ≤ ∑ i, δ i := by
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ abs_cyclicDistanceCutWinding_le q, fun hk ↦ ?_⟩
  -- Every step of the lift is the fraction `k / ∑ δ` of its cut-off.
  set S := ∑ i, δ i with hSdef
  let y : Fin (m + 1) → ℝ := fun i ↦ k / S * ∑ l, if 0 < l ∧ l ≤ i then δ l else 0
  have hy : y ∈ cyclicDistanceCutLifts δ k := by
    intro i
    rcases (Finset.sum_nonneg fun i _ ↦ hδ0 i : 0 ≤ S).eq_or_lt with hS | hS
    · -- If `∑ δ = 0`, then `k = 0` and the lift is constant.
      have hk0 : (k : ℝ) = 0 := abs_nonpos_iff.1 (hS ▸ hk)
      simp only [y, hk0, zero_div, zero_mul, sub_self, ite_self, add_zero, abs_zero]
      exact hδ0 i
    · have hstep : y i - y (i - 1) + (if i = 0 then (k : ℝ) else 0) = k / S * δ i := by
        have hS0 : S ≠ 0 := hS.ne'
        rw [← partialSum_sub_partialSum (δ := δ) i, ← hSdef]
        simp only [y]
        split_ifs
        · field_simp
        · ring
      rw [hstep, abs_mul, abs_div, abs_of_pos hS, abs_of_nonneg (hδ0 i)]
      exact mul_le_of_le_one_left (hδ0 i) ((div_le_one hS).2 hk)
  exact ⟨⟨_, circleMk_comp_mem_cyclicDistanceCut hy⟩,
    (cyclicDistanceCutWinding_eq_iff hδ).2 ⟨y, hy, rfl⟩⟩

/-- The winding number of a path component of the cut. -/
private def zerothHomotopyWinding (hδ : ∀ i, δ i < 1 / 2) :
    ZerothHomotopy (cyclicDistanceCut (X := FlatTorus 1) δ) → {k : ℤ // |(k : ℝ)| ≤ ∑ i, δ i} :=
  ZerothHomotopy.lift (fun q ↦ ⟨cyclicDistanceCutWinding q, abs_cyclicDistanceCutWinding_le q⟩)
    fun q q' p ↦ Subtype.ext <| (joinedIn_cyclicDistanceCut_iff hδ q.property q'.property).1 <|
      (joinedIn_iff_joined q.property q'.property).2 ⟨p⟩

private theorem bijective_zerothHomotopyWinding (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2) :
    Bijective (zerothHomotopyWinding hδ) := by
  refine ⟨fun a b hab ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · induction a with | mk q =>
    induction b with | mk q' =>
    simp only [zerothHomotopyWinding, ZerothHomotopy.lift_mk, Subtype.mk.injEq] at hab
    exact ZerothHomotopy.sound ((joinedIn_iff_joined q.property q'.property).1
      ((joinedIn_cyclicDistanceCut_iff hδ q.property q'.property).2 hab)).somePath
  · obtain ⟨q, hq⟩ := (exists_cyclicDistanceCutWinding_eq_iff hδ0 hδ k).2 hk
    exact ⟨ZerothHomotopy.mk q, Subtype.ext hq⟩

/-- **The path components of the distance cut of the flat circle** are indexed by the winding
numbers `k` with `|k| ≤ ∑ᵢ δᵢ`, when the cut-offs are nonnegative and less than `1 / 2`. -/
def cyclicDistanceCutZerothHomotopyEquiv (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2) :
    ZerothHomotopy (cyclicDistanceCut (X := FlatTorus 1) δ) ≃
      {k : ℤ // |(k : ℝ)| ≤ ∑ i, δ i} :=
  Equiv.ofBijective _ (bijective_zerothHomotopyWinding hδ0 hδ)

@[simp]
theorem cyclicDistanceCutZerothHomotopyEquiv_mk (hδ0 : ∀ i, 0 ≤ δ i) (hδ : ∀ i, δ i < 1 / 2)
    (q : cyclicDistanceCut (X := FlatTorus 1) δ) :
    (cyclicDistanceCutZerothHomotopyEquiv hδ0 hδ (ZerothHomotopy.mk q) : ℤ) =
      cyclicDistanceCutWinding q := by
  rw [cyclicDistanceCutZerothHomotopyEquiv, Equiv.ofBijective_apply, zerothHomotopyWinding,
    ZerothHomotopy.lift_mk]

end TauCeti.FlatTorus
