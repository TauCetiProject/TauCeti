/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# Examples: convergence in distribution of plane trees

Worked cases of the two criteria for convergence in distribution on locally finite plane trees, the
truncation criterion `TauCeti.tendsto_integral_iff_truncate` and the grafting criterion
`TauCeti.tendsto_integral_of_le_liminf_graftSet`. All laws are point masses.

* Paths: the path with `n + 1` vertices converges to the ray. Both criteria apply. Every finite tree
  has mass `0` for the limit, while every path is finite, so convergence of the masses of the finite
  trees is not enough and the sets `𝕋(t, x)` are needed.
* Stars: the masses of all truncation cylinders at height `1` tend to `0`, and the point masses at
  the stars have no limit in distribution among the laws on locally finite plane trees.
* The complete binary tree has several rays. It lies in no `𝕋(t, x)` with `x ≠ []`, so the constant
  sequence of point masses at the ray satisfies both hypotheses of the grafting criterion on the
  masses for the point mass at the complete binary tree, without converging to it. Only the
  assumption that the limit law is carried by the trees with at most one ray fails, so this
  assumption cannot be dropped.
-/

public section

open MeasureTheory Filter TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal Topology BoundedContinuousFunction

namespace TauCeti.Examples.LocalConvergence

/-- The path with `n + 1` vertices. -/
def path : ℕ → PlaneTree Unit
  | 0 => .leaf ()
  | n + 1 => .node () [path n]

/-- The path with one vertex is a leaf. -/
theorem path_zero : path 0 = .leaf () := by
  rw [path]

/-- The path with `n + 2` vertices is a root whose only child carries the path with `n + 1`
vertices. -/
theorem path_succ (n : ℕ) : path (n + 1) = .node () [path n] := by
  rw [path]

/-- The star whose root has `n` children, all of them leaves. -/
def star (n : ℕ) : PlaneTree Unit := .node () (List.replicate n (.leaf ()))

/-- Unfolding `star`. -/
theorem star_eq (n : ℕ) : star n = .node () (List.replicate n (.leaf ())) := by
  rw [star]

/-- The complete `b`-ary tree, in which every vertex has `b` children. For `b = 1` it is the ray. -/
def regular (b : ℕ) : LocallyFiniteTree := prune fun _ ↦ b

/-- Unfolding `regular`. -/
theorem regular_eq (b : ℕ) : regular b = prune fun _ ↦ b := by
  rw [regular]

theorem size_path (n : ℕ) : (path n).size = n + 1 := by
  induction n with
  | zero => simp [path_zero]
  | succ n ih => simp [path_succ, ih, Nat.add_comm]

/-- The path with `n + 1` vertices and the ray have the same truncation at every height `h ≤ n`. -/
theorem truncate_path {h n : ℕ} (hn : h ≤ n) :
    (path n).toLocallyFinite.truncate h = (regular 1).truncate h := by
  induction h generalizing n with
  | zero => simp
  | succ h ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hroot : (path (n + 1)).toLocallyFinite.rootDegree = 1 := by simp [path_succ]
    have hroot' : (regular 1).rootDegree = 1 := by simp [regular_eq]
    have hchild : (path (n + 1)).toLocallyFinite.child 1 = (path n).toLocallyFinite :=
      path_succ n ▸ PlaneTree.child_toLocallyFinite_node () (ts := [path n]) (j := 0) (by simp)
    have hchild' : (regular 1).child 1 = regular 1 := child_prune_const (by simp)
    refine truncate_succ h _ |>.trans ?_ |>.trans (truncate_succ h _).symm
    congr 1
    refine List.ext_getElem (by simp [hroot, hroot']) fun i hi _ ↦ ?_
    obtain rfl : i = 0 := by simpa [hroot] using hi
    simp [hchild, hchild', ih (n := n) (by omega)]

/-! ### Paths converge to the ray -/

-- The paths converge to the ray in the local topology.
example : Tendsto (fun n ↦ (path n).toLocallyFinite) atTop (𝓝 (regular 1)) :=
  tendsto_nhds_iff_truncate.2 fun h ↦ (eventually_ge_atTop h).mono fun _ hn ↦ truncate_path hn

-- The truncation criterion: the masses of the truncation cylinders are eventually constant.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ T, g T ∂(Measure.dirac (path n).toLocallyFinite)) atTop
      (𝓝 (∫ T, g T ∂(Measure.dirac (regular 1)))) := by
  refine (tendsto_integral_iff_truncate _ _).2 (fun h t ↦ ?_) g
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop h).mono fun n hn ↦ ?_)
  by_cases ht : (regular 1).truncate h = t <;> simp [ht, truncate_path hn]

/-- The ray has at most one ray, since it has a single vertex in every generation. -/
theorem subsingleton_isRay_regular_one : {r | (regular 1).IsRay r}.Subsingleton := by
  intro r hr r' hr'
  funext n
  have hgen : {u | (regular 1).IsVertex u ∧ u.length = n}.encard ≤ 1 := by
    rw [← natCast_generationSize, regular_eq, generationSize_prune_const]
    simp
  exact Set.encard_le_one_iff_subsingleton.1 hgen ⟨hr.isVertex n, hr.length_apply n⟩
    ⟨hr'.isVertex n, hr'.length_apply n⟩

-- The grafting criterion: the mass of a finite tree is eventually `0`, and if the ray lies in the
-- set `𝕋(t, x)`, then so do all long enough paths.
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ T, g T ∂(Measure.dirac (path n).toLocallyFinite)) atTop
      (𝓝 (∫ T, g T ∂(Measure.dirac (regular 1)))) := by
  refine tendsto_integral_of_le_liminf_graftSet _ _ ?_ (fun t ↦ ?_) (fun t x _ _ ↦ ?_) g
  · simpa [ae_dirac_eq] using subsingleton_isRay_regular_one
  · have hray : regular 1 ≠ t.toLocallyFinite := fun h ↦ by
      have := h ▸ t.isFinite_toLocallyFinite
      simp [regular_eq] at this
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop t.size).mono fun n hn ↦ ?_)
    have hne : path n ≠ t := fun h ↦ by
      have := size_path n
      rw [h] at this
      omega
    simp [hray, hne]
  · rw [Measure.dirac_apply]
    by_cases hr : regular 1 ∈ t.toLocallyFinite.graftSet x
    · refine le_liminf_of_le (h := (eventually_gt_atTop t.height).mono fun n hn ↦ ?_)
      have hmem : (path n).toLocallyFinite ∈ t.toLocallyFinite.graftSet x := by
        rw [mem_graftSet_iff_forall_isVertex] at hr ⊢
        intro u hu hxu
        have hun := PlaneTree.length_le_height (PlaneTree.isVertex_toLocallyFinite.1 hu)
        rw [← hr u hu hxu,
          truncate_eq_truncate_iff.1 (truncate_path le_rfl) u (hun.trans_lt hn)]
      simp [hr, hmem]
    · simp [hr]

/-! ### Stars have no limit -/

/-- The mass of every truncation cylinder at height `1` tends to `0` along the point masses at the
stars: the root degree tends to infinity. -/
theorem tendsto_dirac_star_truncate_one (t : PlaneTree Unit) :
    Tendsto (fun n ↦ Measure.dirac (star n).toLocallyFinite
      {T : LocallyFiniteTree | T.truncate 1 = t}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop t.children.length).mono fun n hn ↦ ?_)
  have hne : (star n).toLocallyFinite.truncate 1 ≠ t := by
    rintro rfl
    simp [truncate_succ, star_eq] at hn
  simp [hne]

-- The point masses at the stars do not converge in distribution to any probability law.
example (μ₀ : Measure LocallyFiniteTree) [IsProbabilityMeasure μ₀] :
    ¬∀ g : LocallyFiniteTree →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ T, g T ∂(Measure.dirac (star n).toLocallyFinite)) atTop
        (𝓝 (∫ T, g T ∂μ₀)) := by
  intro h
  rw [tendsto_integral_iff_truncate] at h
  -- all the countably many cylinders at height `1` would be null for the limit
  have h0 (t : PlaneTree Unit) : μ₀ {T | T.truncate 1 = t} = 0 :=
    tendsto_nhds_unique (h 1 t) (tendsto_dirac_star_truncate_one t)
  have huniv : (⋃ t : PlaneTree Unit, {T : LocallyFiniteTree | T.truncate 1 = t}) = Set.univ :=
    Set.eq_univ_of_forall fun T ↦ Set.mem_iUnion.2 ⟨_, rfl⟩
  have := measure_iUnion_null h0
  rw [huniv, measure_univ] at this
  exact one_ne_zero this

/-! ### Several rays: the grafting criterion fails -/

/-- The complete binary tree is not obtained from a finite tree by grafting at an address other than
the root: a child of the root that is not an ancestor of the graft carries infinitely many
vertices. -/
theorem regular_two_notMem_graftSet {t : PlaneTree Unit} {x : List ℕ} (hx0 : x ≠ []) :
    regular 2 ∉ t.toLocallyFinite.graftSet x := by
  intro hmem
  rw [mem_graftSet_iff] at hmem
  obtain ⟨j, y, rfl⟩ := List.exists_cons_of_ne_nil hx0
  -- a child `k ≠ j` of the root, followed by a ray down to the height of `t`
  obtain ⟨k, hk1, hk2, hkj⟩ : ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ j ≠ k := by
    by_cases hj : j = 1
    exacts [⟨2, by omega⟩, ⟨1, by omega⟩]
  obtain ⟨r, hr⟩ := (regular 2).exists_isRay_iff.2 (by simp [regular_eq])
  have hchild : (regular 2).child k = regular 2 := child_prune_const ⟨hk1, hk2⟩
  have hvk : (regular 2).IsVertex (k :: r t.height) := by
    rw [isVertex_cons, hchild]
    exact ⟨hk1, by simpa [regular_eq] using hk2, hr.isVertex _⟩
  have hval : (regular 2).val (k :: r t.height) = 2 := by
    rw [regular_eq, isVertex_prune] at hvk
    rw [regular_eq, val_prune_apply, ite_eq_left hvk]
  have := hmem (k :: r t.height) (by simp [List.cons_prefix_cons, hkj])
  rw [hval, PlaneTree.val_toLocallyFinite,
    PlaneTree.degreeAt_eq_zero_of_height_le_length (by simp [hr.length_apply])] at this
  exact two_ne_zero this

-- With the point mass at the complete binary tree as the candidate limit, the constant sequence of
-- point masses at the ray satisfies both hypotheses of the grafting criterion on the masses, but it
-- does not converge to this law.
example :
    (∀ t : PlaneTree Unit, Tendsto (fun _ : ℕ ↦ Measure.dirac (regular 1) {t.toLocallyFinite}) atTop
      (𝓝 (Measure.dirac (regular 2) {t.toLocallyFinite}))) ∧
    (∀ t : PlaneTree Unit, ∀ x ∈ t.vertices, t.degreeAt x = 0 →
      Measure.dirac (regular 2) (t.toLocallyFinite.graftSet x) ≤
        atTop.liminf fun _ : ℕ ↦ Measure.dirac (regular 1) (t.toLocallyFinite.graftSet x)) ∧
    ¬∀ g : LocallyFiniteTree →ᵇ ℝ, Tendsto (fun _ : ℕ ↦ ∫ T, g T ∂(Measure.dirac (regular 1))) atTop
      (𝓝 (∫ T, g T ∂(Measure.dirac (regular 2)))) := by
  have hne (b : ℕ) (hb : b ≠ 0) (t : PlaneTree Unit) : regular b ≠ t.toLocallyFinite := fun h ↦ by
    have := h ▸ t.isFinite_toLocallyFinite
    exact hb (by simpa [regular_eq] using this)
  refine ⟨fun t ↦ ?_, fun t x _ _ ↦ ?_, fun h ↦ ?_⟩
  · simp [hne 1 one_ne_zero t, hne 2 two_ne_zero t]
  · by_cases hx0 : x = []
    · simp [hx0]
    · simp [regular_two_notMem_graftSet hx0]
  · rw [tendsto_integral_iff_truncate] at h
    -- the two trees differ at height `1`
    have h1 : (regular 1).truncate 1 ≠ (regular 2).truncate 1 := fun h ↦ by
      have := truncate_eq_truncate_iff.1 h [] (by simp)
      simp [regular_eq] at this
    simpa [h1] using h 1 ((regular 2).truncate 1)

end TauCeti.Examples.LocalConvergence
