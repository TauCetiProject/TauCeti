/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Network
public import TauCeti.Combinatorics.ElectricalNetwork.Harmonic
import TauCeti.Analysis.SierpinskiGasket.EdgeDecomposition

/-!
# Harmonic functions on the Sierpiński gasket

A function `f` on the plane is harmonic on the gasket (`IsHarmonic f`) when, for every level `m`,
it is harmonic in the level network `levelNetwork m` at every vertex of `V_m` outside the three
corners `V₀`. Because all edges of one level carry the same conductance, harmonicity at a vertex
`x` of level `m` says that the sum of the differences `f(y) - f(x)` over the neighbours `y` of
`x` in the level-`m` graph vanishes (`harmonicAt_levelNetwork_iff`). This is Kigami's
Definition 2.4 for the gasket; continuity on the gasket is not part of the definition and is
assumed separately where it is needed.

The harmonic functions form a linear space containing the constants, and harmonicity depends only
on the values on the set `V_*` of all vertices. On each level graph, which is connected, the
finite maximum principle and the uniqueness of the Dirichlet problem with boundary `V₀` apply:

* two harmonic functions with the same corner values agree on `V_*`
  (`IsHarmonic.eqOn_vertexSet`), and hence, by the density of `V_*`, on every attractor `K` on
  which both are continuous (`IsHarmonic.eqOn_of_isAttractor`);
* a harmonic function takes at every vertex, and when it is continuous on `K` at every point of
  `K`, a value between its least and its greatest corner value
  (`inf'_le_and_le_sup'_of_isHarmonic`).

The first coordinate of the plane is not harmonic (`not_isHarmonic_coord_zero`): at the midpoint
of the side opposite the first corner, its level-`1` neighbours have first coordinates summing to
`9/4`, not `4 · 3/4`.

## Main definitions

* `TauCeti.SierpinskiGasket.IsHarmonic`: harmonicity at the non-corner vertices of every level.

## Main results

* `TauCeti.SierpinskiGasket.IsHarmonic.eqOn_vertexSet`: uniqueness on `V_*` given corner values.
* `TauCeti.SierpinskiGasket.IsHarmonic.eqOn_of_isAttractor`: uniqueness on the gasket.
* `TauCeti.SierpinskiGasket.inf'_le_and_le_sup'_of_isHarmonic`: the maximum principle.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 2.4, Theorem 2.9, Lemma 4.6 and Theorem 4.7.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208.
-/

public section

open Set

namespace TauCeti.SierpinskiGasket

/-- A function on the plane is *harmonic* on the Sierpiński gasket when, for every level `m`, it
is harmonic in the level network `levelNetwork m` at every vertex of level `m` that is not one of
the three corners. -/
def IsHarmonic (f : Plane → ℝ) : Prop :=
  ∀ (m : ℕ) (x : ↥(vertices m)), x.val ∉ vertices 0 →
    (levelNetwork m).HarmonicAt (fun y ↦ f y) x

open Classical in
/-- **Harmonicity in a level network.** Since every edge of level `m` has the same conductance,
a function is harmonic in `levelNetwork m` at a vertex `x` exactly when the differences
`f(y) - f(x)` over the neighbours `y` of `x` in the level-`m` graph sum to zero. -/
theorem harmonicAt_levelNetwork_iff {m : ℕ} {f : ↥(vertices m) → ℝ} {x : ↥(vertices m)} :
    (levelNetwork m).HarmonicAt f x ↔
      ∑ y with s(x.val, y.val) ∈ edges m, (f y - f x) = 0 := by
  rw [ElectricalNetwork.harmonicAt_def]
  simp only [levelNetwork_cond, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, mul_eq_zero]
  simp

/-- Every constant function is harmonic. -/
@[simp]
theorem isHarmonic_const (c : ℝ) : IsHarmonic fun _ ↦ c :=
  fun m x _ ↦ (levelNetwork m).harmonicAt_const c x

/-- The sum of two harmonic functions is harmonic. -/
theorem IsHarmonic.add {f g : Plane → ℝ} (hf : IsHarmonic f) (hg : IsHarmonic g) :
    IsHarmonic (f + g) :=
  fun m x hx ↦ (hf m x hx).add (hg m x hx)

/-- The difference of two harmonic functions is harmonic. -/
theorem IsHarmonic.sub {f g : Plane → ℝ} (hf : IsHarmonic f) (hg : IsHarmonic g) :
    IsHarmonic (f - g) :=
  fun m x hx ↦ (hf m x hx).sub (hg m x hx)

/-- A scalar multiple of a harmonic function is harmonic. -/
theorem IsHarmonic.const_smul {f : Plane → ℝ} (hf : IsHarmonic f) (c : ℝ) :
    IsHarmonic (c • f) :=
  fun m x hx ↦ (hf m x hx).const_smul c

/-- A function is harmonic exactly when its negative is. -/
@[simp]
theorem isHarmonic_neg_iff {f : Plane → ℝ} : IsHarmonic (-f) ↔ IsHarmonic f :=
  forall₃_congr fun m _ _ ↦ (levelNetwork m).harmonicAt_neg_iff (f := fun y ↦ f y)

/-- Harmonicity depends only on the values on the set `V_*` of all vertices. -/
theorem IsHarmonic.congr {f g : Plane → ℝ} (hf : IsHarmonic f) (h : EqOn f g vertexSet) :
    IsHarmonic g := by
  intro m x hx
  have hfg : (fun y : ↥(vertices m) ↦ f y) = fun y : ↥(vertices m) ↦ g y :=
    funext fun y ↦ h (vertices_subset_vertexSet m y.property)
  exact hfg ▸ hf m x hx

/-! ### Uniqueness and the maximum principle on the vertices -/

/-- Every vertex of level `m` is joined in the level graph to a corner. -/
private theorem exists_corner_reachable (m : ℕ) (v : ↥(vertices m)) :
    ∃ b ∈ {y : ↥(vertices m) | y.val ∈ vertices 0}, (levelNetwork m).graph.Reachable v b :=
  ⟨⟨corner 0, corner_mem_vertices m 0⟩, mem_vertices_zero.2 ⟨0, rfl⟩,
    (connected_levelNetwork m).preconnected _ _⟩

/-- Two harmonic functions with the same values at the three corners agree on the vertices of
every level: on `V_m` both solve the Dirichlet problem of the connected network
`levelNetwork m` with boundary `V₀`. -/
theorem IsHarmonic.eqOn_vertices {f g : Plane → ℝ} (hf : IsHarmonic f) (hg : IsHarmonic g)
    (h : ∀ i, f (corner i) = g (corner i)) (m : ℕ) : EqOn f g (vertices m) := by
  intro x hx
  have hB : EqOn (fun y : ↥(vertices m) ↦ f y) (fun y ↦ g y) {y | y.val ∈ vertices 0} := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_vertices_zero.1 hy
    simp only [← hi, h]
  exact congrFun ((levelNetwork m).eq_of_eqOn_of_harmonicAt hB (hf m) (hg m)
    (exists_corner_reachable m)) ⟨x, hx⟩

/-- Two harmonic functions with the same values at the three corners agree on the set `V_*` of
all vertices. -/
theorem IsHarmonic.eqOn_vertexSet {f g : Plane → ℝ} (hf : IsHarmonic f) (hg : IsHarmonic g)
    (h : ∀ i, f (corner i) = g (corner i)) : EqOn f g vertexSet := by
  intro x hx
  obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
  exact hf.eqOn_vertices hg h m hm

/-- **Uniqueness of harmonic functions on the gasket.** Two harmonic functions that are
continuous on an attractor `K` of the Sierpiński system and have the same values at the three
corners agree on `K`, because `K` is the closure of `V_*`. -/
theorem IsHarmonic.eqOn_of_isAttractor {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    {f g : Plane → ℝ} (hf : IsHarmonic f) (hg : IsHarmonic g) (hfK : ContinuousOn f K)
    (hgK : ContinuousOn g K) (h : ∀ i, f (corner i) = g (corner i)) : EqOn f g K :=
  (hf.eqOn_vertexSet hg h).of_subset_closure hfK hgK (vertexSet_subset_of_isAttractor hK)
    (closure_vertexSet hK).ge

/-- **The maximum principle on the vertices.** At every vertex a harmonic function is at most
one of its corner values. -/
theorem IsHarmonic.exists_le_corner {f : Plane → ℝ} (hf : IsHarmonic f) {x : Plane}
    (hx : x ∈ vertexSet) : ∃ i, f x ≤ f (corner i) := by
  obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
  obtain ⟨b, hb, -, hle⟩ := (levelNetwork m).exists_mem_le_of_harmonicAt (f := fun y ↦ f y)
    ⟨x, hm⟩ (exists_corner_reachable m _) fun v _ hv ↦ hf m v hv
  obtain ⟨i, hi⟩ := mem_vertices_zero.1 (show b.val ∈ vertices 0 from hb)
  exact ⟨i, hi ▸ hle⟩

/-- **The minimum principle on the vertices.** At every vertex a harmonic function is at least
one of its corner values. -/
theorem IsHarmonic.exists_corner_le {f : Plane → ℝ} (hf : IsHarmonic f) {x : Plane}
    (hx : x ∈ vertexSet) : ∃ i, f (corner i) ≤ f x := by
  obtain ⟨i, hi⟩ := (isHarmonic_neg_iff.2 hf).exists_le_corner hx
  exact ⟨i, neg_le_neg_iff.1 hi⟩

/-- On the vertices, a harmonic function takes values between its least and its greatest corner
value. -/
theorem IsHarmonic.mapsTo_vertexSet {f : Plane → ℝ} (hf : IsHarmonic f) :
    MapsTo f vertexSet (Icc (Finset.univ.inf' Finset.univ_nonempty (f ∘ corner))
      (Finset.univ.sup' Finset.univ_nonempty (f ∘ corner))) := by
  intro x hx
  obtain ⟨i, hi⟩ := hf.exists_corner_le hx
  obtain ⟨j, hj⟩ := hf.exists_le_corner hx
  exact ⟨(Finset.inf'_le _ (Finset.mem_univ i)).trans hi,
    hj.trans (Finset.le_sup' (f ∘ corner) (Finset.mem_univ j))⟩

/-- **The maximum principle on the gasket.** A harmonic function continuous on an attractor `K`
of the Sierpiński system takes at every point of `K` a value between its least and its greatest
corner value. -/
theorem inf'_le_and_le_sup'_of_isHarmonic {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    {f : Plane → ℝ} (hf : IsHarmonic f) (hc : ContinuousOn f K) {x : Plane} (hx : x ∈ K) :
    Finset.univ.inf' Finset.univ_nonempty (f ∘ corner) ≤ f x ∧
      f x ≤ Finset.univ.sup' Finset.univ_nonempty (f ∘ corner) := by
  rw [← closure_vertexSet hK] at hc hx
  have h := hf.mapsTo_vertexSet.closure_of_continuousOn hc hx
  rwa [isClosed_Icc.closure_eq] at h

/-! ### The first coordinate is not harmonic -/

open Classical in
/-- A sum over the neighbours `y` of a vertex `x` in the level-`m` graph is a sum over the edges
of level `m` through `x`. -/
private theorem sum_neighbours_eq_sum_edges {m : ℕ} (x : ↥(vertices m)) (g : Plane → ℝ) :
    ∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, g y.val =
      ∑ e ∈ edges m with x.val ∈ e,
        Sym2.lift ⟨fun a b ↦ g a + g b - g x.val, fun _ _ ↦ by ring⟩ e := by
  refine Finset.sum_bij (fun y _ ↦ s(x.val, y.val)) (fun y hy ↦ ?_) (fun y _ z _ h ↦ ?_)
    (fun e he ↦ ?_) (fun y _ ↦ ?_)
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).2, Sym2.mem_mk_left _ _⟩
  · exact Subtype.ext (Sym2.congr_right.1 h)
  · obtain ⟨he, hx⟩ := Finset.mem_filter.1 he
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hx
    exact ⟨⟨b, mem_vertices_of_mem_edges he (Sym2.mem_mk_right _ _)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
  · simp

/-- The first coordinate of the midpoint of two corners. -/
private theorem midpoint_corner_apply_zero (i j : Fin 3) :
    midpoint ℝ (corner i) (corner j) 0 = (corner i 0 + corner j 0) / 2 := by
  rw [midpoint_eq_smul_add]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  norm_num
  ring

/-- Among the midpoints of two corners, only the two names of the midpoint of the side joining
`p₁` and `p₂` give that point. -/
private theorem midpoint_corner_one_two_eq_iff (i j : Fin 3) :
    midpoint ℝ (corner 1) (corner 2) = midpoint ℝ (corner i) (corner j) ↔
      i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 := by
  constructor
  · intro h
    have h₀ := congrArg (fun x : Plane ↦ x 0) h
    simp only [midpoint_corner_apply_zero, corner_apply_zero] at h₀
    fin_cases i <;> fin_cases j <;> norm_num at h₀ <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact midpoint_comm _ _

/-- **The first coordinate is not harmonic.** At the midpoint `q₀` of the side opposite the
first corner, of first coordinate `3/4`, the level-`1` neighbours `p₁`, `p₂`, `q₁`, `q₂` have
first coordinates `1`, `1/2`, `1/4`, `1/2`, whose sum `9/4` is not `4 · 3/4`. So a linear
function of the plane need not be harmonic on the gasket. -/
theorem not_isHarmonic_coord_zero : ¬IsHarmonic fun x : Plane ↦ x 0 := by
  classical
  intro h
  set q : Plane := midpoint ℝ (corner 1) (corner 2) with hq
  have hq₁ : q ∈ vertices 1 := by
    simpa only [cellMap_apply] using cellMap_mem_vertices_succ 1 (corner_mem_vertices 0 2)
  have hq₀ : q ∉ vertices 0 := by
    rw [mem_vertices_zero]
    rintro ⟨i, hi⟩
    have h₀ := congrArg (fun x : Plane ↦ x 0) hi
    simp only [hq, midpoint_corner_apply_zero, corner_apply_zero] at h₀
    fin_cases i <;> norm_num at h₀
  have hsum := harmonicAt_levelNetwork_iff.1 (h 1 ⟨q, hq₁⟩ hq₀)
  have he : edges 0 = Finset.univ.image fun i : Fin 3 ↦ s(corner i, corner (i + 1)) := by
    ext e
    simp
  rw [sum_neighbours_eq_sum_edges ⟨q, hq₁⟩ fun y ↦ y 0 - q 0, Finset.sum_filter,
    sum_edges_succ, Finset.sum_congr rfl fun i _ ↦ by
      rw [he, Finset.sum_image mk_corner_corner_add_one_injective.injOn]] at hsum
  simp only [Fin.sum_univ_three, Sym2.map_mk, Sym2.mem_iff, cellMap_apply, hq,
    midpoint_corner_one_two_eq_iff, Sym2.lift_mk, Fin.isValue] at hsum
  simp only [midpoint_corner_apply_zero, corner_apply_zero, midpoint_self] at hsum
  norm_num at hsum

end TauCeti.SierpinskiGasket
