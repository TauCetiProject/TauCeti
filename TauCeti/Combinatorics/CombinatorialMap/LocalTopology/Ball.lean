/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Finite
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Balls of rooted maps

Let `M` be a combinatorial map, `ρ` one of its darts and `r : ℕ`. The *ball* `[M]_r` of `M` rooted
at `ρ` is the submap of `M` on the darts `M.ballDarts ρ r` of the edges with an endpoint at graph
distance `< r` from the vertex of `ρ`, rooted at `ρ`. In a locally finite map the submap at positive
radius is finite and connected, so it determines a finite rooted map `b : RootedMap`. The ball of
radius `0` has no edge and is the vertex map. The predicate `TauCeti.CombinatorialMap.IsBall` says
that `b` is this ball, and
**every locally finite map has exactly one ball of each radius at each root**
(`TauCeti.LocallyFiniteMap.existsUnique_isBall`). Two rooted maps are close in the local topology
when their balls of a large radius agree.

More generally, `M.IsRootedSubmap S ρ b` says that the submap of `M` on a set `S` of darts, rooted
at `ρ`, is the finite rooted map `b`. There is at most one such `b`, and there is one as soon as the
submap is finite and connected and `ρ ∈ S`.

The ball of radius `r` of a finite rooted map is again a finite rooted map: this is
`TauCeti.RootedMap.ball r`. It is computed on any representative of the class
(`TauCeti.RootedMap.ball_ofClass_mk_eq_iff`).

The balls of a map are **compatible**: for `r ≤ R`, the ball of radius `r` of the ball of radius `R`
is the ball of radius `r` (`TauCeti.RootedMap.ball_ball`). A finite rooted map with a root dart is
its own ball at every radius exceeding the eccentricity of its root vertex. The vertex map is its
own ball at every radius. Thus the balls of any finite rooted map are eventually the map itself
(`TauCeti.RootedMap.eventually_ball_eq_self`).

## Main definitions

* `TauCeti.CombinatorialMap.IsRootedSubmap`: a finite rooted map is the submap on a set of darts,
  rooted at a given dart.
* `TauCeti.CombinatorialMap.IsBall`: a finite rooted map is the ball of a given radius.
* `TauCeti.RootedMap.ball`: the ball of a finite rooted map.

## Main statements

* `TauCeti.CombinatorialMap.IsSubmapOn.isBall_apply_iff`: if a submap contains the ball darts of
  radius `r` around one of its darts, the submap and the map have equivalent finite rooted ball
  predicates at that dart and radius, using the image dart in the map.
* `TauCeti.CombinatorialMap.IsRootedSubmap.unique`: a rooted submap is unique.
* `TauCeti.CombinatorialMap.IsSubmapOn.exists_isRootedSubmap`: a finite connected submap is a finite
  rooted map at each of its darts.
* `TauCeti.CombinatorialMap.IsSubmapOn.isConnected_of_ballDarts`: balls of positive radius are
  connected.
* `TauCeti.LocallyFiniteMap.existsUnique_isBall`: in a locally finite map, balls exist and are
  unique.
* `TauCeti.RootedMap.ball_ofClass_eq_iff`, `TauCeti.RootedMap.ball_ofClass_mk_eq_iff`: the ball of a
  finite rooted map is the ball of its representatives.
* `TauCeti.RootedMap.ball_ofClass_eq_self_iff`: a rooted class is its own ball of radius `r` iff the
  ball darts of radius `r` are all the darts of its representative.
* `TauCeti.RootedMap.ball_zero`: the ball of radius `0` is the vertex map.
* `TauCeti.CombinatorialMap.IsRootedSubmap.ball_eq_iff`: the ball of a rooted submap that contains
  the ball darts of radius `r` is the ball of radius `r` of the map.
* `TauCeti.RootedMap.ball_ball`, `TauCeti.RootedMap.ball_ball_eq_ball_min`: compatibility of balls.
* `TauCeti.RootedMap.ball_ofClass_eq_self_of_eccent_lt`,
  `TauCeti.RootedMap.eventually_ball_eq_self`: a finite rooted map is its own ball of every large
  radius.

## References

* N. Curien, *Peeling random planar maps*, École d'Été de Probabilités de Saint-Flour XLIX (2019),
  Lecture Notes in Math. 2335, Springer, 2023, §2.1.2, pp. 31–32 (the ball `[m]_r` and the
  compatibility `[[m]_R]_r = [m]_r`).
-/

open Equiv Filter Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D} {S : Set D} {ρ : D} {r n : ℕ} {b b' : RootedMap}

/-! ### Rooted submaps -/

/-- The submap of `M` on the set `S` of darts, rooted at `ρ`, is the finite rooted map `b`. If `b`
is the vertex map, then `S` is empty, and there is no condition on `ρ`. Otherwise the
representative of `b` presents the submap on `S`, with its root sent to `ρ`. -/
def IsRootedSubmap (M : CombinatorialMap D) (S : Set D) (ρ : D) : RootedMap → Prop
  | .vertexMap => S = ∅
  | .ofClass (n := n) c => ∃ e : Fin (2 * (n + 1)) → D, M.IsSubmapOn S c.rep e ∧ e (rootDart n) = ρ

/-- The rooted submap on `S` is the vertex map iff `S` is empty. -/
@[simp]
theorem isRootedSubmap_vertexMap : M.IsRootedSubmap S ρ .vertexMap ↔ S = ∅ := Iff.rfl

/-- The rooted submap on `S` is the class `c` iff the representative of `c` presents the submap on
`S`, with its root sent to `ρ`. -/
theorem isRootedSubmap_ofClass {c : RootedClassOf n} :
    M.IsRootedSubmap S ρ (.ofClass c) ↔
      ∃ e : Fin (2 * (n + 1)) → D, M.IsSubmapOn S c.rep e ∧ e (rootDart n) = ρ := Iff.rfl

/-- The rooted submap on `S` is the class of a connected map `N` iff `N` presents the submap on `S`,
with its root sent to `ρ`: any representative of the class can be used. -/
theorem isRootedSubmap_ofClass_mk
    {N : {N : CombinatorialMap (Fin (2 * (n + 1))) // N.IsConnected}} :
    M.IsRootedSubmap S ρ (.ofClass (RootedClass.mk (rootDart n) N)) ↔
      ∃ e : Fin (2 * (n + 1)) → D, M.IsSubmapOn S N.val e ∧ e (rootDart n) = ρ := by
  obtain ⟨τ, hτ, hN⟩ := RootedClassOf.exists_transport_rep_mk N
  rw [isRootedSubmap_ofClass, ← hN]
  refine (τ.arrowCongr (Equiv.refl D)).exists_congr' fun e ↦ ?_
  simp [arrowCongr, hτ]

/-- **A rooted submap is unique**: at most one finite rooted map is the submap on `S` rooted at
`ρ`. -/
theorem IsRootedSubmap.unique (h : M.IsRootedSubmap S ρ b) (h' : M.IsRootedSubmap S ρ b') :
    b = b' := by
  rcases b with _ | @⟨n, c⟩ <;> rcases b' with _ | @⟨n', c'⟩
  · rfl
  · obtain ⟨e, he, -⟩ := isRootedSubmap_ofClass.1 h'
    exact absurd (he.range_eq.trans (isRootedSubmap_vertexMap.1 h)) (range_nonempty e).ne_empty
  · obtain ⟨e, he, -⟩ := isRootedSubmap_ofClass.1 h
    exact absurd (he.range_eq.trans (isRootedSubmap_vertexMap.1 h')) (range_nonempty e).ne_empty
  · obtain ⟨e, he, hρ⟩ := isRootedSubmap_ofClass.1 h
    obtain ⟨e', he', hρ'⟩ := isRootedSubmap_ofClass.1 h'
    obtain ⟨g, hg, hgM⟩ := he.exists_equiv he'
    obtain rfl : n = n' := by simpa using Fin.equiv_iff_eq.1 ⟨g⟩
    obtain rfl : c = c' := by
      refine RootedClassOf.eq_iff_exists_transport_rep_eq.2
        ⟨g, he'.injective ?_, transport_eq_iff.2 hgM⟩
      rw [hg, hρ, hρ']
    rfl

/-- **A finite connected submap is a finite rooted map** at each of its darts. -/
theorem IsSubmapOn.exists_isRootedSubmap {E : Type*} [Finite E] {N : CombinatorialMap E}
    {e : E → D} (h : M.IsSubmapOn S N e) (hN : N.IsConnected) (x : E) :
    ∃ b, M.IsRootedSubmap S (e x) b := by
  classical
  have : Nonempty E := ⟨x⟩
  have hcard := N.two_mul_edgeCount
  obtain ⟨n, hn⟩ : ∃ n, N.edgeCount = n + 1 :=
    Nat.exists_eq_add_one.2 (by rw [N.edgeCount_def]; exact N.α.orbitCount_pos)
  let f : E ≃ Fin (2 * (n + 1)) :=
    (Finite.equivFinOfCardEq (by rw [← hcard, hn])).setValue x (rootDart n)
  have hf : f x = rootDart n := setValue_eq _ _ _
  refine ⟨.ofClass (RootedClass.mk (rootDart n) ⟨N.transport f, by simpa⟩),
    isRootedSubmap_ofClass_mk.2 ⟨e ∘ f.symm, by simpa [comp_assoc] using h, ?_⟩⟩
  rw [comp_apply, ← hf, f.symm_apply_apply]

/-- The rooted submaps of a transported map are those of the original map, on the preimage of the
set of darts and rooted at the preimage of the root. -/
@[simp]
theorem isRootedSubmap_transport_iff {D' : Type*} (g : D ≃ D') {S : Set D'} {ρ : D'} :
    (M.transport g).IsRootedSubmap S ρ b ↔ M.IsRootedSubmap (g ⁻¹' S) (g.symm ρ) b := by
  rcases b with _ | c
  · rw [isRootedSubmap_vertexMap, isRootedSubmap_vertexMap,
      g.surjective.preimage_injective.eq_iff' preimage_empty]
  · simp only [isRootedSubmap_ofClass, isSubmapOn_transport_iff]
    exact ((Equiv.refl _).arrowCongr g.symm).exists_congr fun e ↦ by simp [arrowCongr]

/-- The rooted submaps of a submap are the rooted submaps of the map on the image of the set of
darts, rooted at the image of the root. -/
theorem IsSubmapOn.isRootedSubmap_image_iff {E : Type*} {N : CombinatorialMap E} {e : E → D}
    {T : Set E} {x : E} (h : M.IsSubmapOn S N e) :
    M.IsRootedSubmap (e '' T) (e x) b ↔ N.IsRootedSubmap T x b := by
  rcases b with _ | @⟨n, c⟩
  · rw [isRootedSubmap_vertexMap, isRootedSubmap_vertexMap, image_eq_empty]
  · rw [isRootedSubmap_ofClass, isRootedSubmap_ofClass]
    constructor
    · rintro ⟨g, hg, hgx⟩
      have hgr : range g ⊆ range e := by
        rw [hg.range_eq]
        exact image_subset_range e T
      obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 hgr
      refine ⟨f, (isSubmapOn_image_comp_iff h).1 hg, ?_⟩
      exact h.injective hgx
    · rintro ⟨f, hf, hfx⟩
      refine ⟨e ∘ f, (isSubmapOn_image_comp_iff h).2 hf, ?_⟩
      rw [comp_apply, hfx]

/-! ### Balls -/

/-- The finite rooted map `b` is the *ball* of radius `r` of `M` rooted at `ρ`: the submap on the
darts of the edges with an endpoint at distance `< r` from the vertex of `ρ`, rooted at `ρ`. For
`r = 0` there is no such dart, and `b` is the vertex map. -/
def IsBall (M : CombinatorialMap D) (ρ : D) (r : ℕ) (b : RootedMap) : Prop :=
  M.IsRootedSubmap (M.ballDarts ρ r) ρ b

/-- The ball of radius `r` is the rooted submap on the ball darts of radius `r`. -/
theorem isBall_iff : M.IsBall ρ r b ↔ M.IsRootedSubmap (M.ballDarts ρ r) ρ b := Iff.rfl

/-- The ball is the vertex map exactly for the radius `0`. -/
@[simp]
theorem isBall_vertexMap_iff : M.IsBall ρ r .vertexMap ↔ r = 0 := by
  rw [isBall_iff, isRootedSubmap_vertexMap, ballDarts_eq_empty_iff]

/-- A ball is unique. The map need not be locally finite, but then a ball may not exist. -/
theorem IsBall.unique (h : M.IsBall ρ r b) (h' : M.IsBall ρ r b') : b = b' :=
  (isBall_iff.1 h).unique (isBall_iff.1 h')

/-- The vertex map is the only ball of radius `0`. -/
@[simp]
theorem isBall_zero_iff : M.IsBall ρ 0 b ↔ b = .vertexMap :=
  ⟨fun h ↦ h.unique (isBall_vertexMap_iff.2 rfl),
    fun h ↦ h ▸ isBall_vertexMap_iff.2 rfl⟩

/-- The balls of a transported map are those of the original map. -/
@[simp]
theorem isBall_transport_iff {D' : Type*} (g : D ≃ D') {ρ : D'} :
    (M.transport g).IsBall ρ r b ↔ M.IsBall (g.symm ρ) r b := by
  simp [isBall_iff, ← preimage_comp]

/-- If the range of a submap presentation contains the ball darts of radius `r` around the image
of `x`, then a finite rooted map is the ball around `x` in the submap iff it is the ball around
its image in the ambient map. At radius `0`, the ball is the vertex map. -/
theorem IsSubmapOn.isBall_apply_iff {E : Type*} {N : CombinatorialMap E} {e : E → D} {x : E}
    (h : M.IsSubmapOn S N e) (hS : M.ballDarts (e x) r ⊆ S) :
    M.IsBall (e x) r b ↔ N.IsBall x r b := by
  rw [isBall_iff, isBall_iff, ← h.image_ballDarts hS]
  exact IsSubmapOn.isRootedSubmap_image_iff h

/-- **Balls of positive radius are connected**: a map that presents the submap on the ball darts of
radius `r > 0` is connected. The map `M` need be neither connected nor locally finite. -/
theorem IsSubmapOn.isConnected_of_ballDarts {E : Type*} {N : CombinatorialMap E} {e : E → D}
    (h : M.IsSubmapOn (M.ballDarts ρ r) N e) (hr : 0 < r) : N.IsConnected := by
  obtain ⟨x₀, hx₀⟩ : ρ ∈ range e := h.range_eq ▸ mem_ballDarts_self hr
  subst ρ
  rw [isConnected_iff_graph_connected, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨N.vertexOf x₀, N.vertexOf_surjective.forall.2 fun x ↦ ?_⟩
  have hx : e x ∈ M.ballDarts (e x₀) r := h.range_eq ▸ mem_range_self x
  have hd : M.rootDist (e x₀) (e x) ≤ r := by
    rcases mem_ballDarts_iff_rootDist_lt.1 hx with hx | hx
    · exact hx.le
    · have hstep : M.rootDist (e x₀) (e x) ≤ M.rootDist (e x₀) (M.α (e x)) + 1 := by
        simpa only [M.α_α] using M.rootDist_α_right_le (e x₀) (M.α (e x))
      exact hstep.trans ((ENat.add_one_le_iff' (ENat.natCast_ne_top r)).2 hx)
  apply N.rootDist_ne_top_iff.1
  rw [← h.rootDist_apply_eq_of_le Subset.rfl hd]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) hd

end CombinatorialMap

/-- **Balls exist and are unique**: a locally finite map has, at each root and for each radius,
exactly one ball. The map need not be connected. -/
theorem LocallyFiniteMap.existsUnique_isBall {D : Type*} (M : LocallyFiniteMap D) (ρ : D)
    (r : ℕ) : ∃! b : RootedMap, M.IsBall ρ r b := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ ↦ CombinatorialMap.IsBall.unique
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨.vertexMap, CombinatorialMap.isBall_vertexMap_iff.2 rfl⟩
  · have := (M.finite_ballDarts ρ r).to_subtype
    have h := M.isSubmapOn_submap (CombinatorialMap.mapsTo_α_ballDarts ρ r)
    exact h.exists_isRootedSubmap (h.isConnected_of_ballDarts hr)
      ⟨ρ, CombinatorialMap.mem_ballDarts_self hr⟩

/-- A map on a finite type of darts has, at each root and for each radius, exactly one ball. -/
theorem CombinatorialMap.existsUnique_isBall {D : Type*} [Finite D] (M : CombinatorialMap D)
    (ρ : D) (r : ℕ) : ∃! b : RootedMap, M.IsBall ρ r b := by
  simpa using M.toLocallyFiniteMap.existsUnique_isBall ρ r

/-! ### The ball of a finite rooted map -/

namespace RootedMap

variable {r n : ℕ} {b : RootedMap}

/-- The ball of radius `r` of a finite rooted map: that of its representative, rooted at the root
dart. The balls of the vertex map are the vertex map. -/
noncomputable def ball (r : ℕ) : RootedMap → RootedMap
  | vertexMap => vertexMap
  | ofClass (n := n) c => (c.rep.existsUnique_isBall (rootDart n) r).choose

/-- The balls of the vertex map are the vertex map. -/
@[simp]
theorem ball_vertexMap (r : ℕ) : ball r vertexMap = vertexMap := (rfl)

/-- The ball of radius `r` of a rooted class is `b` iff `b` is the ball of radius `r` of the
representative of the class at the root dart. -/
theorem ball_ofClass_eq_iff {c : RootedClassOf n} :
    ball r (.ofClass c) = b ↔ c.rep.IsBall (rootDart n) r b :=
  (c.rep.existsUnique_isBall (rootDart n) r).choose_eq_iff

/-- **The ball of a finite rooted map is computed on any representative.** -/
theorem ball_ofClass_mk_eq_iff
    {M : {M : CombinatorialMap (Fin (2 * (n + 1))) // M.IsConnected}} :
    ball r (.ofClass (CombinatorialMap.RootedClass.mk (rootDart n) M)) = b ↔
      M.val.IsBall (rootDart n) r b := by
  obtain ⟨τ, hτ, hM⟩ := RootedClassOf.exists_transport_rep_mk M
  rw [ball_ofClass_eq_iff, ← hM, CombinatorialMap.isBall_transport_iff, τ.symm_apply_eq.2 hτ.symm]

/-- The class of a connected map is its own ball of radius `r` iff the ball darts of radius `r` are
all the darts of the map. -/
theorem ball_ofClass_mk_eq_self_iff
    {M : {M : CombinatorialMap (Fin (2 * (n + 1))) // M.IsConnected}} :
    ball r (.ofClass (CombinatorialMap.RootedClass.mk (rootDart n) M)) =
        .ofClass (CombinatorialMap.RootedClass.mk (rootDart n) M) ↔
      M.val.ballDarts (rootDart n) r = univ := by
  rw [ball_ofClass_mk_eq_iff, CombinatorialMap.isBall_iff,
    CombinatorialMap.isRootedSubmap_ofClass_mk]
  constructor
  · rintro ⟨e, he, -⟩
    rw [← he.range_eq, (Finite.surjective_of_injective he.injective).range_eq]
  · intro h
    exact ⟨id, h ▸ M.val.isSubmapOn_univ, rfl⟩

/-- A rooted class is its own ball of radius `r` iff the ball darts of radius `r` are all the darts
of its representative. -/
theorem ball_ofClass_eq_self_iff {c : RootedClassOf n} :
    ball r (.ofClass c) = .ofClass c ↔ c.rep.ballDarts (rootDart n) r = univ := by
  simpa using ball_ofClass_mk_eq_self_iff (M := ⟨c.rep, c.isConnected_rep⟩)

/-- A rooted map with one edge is its own ball of every positive radius. -/
theorem ball_ofClass_eq_self_of_pos (c : RootedClassOf 0) (hr : 0 < r) :
    ball r (.ofClass c) = .ofClass c := by
  have h : rootDart 0 ∈ c.rep.ballDarts (rootDart 0) r := CombinatorialMap.mem_ballDarts_self hr
  refine ball_ofClass_eq_self_iff.2 (eq_univ_of_forall fun d ↦ ?_)
  -- The two darts are the root and its opposite dart.
  obtain rfl | rfl := Finite.eq_or_eq_of_card_le_two (Nat.card_fin 2).le
    (c.rep.α_free (rootDart 0)).symm d
  · exact h
  · exact CombinatorialMap.α_mem_ballDarts_iff.2 h

/-- The ball of radius `0` of a finite rooted map is the vertex map. -/
@[simp]
theorem ball_zero (b : RootedMap) : ball 0 b = vertexMap := by
  rcases b with _ | c
  · exact ball_vertexMap 0
  · exact ball_ofClass_eq_iff.2 (CombinatorialMap.isBall_zero_iff.2 rfl)

/-- The ball of a finite rooted map is the vertex map iff the radius is `0` or the map is the vertex
map. -/
@[simp]
theorem ball_eq_vertexMap_iff : ball r b = vertexMap ↔ r = 0 ∨ b = vertexMap := by
  rcases b with _ | c
  · exact iff_of_true (ball_vertexMap r) (Or.inr rfl)
  · rw [ball_ofClass_eq_iff, CombinatorialMap.isBall_vertexMap_iff, or_iff_left (by simp)]

/-- A finite rooted map that is its own ball of radius `r` is its own ball of every larger
radius. -/
theorem ball_eq_self_of_le {s : ℕ} (h : ball r b = b) (hrs : r ≤ s) : ball s b = b := by
  rcases b with _ | @⟨n, c⟩
  · simp
  · rw [ball_ofClass_eq_self_iff] at h ⊢
    exact Set.eq_univ_of_subset (CombinatorialMap.ballDarts_mono (M := c.rep) (rootDart n) hrs) h

/-- The class of a connected map is its own ball of every radius larger than the largest distance
from the root, the eccentricity of the root vertex. -/
theorem ball_ofClass_mk_eq_self_of_eccent_lt
    {M : {M : CombinatorialMap (Fin (2 * (n + 1))) // M.IsConnected}}
    (h : M.val.graph.eccent (M.val.vertexOf (rootDart n)) < r) :
    ball r (.ofClass (CombinatorialMap.RootedClass.mk (rootDart n) M)) =
      .ofClass (CombinatorialMap.RootedClass.mk (rootDart n) M) :=
  ball_ofClass_mk_eq_self_iff.2
    (CombinatorialMap.ballDarts_eq_univ_of_eccent_lt (M := M.val) (ρ := rootDart n) (r := r) h)

/-- A rooted class is its own ball of every radius larger than the largest distance from the root in
its representative, the eccentricity of the root vertex. -/
theorem ball_ofClass_eq_self_of_eccent_lt {c : RootedClassOf n}
    (h : c.rep.graph.eccent (c.rep.vertexOf (rootDart n)) < r) :
    ball r (.ofClass c) = .ofClass c := by
  simpa only [RootedClassOf.mk_rep] using
    ball_ofClass_mk_eq_self_of_eccent_lt (M := ⟨c.rep, c.isConnected_rep⟩) h

/-- **A finite rooted map is its own ball of every large enough radius.** -/
theorem eventually_ball_eq_self (b : RootedMap) : ∀ᶠ r in atTop, ball r b = b := by
  rcases b with _ | @⟨n, c⟩
  · exact Filter.Eventually.of_forall fun r ↦ ball_vertexMap r
  · have hne : c.rep.graph.eccent (c.rep.vertexOf (rootDart n)) ≠ ⊤ := by
      obtain ⟨v, hv⟩ := c.rep.graph.exists_edist_eq_eccent_of_finite
        (c.rep.vertexOf (rootDart n))
      rw [← hv]
      exact SimpleGraph.edist_ne_top_iff_reachable.2
        (c.isConnected_rep.graph_connected.preconnected _ v)
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hne
    filter_upwards [eventually_gt_atTop N] with r hr
    refine ball_ofClass_eq_self_of_eccent_lt ?_
    rw [← hN]
    exact_mod_cast hr

end RootedMap

/-! ### Compatibility of balls -/

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D} {S : Set D} {ρ : D} {r R : ℕ} {b b' : RootedMap}

/-- If the finite rooted map `b` is the submap of `M` on a set that contains the ball darts of
radius `r`, then the ball of radius `r` of `b` is the ball of radius `r` of `M`. -/
theorem IsRootedSubmap.ball_eq_iff (h : M.IsRootedSubmap S ρ b) (hS : M.ballDarts ρ r ⊆ S) :
    RootedMap.ball r b = b' ↔ M.IsBall ρ r b' := by
  rcases b with _ | @⟨n, c⟩
  · rw [isRootedSubmap_vertexMap] at h
    rw [RootedMap.ball_vertexMap]
    have hball : M.ballDarts ρ r = ∅ := Set.eq_empty_of_subset hS h
    rw [ballDarts_eq_empty_iff.1 hball, isBall_zero_iff, eq_comm]
  · obtain ⟨e, he, rfl⟩ := isRootedSubmap_ofClass.1 h
    rw [RootedMap.ball_ofClass_eq_iff]
    exact (he.isBall_apply_iff hS).symm

/-- If `b` is the ball of radius `R` of a map and `r ≤ R`, then the ball of radius `r` of `b` is the
ball of radius `r` of the map. The map need be neither connected nor locally finite. -/
theorem IsBall.isBall_ball (h : M.IsBall ρ R b) (hr : r ≤ R) :
    M.IsBall ρ r (RootedMap.ball r b) :=
  (IsRootedSubmap.ball_eq_iff (isBall_iff.1 h) (ballDarts_mono ρ hr)).1 rfl

end CombinatorialMap

namespace RootedMap

variable {r R : ℕ}

/-- **Compatibility of balls**: for `r ≤ R`, the ball of radius `r` of the ball of radius `R` of a
finite rooted map is its ball of radius `r`. -/
theorem ball_ball (h : r ≤ R) (b : RootedMap) : ball r (ball R b) = ball r b := by
  rcases b with _ | @⟨n, c⟩
  · simp
  · have hR : c.rep.IsBall (rootDart n) R (ball R (.ofClass c)) :=
      (ball_ofClass_eq_iff (r := R)).1 rfl
    exact ((ball_ofClass_eq_iff (r := r)).2 (hR.isBall_ball h)).symm

/-- The ball of radius `r` of the ball of radius `R` is the ball of the smaller of the two radii. -/
@[simp]
theorem ball_ball_eq_ball_min (r R : ℕ) (b : RootedMap) :
    ball r (ball R b) = ball (min r R) b := by
  rcases le_total r R with hrR | hRr
  · rw [min_eq_left hrR]
    exact ball_ball hrR b
  · rw [min_eq_right hRr]
    exact ball_eq_self_of_le (ball_ball le_rfl b) hRr

end RootedMap

end TauCeti
