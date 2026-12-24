/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalFilteredColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Comma
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Compact objects of quasicategories

Let `C` be a quasicategory with `κ`-filtered colimits, for a regular cardinal `κ`. An object `x` of
`C` is `κ`-compact when the functor `Map_C(x, -)` to spaces preserves `κ`-filtered colimits;
compact means `ℵ₀`-compact. We state this condition without the functor to spaces, through the left
fibration `C_{x/} ⟶ C` that this functor classifies.

For a diagram `p : K ⟶ C`, the simplicial set `K ×_C C_{x/}` (`SSet.comma p x`) is the total space
of the left fibration over `K` classified by `k ↦ Map_C(x, p k)`, and its weak homotopy type is the
colimit of this diagram of spaces. Let `q : K ⋆ Δ[0] ⟶ C` be a colimit cocone of `p`. A cocone of
spaces is a colimit cocone exactly when the inclusion of the total spaces of the corresponding left
fibrations is a weak homotopy equivalence, so `Map_C(x, -)` preserves the colimit of `p` exactly
when the map

  `K ×_C C_{x/} ⟶ (K ⋆ Δ[0]) ×_C C_{x/}`

induced by the inclusion of `K` is a weak homotopy equivalence. The vertex `x` is `κ`-compact
(`SSet.IsCardinalCompact`) when `C` has `κ`-filtered colimits (`SSet.HasCardinalFilteredColimits`)
and this holds for all colimit cocones of `κ`-filtered diagrams.

The target of this map has the homotopy type of `Map_C(x, colim p)`: its fibre over the cone point
is the left mapping space from `x` to the vertex of the cocone, and the inclusion of this fibre is
a weak homotopy equivalence (`SSet.coslice.isWeakHomotopyEquivalence_toComma`), since the inclusion
of the cone point into `K ⋆ Δ[0]` is right anodyne. Thus for a `κ`-compact `x` there is a weak
homotopy equivalence from `K ×_C C_{x/}`, the colimit of the spaces `Map_C(x, p k)`, to
`Map_C(x, colim p)` (`SSet.IsCardinalCompact.exists_isWeakHomotopyEquivalence_leftMappingSpace`).

The definition is made for every simplicial set `C` and every cardinal `κ`. As the existence of
`κ`-filtered colimits is part of it, a simplicial set without them has no `κ`-compact vertices.

## Main declarations

* `SSet.IsCardinalCompact x κ`: the vertex `x` is `κ`-compact.
* `SSet.IsCardinalCompact.of_le`: a `κ`-compact vertex is `κ'`-compact for `κ ≤ κ'`.
* `SSet.Edge.IsEquivalence.isCardinalCompact_iff`: compactness is invariant under equivalence.
* `SSet.IsCardinalCompact.exists_isWeakHomotopyEquivalence_leftMappingSpace`: the comparison of the
  colimit of the mapping spaces with the mapping space to the colimit.
* `SSet.IsCardinalCompact.exists_edge`: if a `κ`-compact vertex has an edge to the colimit of a
  `κ`-filtered diagram, it has an edge to a vertex of the diagram.
* `SSet.compactObjects C κ`: the full subcategory of `C` on the `κ`-compact vertices.
* `SSet.IsCardinalCompact.isCompactElement`: in the nerve of a small preorder, `ℵ₀`-compact vertices
  are compact elements in the sense of order theory.
* `SSet.IsCardinalCompact.finite_of_nerve_set`: in the nerve of the subsets of a type, ordered by
  inclusion, `ℵ₀`-compact vertices are finite subsets. In particular the subset `ℕ` of `ℕ` is not
  `ℵ₀`-compact (`SSet.not_isCardinalCompact_nerve_set_nat`).

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.3.4.5, Notation 5.3.4.6, Lemma 5.3.4.8 and
  Proposition 3.3.4.5.
* J. Lurie, *Kerodon*, Remark 9.2.5.19 (Tag 06MZ) and Corollary 7.4.3.14 (Tag 02VJ).
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe w u

namespace SSet

open modelCategoryQuillen

variable {C K : SSet.{u}} {κ κ' : Cardinal.{w}}

/-- A vertex `x` of a simplicial set `C` is *`κ`-compact* if `C` has `κ`-filtered colimits and, for
every diagram `p : K ⟶ C` indexed by a `κ`-filtered simplicial set `K` whose simplices form a
`w`-small type and every colimit cocone `q : K ⋆ Δ[0] ⟶ C` of `p`, the map
`K ×_C C_{x/} ⟶ (K ⋆ Δ[0]) ×_C C_{x/}` induced by the inclusion of `K` is a weak homotopy
equivalence.

The notion is meant for a regular cardinal `κ` and a quasicategory `C`. The projection
`C_{x/} ⟶ C` is then the left fibration classified by `Map_C(x, -)`, and the second condition says
that `Map_C(x, -)` preserves `κ`-filtered colimits. -/
class IsCardinalCompact (x : C _⦋0⦌) (κ : Cardinal.{w}) : Prop where
  /-- The simplicial set `C` has `κ`-filtered colimits. -/
  hasCardinalFilteredColimits : C.HasCardinalFilteredColimits κ
  /-- Mapping out of `x` preserves the colimits of `κ`-filtered diagrams. -/
  isWeakHomotopyEquivalence_map ⦃K : SSet.{u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] ⦃p : K ⟶ C⦄ ⦃c : (coslice p) _⦋0⦌⦄ (hc : coslice.IsColimit p c) :
    IsWeakHomotopyEquivalence
      (comma.map (b := x) (join.inl K Δ[0]) (coslice.objEquiv c).property)

/-- If a vertex `x` is `κ`-compact, then it is `κ'`-compact for every `κ' ≥ κ`, since every
`κ'`-filtered simplicial set is `κ`-filtered. -/
lemma IsCardinalCompact.of_le (x : C _⦋0⦌) [IsCardinalCompact x κ] (h : κ ≤ κ') :
    IsCardinalCompact x κ' where
  hasCardinalFilteredColimits :=
    have : C.HasCardinalFilteredColimits κ := hasCardinalFilteredColimits x
    .of_le C h
  isWeakHomotopyEquivalence_map K _ _ _ _ hc :=
    have := IsCardinalFiltered.of_le K h
    isWeakHomotopyEquivalence_map κ hc

/-- **Compactness is invariant under equivalence**: if `e : x ⟶ y` is an equivalence of a
quasicategory, then `x` is `κ`-compact exactly when `y` is. -/
theorem Edge.IsEquivalence.isCardinalCompact_iff [Quasicategory C] {x y : C _⦋0⦌} {e : Edge x y}
    (he : e.IsEquivalence) : IsCardinalCompact x κ ↔ IsCardinalCompact y κ :=
  ⟨fun _ ↦ ⟨IsCardinalCompact.hasCardinalFilteredColimits x, fun _ _ _ _ _ hc ↦
      (comma.isWeakHomotopyEquivalence_map_iff_of_isEquivalence he _ _).1
        (IsCardinalCompact.isWeakHomotopyEquivalence_map κ hc)⟩,
    fun _ ↦ ⟨IsCardinalCompact.hasCardinalFilteredColimits y, fun _ _ _ _ _ hc ↦
      (comma.isWeakHomotopyEquivalence_map_iff_of_isEquivalence he _ _).2
        (IsCardinalCompact.isWeakHomotopyEquivalence_map κ hc)⟩⟩

/-! ### Comparison of mapping spaces -/

section comparison

variable {p : K ⟶ C}

/-- For a cocone `c` under `p : K ⟶ C` in a quasicategory, with associated map
`q : K ⋆ Δ[0] ⟶ C`, the inclusion of the left mapping space from `x` to the vertex of `c`, as the
fibre of `(K ⋆ Δ[0]) ×_C C_{x/}` over the cone point, is right anodyne. -/
theorem coslice.rightAnodyneExtensions_toComma [Quasicategory C] (c : (coslice p) _⦋0⦌)
    (x : C _⦋0⦌) : rightAnodyneExtensions
      (leftMappingSpace.toComma (coslice.objEquiv c).val x (coslice.objEquiv_coe_app_inr c)) := by
  refine leftMappingSpace.rightAnodyneExtensions_toComma _ _ _ ?_
  rw [← eq_const_yonedaEquiv]
  exact join.rightAnodyneExtensions_inr K

/-- For a cocone `c` under `p : K ⟶ C` in a quasicategory, the simplicial set
`(K ⋆ Δ[0]) ×_C C_{x/}` has the weak homotopy type of the left mapping space from `x` to the vertex
of `c`: the inclusion of the fibre over the cone point is a weak homotopy equivalence. -/
theorem coslice.isWeakHomotopyEquivalence_toComma [Quasicategory C] (c : (coslice p) _⦋0⦌)
    (x : C _⦋0⦌) : IsWeakHomotopyEquivalence
      (leftMappingSpace.toComma (coslice.objEquiv c).val x (coslice.objEquiv_coe_app_inr c)) :=
  (rightAnodyneExtensions_le_anodyneExtensions _
    (coslice.rightAnodyneExtensions_toComma c x)).isWeakHomotopyEquivalence

namespace IsCardinalCompact

variable {x : C _⦋0⦌} [IsCardinalCompact x κ] [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
  [K.IsCardinalFiltered κ] {c : (coslice p) _⦋0⦌}

variable (κ)

include κ in
/-- **Mapping out of a compact object commutes with filtered colimits.** Let `x` be a `κ`-compact
vertex of a quasicategory `C` and `c` a colimit cocone of a `κ`-filtered diagram `p : K ⟶ C`, with
associated map `q : K ⋆ Δ[0] ⟶ C`. The simplicial set `(K ⋆ Δ[0]) ×_C C_{x/}` retracts onto its
fibre over the cone point, the left mapping space from `x` to the vertex of `c`, and the
restriction `K ×_C C_{x/} ⟶ Hom^L_C(x, colim p)` of such a retraction is a weak homotopy
equivalence. Its source is the total space of the left fibration over `K` with fibres
`Hom^L_C(x, p k)`. -/
theorem exists_isWeakHomotopyEquivalence_leftMappingSpace [Quasicategory C]
    (hc : coslice.IsColimit p c) :
    ∃ r : comma (coslice.objEquiv c).val x ⟶ (C.leftMappingSpace x ((coslice.π p).app _ c) : SSet),
      leftMappingSpace.toComma _ x (coslice.objEquiv_coe_app_inr c) ≫ r = 𝟙 _ ∧
        IsWeakHomotopyEquivalence
          (comma.map (b := x) (join.inl K Δ[0]) (coslice.objEquiv c).property ≫ r) := by
  let M : SSet.{u} := C.leftMappingSpace x ((coslice.π p).app _ c)
  let j : M ⟶ _ := leftMappingSpace.toComma _ x (coslice.objEquiv_coe_app_inr c)
  -- The fibre `M` is a Kan complex and its inclusion `j` is anodyne, so `j` has a retraction.
  have : HasLiftingProperty j (terminal.from M) := rightAnodyneExtensions_le_anodyneExtensions _
    (coslice.rightAnodyneExtensions_toComma c x) _ (mem_fibrations _)
  have sq : CommSq (𝟙 M) j (terminal.from M) (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  have hr : j ≫ sq.lift = 𝟙 _ := sq.fac_left
  -- The retraction is a weak homotopy equivalence by two out of three.
  have : IsWeakHomotopyEquivalence j := coslice.isWeakHomotopyEquivalence_toComma c x
  have : IsWeakHomotopyEquivalence (j ≫ sq.lift) := by rw [hr]; infer_instance
  have := IsWeakHomotopyEquivalence.of_precomp j sq.lift
  have := isWeakHomotopyEquivalence_map (x := x) κ hc
  exact ⟨sq.lift, hr, inferInstance⟩

include κ in
/-- If a `κ`-compact vertex `x` has an edge to the vertex of a colimit cocone of a `κ`-filtered
diagram `p : K ⟶ C`, then it has an edge to `p k` for some vertex `k` of `K`. -/
theorem exists_edge (hc : coslice.IsColimit p c) (e : C.Edge x ((coslice.π p).app _ c)) :
    ∃ k : K _⦋0⦌, Nonempty (C.Edge x (p.app _ k)) := by
  have := isWeakHomotopyEquivalence_map (x := x) κ hc
  have : (comma (coslice.objEquiv c).val x).Nonempty :=
    comma.nonempty_iff.2 ⟨_, ⟨e.ofEq rfl (coslice.objEquiv_coe_app_inr c).symm⟩⟩
  exact comma.nonempty_iff.1 (IsWeakHomotopyEquivalence.nonempty
    (comma.map (b := x) (join.inl K Δ[0]) (coslice.objEquiv c).property))

end IsCardinalCompact

end comparison

/-! ### The full subcategory of compact objects -/

section compactObjects

variable (C κ)

/-- The full subcategory of a simplicial set `C`, typically a quasicategory with `κ`-filtered
colimits, on its `κ`-compact vertices. It is empty if `C` does not have `κ`-filtered colimits. -/
def compactObjects : C.Subcomplex :=
  C.fullEnhancedSubcategory (IsCardinalCompact · κ)

/-- The subcomplex `C.compactObjects κ` is the full subcategory on the `κ`-compact vertices. -/
lemma compactObjects_eq :
    C.compactObjects κ = C.fullEnhancedSubcategory (IsCardinalCompact · κ) :=
  (rfl)

variable {C κ}

/-- A vertex belongs to the full subcategory of `κ`-compact objects exactly when it is
`κ`-compact. -/
@[simp]
lemma mem_compactObjects_obj_zero_iff (x : C _⦋0⦌) :
    x ∈ (C.compactObjects κ).obj (op ⦋0⦌) ↔ IsCardinalCompact x κ :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ x

/-- An `n`-simplex belongs to the full subcategory of `κ`-compact objects exactly when each of its
`n + 1` vertices is `κ`-compact. -/
lemma mem_compactObjects_obj_iff {n : ℕ} (s : C _⦋n⦌) :
    s ∈ (C.compactObjects κ).obj _ ↔
      ∀ i : Fin (n + 1), IsCardinalCompact (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s) κ :=
  mem_fullEnhancedSubcategory_obj_iff_forall_fin _ s

/-- The `κ`-compact objects of a quasicategory form a quasicategory. -/
instance [Quasicategory C] : Quasicategory (C.compactObjects κ : SSet) :=
  inferInstanceAs (Quasicategory (C.fullEnhancedSubcategory _ : SSet))

/-- For `κ ≤ κ'`, the `κ`-compact objects are among the `κ'`-compact objects. -/
lemma compactObjects_mono (h : κ ≤ κ') : C.compactObjects κ ≤ C.compactObjects κ' :=
  fullEnhancedSubcategory_mono fun x (_ : IsCardinalCompact x κ) ↦ .of_le x h

variable (C κ) in
/-- The `κ`-compact vertices of a quasicategory are closed under equivalences. -/
lemma isClosedUnderEquivalences_isCardinalCompact [Quasicategory C] :
    IsClosedUnderEquivalences fun x : C _⦋0⦌ ↦ IsCardinalCompact x κ :=
  isClosedUnderEquivalences_iff.2 fun _ _ _ he ↦ he.isCardinalCompact_iff.1

end compactObjects

/-! ### Nerves of preorders -/

section Preorder

variable {P : Type u} [Preorder P]

/-- Let `x` be an element of a preorder `P` which is `κ`-compact in the nerve of `P`, and let `s` be
a `w`-small subset of `P` that is `κ`-directed, in the sense that its subsets with fewer than `κ`
elements are bounded above in `s`. If `x` lies below a least upper bound of `s`, then `x` lies below
an element of `s`. -/
theorem IsCardinalCompact.exists_le_of_isLUB {x b : P}
    [(nerve P).IsCardinalCompact (nerveEquiv.symm x) κ] {s : Set P} [Small.{w} s]
    (hs : ∀ t : Set s, HasCardinalLT t κ → BddAbove t) (hb : IsLUB s b) (hxb : x ≤ b) :
    ∃ a ∈ s, x ≤ a := by
  have := isCardinalFiltered_nerve_iff.2 hs
  let ι := nerveMap (Subtype.val_monotone (· ∈ s)).functor
  have hι := nerve.range_nerveMap_subtype s
  obtain ⟨c, hc⟩ := (coslice.exists_isColimit_iff_exists_isLUB ι).2 ⟨b, hι.symm ▸ hb⟩
  have hc' := (coslice.isColimit_iff_isLUB ι c).1 hc
  rw [hι] at hc'
  obtain ⟨k, ⟨e⟩⟩ := exists_edge (x := (nerveEquiv.symm x : (nerve P) _⦋0⦌)) κ hc
    ((nerve.edgeMk (homOfLE (hxb.trans (hb.2 hc'.1)))).ofEq rfl (Equiv.symm_apply_apply _ _))
  have hk := (nerve.homEquiv e).le
  exact ⟨_, hι.subset ⟨k, rfl⟩, by simpa using hk⟩

/-- Let `x` be an element of a preorder `P` which is `ℵ₀`-compact in the nerve of `P`. If `x` lies
below a least upper bound of a nonempty directed `w`-small subset `s` of `P`, then `x` lies below an
element of `s`. -/
theorem IsCardinalCompact.exists_le_of_directedOn {x b : P}
    [(nerve P).IsCardinalCompact (nerveEquiv.symm x) Cardinal.aleph0.{w}] {s : Set P} [Small.{w} s]
    (hne : s.Nonempty) (hs : DirectedOn (· ≤ ·) s) (hb : IsLUB s b) (hxb : x ≤ b) :
    ∃ a ∈ s, x ≤ a := by
  have := hne.to_subtype
  have := hs.isDirectedOrder
  refine exists_le_of_isLUB (κ := Cardinal.aleph0.{w}) (fun t ht ↦ ?_) hb hxb
  have := (hasCardinalLT_aleph0_iff t).1 ht
  exact t.toFinite.bddAbove

/-- An element of a `w`-small preorder `P` which is `ℵ₀`-compact in the nerve of `P` is a compact
element of `P` in the sense of order theory. -/
theorem IsCardinalCompact.isCompactElement [Small.{w} P] (x : P)
    [(nerve P).IsCardinalCompact (nerveEquiv.symm x) Cardinal.aleph0.{w}] : IsCompactElement x :=
  fun _ _ hne hs hb hxb ↦ exists_le_of_directedOn hne hs hb hxb

/-- In the nerve of the subsets of a type `α`, ordered by inclusion, every `ℵ₀`-compact vertex is a
finite subset. -/
theorem IsCardinalCompact.finite_of_nerve_set {α : Type u} (t : Set α)
    [(nerve (Set α)).IsCardinalCompact (nerveEquiv.symm t) Cardinal.aleph0.{w}] : t.Finite := by
  by_contra ht
  -- For an infinite sequence `f` in `t`, the set `t` is the increasing union of its subsets
  -- `t \ {f n, f (n + 1), …}`, none of which is `t`.
  let f := Set.Infinite.natEmbedding t ht
  let S (n : ℕ) : Set α := {y ∈ t | ∀ m, n ≤ m → (f m : α) ≠ y}
  have hS : Monotone S := fun _ _ h _ hy ↦ ⟨hy.1, fun k hk ↦ hy.2 k (h.trans hk)⟩
  have hlub : IsLUB (Set.range S) t := by
    refine ⟨?_, fun b hb y hy ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩ y hy
      exact hy.1
    · by_cases h : ∃ n, (f n : α) = y
      · obtain ⟨n, rfl⟩ := h
        exact hb ⟨n + 1, rfl⟩ ⟨hy, fun m hm h ↦ by
          have := f.injective (Subtype.ext h)
          lia⟩
      · exact hb ⟨0, rfl⟩ ⟨hy, fun m _ h' ↦ h ⟨m, h'⟩⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_le_of_directedOn (Set.range_nonempty S)
    (directedOn_range.2 hS.directed_le) hlub le_rfl
  exact (hn (f n).property).2 n le_rfl rfl

/-- The set of all natural numbers is not an `ℵ₀`-compact vertex of the nerve of the subsets of
`ℕ`, ordered by inclusion: it is the directed union of its finite subsets, none of which contains
it. This nerve has `ℵ₀`-filtered colimits, since every family of subsets has a union
(`SSet.hasCardinalFilteredColimits_nerve_iff`), so it is their preservation that fails. -/
theorem not_isCardinalCompact_nerve_set_nat :
    ¬ (nerve (Set ℕ)).IsCardinalCompact (nerveEquiv.symm Set.univ) Cardinal.aleph0.{w} :=
  fun _ ↦ Set.infinite_univ (IsCardinalCompact.finite_of_nerve_set.{w} (Set.univ : Set ℕ))

end Preorder

end SSet
