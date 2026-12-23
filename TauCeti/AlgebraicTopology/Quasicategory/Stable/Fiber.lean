/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.TwoPoints
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Square

/-!
# Fibres and cofibres in a stable quasicategory

A square `τ` in a simplicial set
```
x --f--> y
|        |
v        v g
o -----> z
```
with a zero vertex `o` is a cofibre square of the edge `f` if it is a pushout square
(`SSet.IsCofiberSquare f τ`), and a fibre square of the edge `g` if it is a pullback square
(`SSet.IsFiberSquare g τ`). In a stable quasicategory the two conditions agree
(`SSet.isFiberSquare_iff_isCofiberSquare`): `z` is the cofibre of `f` exactly when `x` is the
fibre of `g`.

In a stable quasicategory every edge has a fibre and a cofibre square through any given zero
vertex. We choose such squares, and write `SSet.Edge.fiber g ho` and
`SSet.Edge.cofiber f ho` for their new corners.

## Main results

* `SSet.Edge.exists_isPushoutSquare`, `SSet.Edge.exists_isPullbackSquare`: in a stable
  quasicategory, two edges with a common source, respectively a common target, are two edges of a
  pushout, respectively a pullback square.
* `SSet.IsCofiberSquare.exists_iso`, `SSet.IsFiberSquare.exists_iso`: the cofibre of `f`, together
  with the edge from `y`, and the fibre of `g`, together with the edge to `y`, are unique up to
  isomorphism in the homotopy category.

## Implementation notes

The squares of `SSet.IsCofiberSquare` and `SSet.IsFiberSquare` have the same shape, with the zero
vertex at `(0, 1)`, so that one square can serve for both. The zero vertex is not fixed by these
conditions; the uniqueness statements compare squares with the same zero vertex.

## References

* J. Lurie, *Higher Algebra*, §1.1.1 and §1.1.2.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory slice

variable {C : SSet.{u}} {x y z o : C _⦋0⦌}

/-- A square is a cofibre square of the edge `f : x ⟶ y` if its edge from `(0, 0)` to `(1, 0)` is
`f`, its vertex `(0, 1)` is a zero vertex, and it is a pushout square. Its vertex `(1, 1)` is then
a cofibre of `f`. -/
structure IsCofiberSquare (f : C.Edge x y) (τ : Δ[1] ⊗ Δ[1] ⟶ C) : Prop where
  /-- The edge from `(0, 0)` to `(1, 0)` is the given edge. -/
  edgeFst_zero_edge : (square.edgeFst τ 0).edge = f.edge
  /-- The vertex `(0, 1)` is a zero vertex. -/
  isZeroVertex : C.IsZeroVertex (square.vertex τ 0 1)
  /-- The square is a pushout square. -/
  isPushoutSquare : IsPushoutSquare τ

/-- A square is a fibre square of the edge `g : y ⟶ z` if its edge from `(1, 0)` to `(1, 1)` is
`g`, its vertex `(0, 1)` is a zero vertex, and it is a pullback square. Its vertex `(0, 0)` is
then a fibre of `g`. -/
structure IsFiberSquare (g : C.Edge y z) (τ : Δ[1] ⊗ Δ[1] ⟶ C) : Prop where
  /-- The edge from `(1, 0)` to `(1, 1)` is the given edge. -/
  edgeSnd_one_edge : (square.edgeSnd τ 1).edge = g.edge
  /-- The vertex `(0, 1)` is a zero vertex. -/
  isZeroVertex : C.IsZeroVertex (square.vertex τ 0 1)
  /-- The square is a pullback square. -/
  isPullbackSquare : IsPullbackSquare τ

/-- In a stable quasicategory, a square is a fibre square of its edge from `(1, 0)` to `(1, 1)`
exactly when it is a cofibre square of its edge from `(0, 0)` to `(1, 0)`. -/
theorem isFiberSquare_iff_isCofiberSquare [Quasicategory C] [IsStable C] (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsFiberSquare (square.edgeSnd τ 1) τ ↔ IsCofiberSquare (square.edgeFst τ 0) τ :=
  ⟨fun h ↦ ⟨rfl, h.isZeroVertex,
      (IsStable.isPullbackSquare_iff_isPushoutSquare τ).1 h.isPullbackSquare⟩,
    fun h ↦ ⟨rfl, h.isZeroVertex,
      (IsStable.isPullbackSquare_iff_isPushoutSquare τ).2 h.isPushoutSquare⟩⟩

private lemma exists_iso_comp_aux {v w w' v' a a' : C _⦋0⦌} {g : C.Edge v w} {g' : C.Edge v w'}
    {l : C.Edge v' a} {l' : C.Edge v' a'} (hg : l.edge = g.edge) (hg' : l'.edge = g'.edge)
    (i : mk a ≅ mk a') (h : homMk l ≫ i.hom = homMk l') :
    ∃ j : mk w ≅ mk w', homMk g ≫ j.hom = homMk g' := by
  obtain rfl : a = w := by rw [← l.tgt_eq, hg, g.tgt_eq]
  obtain rfl : a' = w' := by rw [← l'.tgt_eq, hg', g'.tgt_eq]
  obtain rfl : v' = v := by rw [← l.src_eq, hg, g.src_eq]
  obtain rfl : l = g := Edge.ext hg
  obtain rfl : l' = g' := Edge.ext hg'
  exact ⟨i, h⟩

private lemma exists_iso_comp_aux' {v w w' v' a a' : C _⦋0⦌} {g : C.Edge w v} {g' : C.Edge w' v}
    {l : C.Edge a v'} {l' : C.Edge a' v'} (hg : l.edge = g.edge) (hg' : l'.edge = g'.edge)
    (i : mk a ≅ mk a') (h : i.hom ≫ homMk l' = homMk l) :
    ∃ j : mk w ≅ mk w', j.hom ≫ homMk g' = homMk g := by
  obtain rfl : a = w := by rw [← l.src_eq, hg, g.src_eq]
  obtain rfl : a' = w' := by rw [← l'.src_eq, hg', g'.src_eq]
  obtain rfl : v' = v := by rw [← l.tgt_eq, hg, g.tgt_eq]
  obtain rfl : l = g := Edge.ext hg
  obtain rfl : l' = g' := Edge.ext hg'
  exact ⟨i, h⟩

namespace IsCofiberSquare

variable {f : C.Edge x y} {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}

/-- The vertex `(0, 0)` of a cofibre square of `f : x ⟶ y` is `x`. -/
lemma vertex_zero_zero (h : IsCofiberSquare f τ) : square.vertex τ 0 0 = x := by
  rw [← (square.edgeFst τ 0).src_eq, h.edgeFst_zero_edge, f.src_eq]

/-- The vertex `(1, 0)` of a cofibre square of `f : x ⟶ y` is `y`. -/
lemma vertex_one_zero (h : IsCofiberSquare f τ) : square.vertex τ 1 0 = y := by
  rw [← (square.edgeFst τ 0).tgt_eq, h.edgeFst_zero_edge, f.tgt_eq]

/-- The edge from `y` to the cofibre of `f : x ⟶ y` in a cofibre square. -/
noncomputable def toCofiber (h : IsCofiberSquare f τ) : C.Edge y (square.vertex τ 1 1) :=
  (square.edgeSnd τ 1).ofEq h.vertex_one_zero rfl

/-- The simplex underlying `SSet.IsCofiberSquare.toCofiber`. -/
@[simp]
lemma toCofiber_edge (h : IsCofiberSquare f τ) : h.toCofiber.edge = (square.edgeSnd τ 1).edge :=
  (rfl)

/-- In a stable quasicategory, a cofibre square of `f` is a fibre square of the edge to the
cofibre. -/
lemma isFiberSquare [Quasicategory C] [IsStable C] (h : IsCofiberSquare f τ) :
    IsFiberSquare h.toCofiber τ :=
  ⟨h.toCofiber_edge.symm, h.isZeroVertex,
    (IsStable.isPullbackSquare_iff_isPushoutSquare τ).2 h.isPushoutSquare⟩

/-- **Uniqueness of cofibres**: two cofibre squares of `f : x ⟶ y` with the same zero vertex have
isomorphic cofibres in the homotopy category, compatibly with the edges from `y`. -/
theorem exists_iso [Quasicategory C] (h : IsCofiberSquare f τ) (h' : IsCofiberSquare f τ')
    (ho : square.vertex τ 0 1 = square.vertex τ' 0 1) :
    ∃ i : HomotopyCategory.mk (square.vertex τ 1 1) ≅ HomotopyCategory.mk (square.vertex τ' 1 1),
      homMk h.toCofiber ≫ i.hom = homMk h'.toCofiber := by
  have hc' := square.corners_def τ'
  have hc : square.corners τ = boundary.descOne (square.vertex τ' 1 0) (square.vertex τ' 0 1) :=
    (square.corners_def τ).trans (by rw [ho, h.vertex_one_zero, ← h'.vertex_one_zero])
  obtain ⟨φ⟩ := slice.nonempty_iso_of_leg_edge_eq (a := square.toSlice hc)
    (b := square.toSlice hc')
    h'.isZeroVertex.isTerminalVertex (by
      exact (square.leg_toSlice_ι_one hc).trans ((h.edgeFst_zero_edge.trans
        h'.edgeFst_zero_edge.symm).trans (square.leg_toSlice_ι_one hc').symm))
  let ψ := under.isoOfIsInitialVertex φ
    ((square.isInitialVertex_toUnder_iff hc).2 h.isPushoutSquare)
    ((square.isInitialVertex_toUnder_iff hc').2 h'.isPushoutSquare)
  exact exists_iso_comp_aux ((square.leg_toUnder_ι_one hc).trans h.toCofiber_edge.symm)
    ((square.leg_toUnder_ι_one hc').trans h'.toCofiber_edge.symm)
    ((mapHomotopyCategory (coslice.π _)).mapIso ψ)
    (coslice.homMk_leg_comp_mapHomotopyCategory_map ψ.hom _)

end IsCofiberSquare

namespace IsFiberSquare

variable {g : C.Edge y z} {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}

/-- The vertex `(1, 0)` of a fibre square of `g : y ⟶ z` is `y`. -/
lemma vertex_one_zero (h : IsFiberSquare g τ) : square.vertex τ 1 0 = y := by
  rw [← (square.edgeSnd τ 1).src_eq, h.edgeSnd_one_edge, g.src_eq]

/-- The vertex `(1, 1)` of a fibre square of `g : y ⟶ z` is `z`. -/
lemma vertex_one_one (h : IsFiberSquare g τ) : square.vertex τ 1 1 = z := by
  rw [← (square.edgeSnd τ 1).tgt_eq, h.edgeSnd_one_edge, g.tgt_eq]

/-- The edge from the fibre of `g : y ⟶ z` to `y` in a fibre square. -/
noncomputable def fromFiber (h : IsFiberSquare g τ) : C.Edge (square.vertex τ 0 0) y :=
  (square.edgeFst τ 0).ofEq rfl h.vertex_one_zero

/-- The simplex underlying `SSet.IsFiberSquare.fromFiber`. -/
@[simp]
lemma fromFiber_edge (h : IsFiberSquare g τ) : h.fromFiber.edge = (square.edgeFst τ 0).edge :=
  (rfl)

/-- In a stable quasicategory, a fibre square of `g` is a cofibre square of the edge from the
fibre. -/
lemma isCofiberSquare [Quasicategory C] [IsStable C] (h : IsFiberSquare g τ) :
    IsCofiberSquare h.fromFiber τ :=
  ⟨h.fromFiber_edge.symm, h.isZeroVertex,
    (IsStable.isPullbackSquare_iff_isPushoutSquare τ).1 h.isPullbackSquare⟩

/-- **Uniqueness of fibres**: two fibre squares of `g : y ⟶ z` with the same zero vertex have
isomorphic fibres in the homotopy category, compatibly with the edges to `y`. -/
theorem exists_iso [Quasicategory C] (h : IsFiberSquare g τ)
    (h' : IsFiberSquare g τ') (ho : square.vertex τ 0 1 = square.vertex τ' 0 1) :
    ∃ i : HomotopyCategory.mk (square.vertex τ 0 0) ≅ HomotopyCategory.mk (square.vertex τ' 0 0),
      i.hom ≫ homMk h'.fromFiber = homMk h.fromFiber := by
  have hc' := square.corners_def τ'
  have hc : square.corners τ = boundary.descOne (square.vertex τ' 1 0) (square.vertex τ' 0 1) :=
    (square.corners_def τ).trans (by rw [ho, h.vertex_one_zero, ← h'.vertex_one_zero])
  obtain ⟨ψ⟩ := coslice.nonempty_iso_of_leg_edge_eq
    (a := (under.π _).app _ (square.toUnder hc)) (b := (under.π _).app _ (square.toUnder hc'))
    h'.isZeroVertex.isInitialVertex (by
      exact (square.leg_toUnder_ι_one hc).trans ((h.edgeSnd_one_edge.trans
        h'.edgeSnd_one_edge.symm).trans (square.leg_toUnder_ι_one hc').symm))
  obtain ⟨φ, -⟩ := coslice.over.exists_iso_compatible
    ((square.isTerminalVertex_toOver_toUnder_iff hc).2 h.isPullbackSquare)
    ((square.isTerminalVertex_toOver_toUnder_iff hc').2 h'.isPullbackSquare)
    (under.π_app_toOver _) (under.π_app_toOver _) ψ
  exact exists_iso_comp_aux' ((square.leg_toSlice_ι_one hc).trans h.fromFiber_edge.symm)
    ((square.leg_toSlice_ι_one hc').trans h'.fromFiber_edge.symm)
    ((mapHomotopyCategory (slice.π _)).mapIso φ)
    (slice.mapHomotopyCategory_map_comp_homMk_leg φ.hom _)

end IsFiberSquare

namespace Edge

variable [Quasicategory C] [IsStable C]

/-! ### Cofibres -/

/-- In a stable quasicategory, two edges with the same source are the edges out of `(0, 0)` of a
pushout square. -/
lemma exists_isPushoutSquare (f : C.Edge x y) (g : C.Edge x z) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ C, (square.edgeFst τ 0).edge = f.edge ∧
      (square.edgeSnd τ 0).edge = g.edge ∧ IsPushoutSquare τ := by
  have w : stdSimplex.δ 1 ≫ yonedaEquiv.symm f.edge = stdSimplex.δ 1 ≫ yonedaEquiv.symm g.edge := by
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, f.src_eq, g.src_eq]
  obtain ⟨τ, hτ, -, hp⟩ := IsStable.exists_isPushoutSquare (horn₂₀.isPushout.desc _ _ w)
  refine ⟨τ, ?_, ?_, hp⟩
  · rw [square.edgeFst_edge, ← square.ι_two_comp_span, hτ, horn₂₀.isPushout.inl_desc,
      Equiv.apply_symm_apply]
  · rw [square.edgeSnd_edge, ← square.ι_one_comp_span, hτ, horn₂₀.isPushout.inr_desc,
      Equiv.apply_symm_apply]

/-- In a stable quasicategory every edge has a cofibre square with a given zero vertex. -/
lemma exists_isCofiberSquare (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ C, IsCofiberSquare f τ ∧ square.vertex τ 0 1 = o := by
  obtain ⟨g⟩ := ho.isTerminalVertex.nonempty_edge x
  obtain ⟨τ, h₁, h₂, hp⟩ := f.exists_isPushoutSquare g
  have h₃ : square.vertex τ 0 1 = o := by
    rw [← (square.edgeSnd τ 0).tgt_eq, h₂, g.tgt_eq]
  exact ⟨τ, ⟨h₁, h₃ ▸ ho, hp⟩, h₃⟩

/-- A chosen cofibre square of the edge `f` with zero vertex `o` in a stable quasicategory. -/
noncomputable def cofiberSquare (f : C.Edge x y) (ho : C.IsZeroVertex o) : Δ[1] ⊗ Δ[1] ⟶ C :=
  (exists_isCofiberSquare f ho).choose

/-- The chosen cofibre square is a cofibre square. -/
lemma isCofiberSquare_cofiberSquare (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    IsCofiberSquare f (cofiberSquare f ho) :=
  (exists_isCofiberSquare f ho).choose_spec.1

/-- The zero vertex of the chosen cofibre square is the given one. -/
@[simp]
lemma vertex_cofiberSquare_zero_one (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    square.vertex (cofiberSquare f ho) 0 1 = o :=
  (exists_isCofiberSquare f ho).choose_spec.2

/-- The **cofibre** of an edge `f` in a stable quasicategory, formed with the zero vertex `o`. -/
noncomputable def cofiber (f : C.Edge x y) (ho : C.IsZeroVertex o) : C _⦋0⦌ :=
  square.vertex (cofiberSquare f ho) 1 1

/-- The cofibre is the vertex `(1, 1)` of the chosen cofibre square. -/
lemma cofiber_def (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    cofiber f ho = square.vertex (cofiberSquare f ho) 1 1 :=
  (rfl)

/-- The edge from the target of `f` to its chosen cofibre. -/
noncomputable def toCofiber (f : C.Edge x y) (ho : C.IsZeroVertex o) : C.Edge y (cofiber f ho) :=
  (isCofiberSquare_cofiberSquare f ho).toCofiber

/-- The simplex underlying the edge to the chosen cofibre is the right edge of its square. -/
@[simp]
lemma toCofiber_edge (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    (toCofiber f ho).edge = (square.edgeSnd (cofiberSquare f ho) 1).edge :=
  (isCofiberSquare_cofiberSquare f ho).toCofiber_edge

/-! ### Fibres -/

/-- In a stable quasicategory, two edges with the same target are the edges into `(1, 1)` of a
pullback square. -/
lemma exists_isPullbackSquare (g : C.Edge y z) (f : C.Edge x z) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ C, (square.edgeSnd τ 1).edge = g.edge ∧
      (square.edgeFst τ 1).edge = f.edge ∧ IsPullbackSquare τ := by
  have w : stdSimplex.δ 0 ≫ yonedaEquiv.symm g.edge = stdSimplex.δ 0 ≫ yonedaEquiv.symm f.edge := by
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, f.tgt_eq, g.tgt_eq]
  obtain ⟨τ, hτ, hp, -⟩ := IsStable.exists_isPullbackSquare (horn₂₂.isPushout.desc _ _ w)
  refine ⟨τ, ?_, ?_, hp⟩
  · rw [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hτ, horn₂₂.isPushout.inl_desc,
      Equiv.apply_symm_apply]
  · rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hτ, horn₂₂.isPushout.inr_desc,
      Equiv.apply_symm_apply]

/-- In a stable quasicategory every edge has a fibre square with a given zero vertex. -/
lemma exists_isFiberSquare (g : C.Edge y z) (ho : C.IsZeroVertex o) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ C, IsFiberSquare g τ ∧ square.vertex τ 0 1 = o := by
  obtain ⟨f⟩ := ho.isInitialVertex.nonempty_edge z
  obtain ⟨τ, h₁, h₂, hp⟩ := g.exists_isPullbackSquare f
  have h₃ : square.vertex τ 0 1 = o := by
    rw [← (square.edgeFst τ 1).src_eq, h₂, f.src_eq]
  exact ⟨τ, ⟨h₁, h₃ ▸ ho, hp⟩, h₃⟩

/-- A chosen fibre square of the edge `g` with zero vertex `o` in a stable quasicategory. -/
noncomputable def fiberSquare (g : C.Edge y z) (ho : C.IsZeroVertex o) : Δ[1] ⊗ Δ[1] ⟶ C :=
  (exists_isFiberSquare g ho).choose

/-- The chosen fibre square is a fibre square. -/
lemma isFiberSquare_fiberSquare (g : C.Edge y z) (ho : C.IsZeroVertex o) :
    IsFiberSquare g (fiberSquare g ho) :=
  (exists_isFiberSquare g ho).choose_spec.1

/-- The zero vertex of the chosen fibre square is the given one. -/
@[simp]
lemma vertex_fiberSquare_zero_one (g : C.Edge y z) (ho : C.IsZeroVertex o) :
    square.vertex (fiberSquare g ho) 0 1 = o :=
  (exists_isFiberSquare g ho).choose_spec.2

/-- The **fibre** of an edge `g` in a stable quasicategory, formed with the zero vertex `o`. -/
noncomputable def fiber (g : C.Edge y z) (ho : C.IsZeroVertex o) : C _⦋0⦌ :=
  square.vertex (fiberSquare g ho) 0 0

/-- The fibre is the vertex `(0, 0)` of the chosen fibre square. -/
lemma fiber_def (g : C.Edge y z) (ho : C.IsZeroVertex o) :
    fiber g ho = square.vertex (fiberSquare g ho) 0 0 :=
  (rfl)

/-- The edge from the chosen fibre of `g` to its source. -/
noncomputable def fromFiber (g : C.Edge y z) (ho : C.IsZeroVertex o) : C.Edge (fiber g ho) y :=
  (isFiberSquare_fiberSquare g ho).fromFiber

/-- The simplex underlying the edge from the chosen fibre is the top edge of its square. -/
@[simp]
lemma fromFiber_edge (g : C.Edge y z) (ho : C.IsZeroVertex o) :
    (fromFiber g ho).edge = (square.edgeFst (fiberSquare g ho) 0).edge :=
  (isFiberSquare_fiberSquare g ho).fromFiber_edge

end Edge

end SSet
