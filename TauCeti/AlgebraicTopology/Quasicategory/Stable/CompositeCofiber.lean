/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# The cofibre of a composite edge

Let `f : x ⟶ y` and `g : y ⟶ z` be edges of a stable quasicategory with a composite `h : x ⟶ z`.
The cofibres of `f`, of `h` and of `g` form a cofibre square: this is the pushout part of the
octahedral axiom for the homotopy category (`SSet.Edge.exists_isCofiberSquare_of_compStruct`).
In the diagram
```
x --f--> y --g--> z
|        |        |
v        v        v
o -----> c --u--> w
         |        |
         v        v
         o -----> w'
```
all squares are pushout squares and `o` is a zero vertex. The left square exhibits `c` as the
cofibre of `f`, and the lower square exhibits `w'` as the cofibre of `u`. By the pasting law, the
upper rectangle exhibits `w` as the cofibre of `h`
(`SSet.IsCofiberSquare.exists_iso_of_rectangle`), and the right rectangle exhibits `w'` as the
cofibre of `g` (`SSet.IsCofiberSquare.exists_iso_of_flip_rectangle`). Both statements hold for
every rectangle with the given squares as faces.

The top row of the upper rectangle is a composite of `f` and `g`, which is homotopic but in general
not equal to `h`. So we show that the edge of a cofibre square can be replaced by a homotopic edge,
without a change of the edge to the cofibre (`SSet.IsCofiberSquare.exists_of_homMk_eq`).

## Main results

* `SSet.IsCofiberSquare.exists_of_homMk_eq`: an edge homotopic to `f` has a cofibre square with the
  same zero vertex and the same edge to the cofibre as a given cofibre square of `f`.
* `SSet.IsCofiberSquare.exists_of_isZeroVertex`: a cofibre square can be replaced by one through any
  given zero vertex.
* `SSet.IsCofiberSquare.exists_iso_of_homMk_eq`: homotopic edges have isomorphic cofibres.
* `SSet.IsCofiberSquare.isCofiberSquare_face_one_iff`,
  `SSet.IsCofiberSquare.isCofiberSquare_flip_face_one`: the outer squares of the two rectangles are
  cofibre squares.
* `SSet.IsCofiberSquare.exists_iso_of_rectangle`,
  `SSet.IsCofiberSquare.exists_iso_of_flip_rectangle`: the cofibres of `h` and of `g` in the two
  rectangles.
* `SSet.Edge.exists_isCofiberSquare_of_compStruct`: the cofibres of two composable edges and of
  their composite form a cofibre square.

## References

* J. Lurie, *Higher Algebra*, Theorem 1.1.2.14, the proof of the axiom (TR4).
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} {x y z w c o : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
  {α ρ τ : Δ[1] ⊗ Δ[1] ⟶ C}

namespace IsCofiberSquare

/-! ### The outer squares of the two rectangles -/

section Rectangle

variable {p q : Δ[2] ⊗ Δ[1] ⟶ C} {u : C.Edge c w}

-- The edge to the cofibre in the outer square of `isCofiberSquare_flip_face_one` is the composite
-- of the edge of `α` opposite to `(0, 0) ⟶ (0, 1)` and of the edge to the cofibre of `u`.
private lemma exists_iso_flip_face_one (hρ : IsCofiberSquare u ρ)
    (h₂ : rectangle.face 2 ≫ q = (β_ _ _).hom ≫ α) (h₀ : rectangle.face 0 ≫ q = (β_ _ _).hom ≫ ρ)
    (hq : IsCofiberSquare g ((β_ _ _).hom ≫ rectangle.face 1 ≫ q)) {j : C.Edge z w}
    (hj : (square.edgeSnd α 1).edge = j.edge) :
    ∃ i : HomotopyCategory.mk (square.vertex ρ 1 1) ≅
        HomotopyCategory.mk (square.vertex ((β_ _ _).hom ≫ rectangle.face 1 ≫ q) 1 1),
      homMk j ≫ homMk hρ.toCofiber ≫ i.hom = homMk hq.toCofiber := by
  let l : C.Edge z (square.vertex ρ 1 1) := hq.toCofiber.ofEq rfl (by
    rw [square.vertex_flip, rectangle.vertex_face_one_one, h₀, square.vertex_flip])
  have hl : homMk j ≫ homMk hρ.toCofiber = homMk l :=
    homMk_comp_homMk (rectangle.compStruct q 1
      (by rw [h₂, square.edgeFst_flip_edge, hj])
      (by rw [h₀, square.edgeFst_flip_edge, toCofiber_edge])
      (by rw [← square.edgeSnd_flip_edge, ← hq.toCofiber_edge]; rfl))
  obtain ⟨i, hi⟩ := exists_iso_of_edge_eq (e := l) (e' := hq.toCofiber) rfl
  exact ⟨i, by rw [reassoc_of% hl, hi]⟩

variable [Quasicategory C]

/-- In a rectangle whose left square is a cofibre square of `f`, the outer square is a cofibre
square of its edge in the row `0` if and only if the right square is a pushout square. -/
theorem isCofiberSquare_face_one_iff (hf : IsCofiberSquare f (rectangle.face 2 ≫ p))
    (hh : (square.edgeFst (rectangle.face 1 ≫ p) 0).edge = h.edge) :
    IsCofiberSquare h (rectangle.face 1 ≫ p) ↔ IsPushoutSquare (rectangle.face 0 ≫ p) := by
  rw [rectangle.isPushoutSquare_paste_horiz_iff p hf.isPushoutSquare]
  exact ⟨fun h ↦ h.isPushoutSquare, fun h ↦
    ⟨hh, rectangle.vertex_face_one_zero p 1 ▸ hf.isZeroVertex, h⟩⟩

/-- Let `α` be a pushout square with the edge `g` from `(0, 0)` to `(1, 0)`, and let `ρ` be a
cofibre square of the opposite edge `u` of `α`. In a rectangle on the transposes of `α` and `ρ`,
the transpose of the outer square is a cofibre square of `g`. -/
theorem isCofiberSquare_flip_face_one (hρ : IsCofiberSquare u ρ) (hα : IsPushoutSquare α)
    (h₂ : rectangle.face 2 ≫ q = (β_ _ _).hom ≫ α)
    (h₀ : rectangle.face 0 ≫ q = (β_ _ _).hom ≫ ρ) (hg : (square.edgeFst α 0).edge = g.edge) :
    IsCofiberSquare g ((β_ _ _).hom ≫ rectangle.face 1 ≫ q) where
  edgeFst_zero_edge := by
    rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_zero_edge, h₂,
      square.edgeSnd_flip_edge, hg]
  isZeroVertex := by
    rw [square.vertex_flip, rectangle.vertex_face_one_one, h₀, square.vertex_flip]
    exact hρ.isZeroVertex
  isPushoutSquare := by
    rw [square.isPushoutSquare_flip_iff, ← rectangle.isPushoutSquare_paste_horiz_iff q
      (by rwa [h₂, square.isPushoutSquare_flip_iff]), h₀, square.isPushoutSquare_flip_iff]
    exact hρ.isPushoutSquare

end Rectangle

/-! ### Change of the edge and of the zero vertex -/

variable [Quasicategory C]

/-- **Replacement of the edge of a cofibre square**: if `f` and `f'` are homotopic, that is, equal
in the homotopy category, a cofibre square of `f` can be replaced by a cofibre square of `f'` with
the same zero vertex and the same edge to the cofibre. -/
theorem exists_of_homMk_eq {f' : C.Edge x y} (hτ : IsCofiberSquare f τ)
    (hf : homMk f = homMk f') : ∃ τ' : Δ[1] ⊗ Δ[1] ⟶ C, IsCofiberSquare f' τ' ∧
      square.vertex τ' 0 1 = square.vertex τ 0 1 ∧
        (square.edgeSnd τ' 1).edge = (square.edgeSnd τ 1).edge := by
  obtain ⟨s⟩ := (homMk_eq_homMk_iff f f').1 hf
  -- Paste a degenerate square to the left of `τ`, with the homotopy as the row `0`.
  let σ : Δ[1] ⊗ Δ[1] ⟶ C := snd _ _ ≫ yonedaEquiv.symm (square.edgeSnd τ 0).edge
  have hσ (a : Fin 2) : (square.edgeSnd σ a).edge = (square.edgeSnd τ 0).edge := by
    rw [square.edgeSnd_edge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  have hid : (square.edgeFst σ 0).edge = (Edge.id x).edge := by
    have hx : C.δ 1 (square.edgeSnd τ 0).edge = x :=
      (square.edgeSnd τ 0).src_eq.trans hτ.vertex_zero_zero
    exact (square.edgeFst_snd_comp_edge _ 0).trans
      (by rw [Equiv.apply_symm_apply, Fin.rev_zero]; exact congrArg (fun v ↦ (Edge.id v).edge) hx)
  obtain ⟨p, h₂, h₀, hs⟩ :=
    rectangle.exists_of_squares_of_compStruct σ τ (hσ 1) hid hτ.edgeFst_zero_edge s
  have hp : (square.edgeFst (rectangle.face 1 ≫ p) 0).edge = f'.edge := by
    rw [rectangle.edgeFst_face_edge, hs, s.d₁]
  have hv : square.vertex (rectangle.face 1 ≫ p) 0 1 = square.vertex τ 0 1 := by
    rw [rectangle.vertex_face_one_zero, h₂, ← (square.edgeSnd σ 0).tgt_eq, hσ, Edge.tgt_eq]
  refine ⟨rectangle.face 1 ≫ p, ⟨hp, hv ▸ hτ.isZeroVertex, ?_⟩, hv, ?_⟩
  · exact (rectangle.isPushoutSquare_paste_horiz_iff p
      (h₂ ▸ square.isPushoutSquare_snd_comp _)).1 (h₀ ▸ hτ.isPushoutSquare)
  · rw [rectangle.edgeSnd_face_one_one_edge, h₀]

/-- **Replacement of the zero vertex of a cofibre square**: a cofibre square of `f` can be replaced
by one through any given zero vertex `o`, with an isomorphic cofibre. -/
theorem exists_of_isZeroVertex (hτ : IsCofiberSquare f τ) (ho : C.IsZeroVertex o) :
    ∃ (τ' : Δ[1] ⊗ Δ[1] ⟶ C) (hτ' : IsCofiberSquare f τ')
      (i : HomotopyCategory.mk (square.vertex τ 1 1) ≅ HomotopyCategory.mk (square.vertex τ' 1 1)),
      square.vertex τ' 0 1 = o ∧ homMk hτ.toCofiber ≫ i.hom = homMk hτ'.toCofiber := by
  -- Paste to the transpose of `τ` a square on the equivalence `e` between the zero vertices, whose
  -- opposite edge is the identity of the cofibre.
  obtain ⟨e⟩ := hτ.isZeroVertex.isInitialVertex.nonempty_edge o
  obtain ⟨k⟩ := ho.isInitialVertex.nonempty_edge (square.vertex τ 1 1)
  obtain ⟨s⟩ := hτ.isZeroVertex.isInitialVertex.nonempty_compStruct e k (square.edgeFst τ 1)
  obtain ⟨κ, -, -, h₁, -, h₃, h₄⟩ := square.exists_of_compStruct s (.compId _)
  have he : (square.edgeFst κ 0).IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq h₁).2
    (hτ.isZeroVertex.isInitialVertex.nonempty_invStruct ho.isInitialVertex e).some.isEquivalence
  have hκ : IsPushoutSquare κ := (square.isPushoutSquare_iff_isEquivalence_edgeFst he).2
    ((Edge.isEquivalence_iff_of_edge_eq h₄).2 (Edge.isEquivalence_id _))
  have hv : square.vertex κ 1 0 = o := by rw [← (square.edgeFst κ 0).tgt_eq, h₁, e.tgt_eq]
  have hρ : IsCofiberSquare (square.edgeFst τ 1) ((β_ _ _).hom ≫ κ) :=
    ⟨by rw [square.edgeFst_flip_edge, h₃], by rwa [square.vertex_flip, hv],
      (square.isPushoutSquare_flip_iff κ).2 hκ⟩
  obtain ⟨q, hq₂, hq₀⟩ := rectangle.exists_of_squares ((β_ _ _).hom ≫ τ) κ
    ((square.δ_rev_tensorHom_id_comp_eq_iff _ _ 1 0).2 (by rw [square.edgeSnd_flip_edge, h₃]))
  replace hq₀ : rectangle.face 0 ≫ q = (β_ _ _).hom ≫ (β_ _ _).hom ≫ κ := by
    rw [hq₀, SymmetricCategory.symmetry_assoc]
  have hq := hρ.isCofiberSquare_flip_face_one hτ.isPushoutSquare hq₂ hq₀ hτ.edgeFst_zero_edge
  obtain ⟨i, hi⟩ := hρ.exists_iso_flip_face_one hq₂ hq₀ hq hτ.toCofiber_edge.symm
  obtain ⟨i', hi'⟩ := exists_iso_of_edge_eq (e := .id _) (e' := hρ.toCofiber)
    (by rw [toCofiber_edge, square.edgeSnd_flip_edge, h₄])
  rw [homMk_id, Category.id_comp] at hi'
  refine ⟨_, hq, i' ≪≫ i, ?_, by rw [Iso.trans_hom, hi', hi]⟩
  rw [square.vertex_flip, rectangle.vertex_face_one_one, hq₀, square.vertex_flip,
    square.vertex_flip, hv]

/-- **Cofibres of homotopic edges**: cofibre squares of two edges which are equal in the homotopy
category have isomorphic cofibres there, compatibly with the edges from `y`. The two squares may
have different zero vertices. -/
theorem exists_iso_of_homMk_eq {f' : C.Edge x y} {τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ : IsCofiberSquare f τ) (hτ' : IsCofiberSquare f' τ') (hf : homMk f = homMk f') :
    ∃ i : HomotopyCategory.mk (square.vertex τ 1 1) ≅ HomotopyCategory.mk (square.vertex τ' 1 1),
      homMk hτ.toCofiber ≫ i.hom = homMk hτ'.toCofiber := by
  obtain ⟨τ₁, h₁, i₁, ho, hi₁⟩ := hτ.exists_of_isZeroVertex hτ'.isZeroVertex
  obtain ⟨τ₂, h₂, ho', he⟩ := h₁.exists_of_homMk_eq hf
  obtain ⟨i₂, hi₂⟩ := exists_iso_of_edge_eq (e := h₁.toCofiber) (e' := h₂.toCofiber)
    (by rw [toCofiber_edge, toCofiber_edge, he])
  obtain ⟨i₃, hi₃⟩ := h₂.exists_iso hτ' (ho'.trans ho)
  exact ⟨i₁ ≪≫ i₂ ≪≫ i₃, by
    rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% hi₁, reassoc_of% hi₂, hi₃]⟩

/-! ### The cofibres in the two rectangles -/

variable {p q : Δ[2] ⊗ Δ[1] ⟶ C}

/-- **The first rectangle**: let the left square of a rectangle be a cofibre square of `f`, and let
the right square be a pushout square with the edge `g` in the row `0`. If `h` is a composite of `f`
and `g`, then the last vertex `w` of the rectangle is isomorphic in the homotopy category to the
cofibre of `h` in any cofibre square of `h`, compatibly with the edges from `z`. -/
theorem exists_iso_of_rectangle (hf : IsCofiberSquare f (rectangle.face 2 ≫ p))
    (hα : IsPushoutSquare (rectangle.face 0 ≫ p))
    (hg : (square.edgeFst (rectangle.face 0 ≫ p) 0).edge = g.edge) (s : Edge.CompStruct f g h)
    (hτ : IsCofiberSquare h τ) {j : C.Edge z w}
    (hj : (square.edgeSnd (rectangle.face 0 ≫ p) 1).edge = j.edge) :
    ∃ i : HomotopyCategory.mk w ≅ HomotopyCategory.mk (square.vertex τ 1 1),
      homMk j ≫ i.hom = homMk hτ.toCofiber := by
  let k : C.Edge x z := (square.edgeFst (rectangle.face 1 ≫ p) 0).ofEq
    ((rectangle.vertex_face_one_zero p 0).trans hf.vertex_zero_zero)
    ((rectangle.vertex_face_one_one p 0).trans
      (by rw [← (square.edgeFst (rectangle.face 0 ≫ p) 0).tgt_eq, hg, g.tgt_eq]))
  have hk : IsCofiberSquare k (rectangle.face 1 ≫ p) := (hf.isCofiberSquare_face_one_iff rfl).2 hα
  have hkh : homMk k = homMk h :=
    (homMk_comp_homMk (rectangle.compStruct p 0 hf.edgeFst_zero_edge hg rfl)).symm.trans
      (homMk_comp_homMk s)
  obtain ⟨i, hi⟩ := exists_iso_of_edge_eq (e := j) (e' := hk.toCofiber)
    (by rw [toCofiber_edge, rectangle.edgeSnd_face_one_one_edge, hj])
  obtain ⟨i', hi'⟩ := hk.exists_iso_of_homMk_eq hτ hkh
  exact ⟨i ≪≫ i', by rw [Iso.trans_hom, reassoc_of% hi, hi']⟩

/-- **The second rectangle**: let `α` be a pushout square with the edges `g : y ⟶ z` from `(0, 0)`
to `(1, 0)` and `j : z ⟶ w` from `(1, 0)` to `(1, 1)`, and let `ρ` be a cofibre square of the edge
`u` of `α` opposite to `g`. If there is a rectangle on the transposes of `α` and `ρ`, then the
cofibre of `u` is isomorphic in the homotopy category to the cofibre of `g` in any cofibre square
of `g`, and the edge from `z` to the latter is the composite of `j` and of the edge from `w` to the
former. -/
theorem exists_iso_of_flip_rectangle {u : C.Edge c w} (hρ : IsCofiberSquare u ρ)
    (hα : IsPushoutSquare α) (h₂ : rectangle.face 2 ≫ q = (β_ _ _).hom ≫ α)
    (h₀ : rectangle.face 0 ≫ q = (β_ _ _).hom ≫ ρ) (hg : (square.edgeFst α 0).edge = g.edge)
    (hτ : IsCofiberSquare g τ) {j : C.Edge z w} (hj : (square.edgeSnd α 1).edge = j.edge) :
    ∃ i : HomotopyCategory.mk (square.vertex ρ 1 1) ≅ HomotopyCategory.mk (square.vertex τ 1 1),
      homMk j ≫ homMk hρ.toCofiber ≫ i.hom = homMk hτ.toCofiber := by
  have hq := hρ.isCofiberSquare_flip_face_one hα h₂ h₀ hg
  obtain ⟨i, hi⟩ := hρ.exists_iso_flip_face_one h₂ h₀ hq hj
  obtain ⟨i', hi'⟩ := hq.exists_iso_of_homMk_eq hτ rfl
  exact ⟨i ≪≫ i', by rw [← hi', ← hi, Iso.trans_hom, Category.assoc, Category.assoc]⟩

end IsCofiberSquare

namespace Edge

variable [Quasicategory C] [IsStable C]

/-- **The cofibre of a composite**, the pushout part of the octahedral axiom: let `h` be a composite
of the edges `f : x ⟶ y` and `g : y ⟶ z` of a stable quasicategory. There is a cofibre square `ρ`,
through the given zero vertex `o`, of an edge `u` out of the cofibre of `f`, together with
isomorphisms in the homotopy category from its vertex `(1, 0)` to the cofibre of `h` and from its
vertex `(1, 1)` to the cofibre of `g`. Under these isomorphisms `u` is compatible with `g`, and the
edge `hρ.toCofiber` of `ρ` is compatible with the edges from `z` to the cofibres of `h` and `g`. -/
theorem exists_isCofiberSquare_of_compStruct (s : CompStruct f g h) (ho : C.IsZeroVertex o) :
    ∃ (w : C _⦋0⦌) (u : C.Edge (f.cofiber ho) w) (ρ : Δ[1] ⊗ Δ[1] ⟶ C) (hρ : IsCofiberSquare u ρ)
      (i : HomotopyCategory.mk w ≅ HomotopyCategory.mk (h.cofiber ho))
      (i' : HomotopyCategory.mk (square.vertex ρ 1 1) ≅ HomotopyCategory.mk (g.cofiber ho)),
      square.vertex ρ 0 1 = o ∧
      homMk (f.toCofiber ho) ≫ homMk u ≫ i.hom = homMk g ≫ homMk (h.toCofiber ho) ∧
      homMk (h.toCofiber ho) ≫ i.inv ≫ homMk hρ.toCofiber ≫ i'.hom = homMk (g.toCofiber ho) := by
  have hf := f.isCofiberSquare_cofiberSquare ho
  have hh := h.isCofiberSquare_cofiberSquare ho
  -- The pushout square `α` of `g` along the edge to the cofibre of `f`, with its new edges.
  obtain ⟨α, hαg, hαf, hα⟩ := g.exists_isPushoutSquare (f.toCofiber ho)
  let u : C.Edge (f.cofiber ho) (square.vertex α 1 1) := (square.edgeFst α 1).ofEq
    (by rw [← (square.edgeSnd α 0).tgt_eq, hαf, (f.toCofiber ho).tgt_eq]) rfl
  let j : C.Edge z (square.vertex α 1 1) := (square.edgeSnd α 1).ofEq
    (by rw [← (square.edgeFst α 0).tgt_eq, hαg, g.tgt_eq]) rfl
  obtain ⟨ρ, hρ, hρo⟩ := u.exists_isCofiberSquare ho
  -- The first rectangle, on the cofibre square of `f` and `α`.
  obtain ⟨p, hp₂, hp₀⟩ := rectangle.exists_of_squares (f.cofiberSquare ho) α
    ((square.δ_rev_tensorHom_id_comp_eq_iff _ _ 1 0).2 (by rw [hαf, toCofiber_edge]))
  obtain ⟨i, hi⟩ := (hp₂ ▸ hf).exists_iso_of_rectangle (hp₀ ▸ hα) (by rw [hp₀, hαg]) s hh
    (j := j) (by rw [hp₀]; rfl)
  -- The second rectangle, on the transposes of `α` and of the cofibre square of `u`.
  obtain ⟨q, hq₂, hq₀⟩ := rectangle.exists_of_squares ((β_ _ _).hom ≫ α) ((β_ _ _).hom ≫ ρ)
    ((square.δ_rev_tensorHom_id_comp_eq_iff _ _ 1 0).2
      (by rw [square.edgeSnd_flip_edge, square.edgeSnd_flip_edge, hρ.edgeFst_zero_edge]; rfl))
  obtain ⟨i', hi'⟩ := hρ.exists_iso_of_flip_rectangle hα hq₂ hq₀ hαg
    (g.isCofiberSquare_cofiberSquare ho) (j := j) rfl
  have hsq : homMk g ≫ homMk j = homMk (f.toCofiber ho) ≫ homMk u :=
    square.homMk_comp_homMk_eq_of_edge_eq α hαg rfl hαf rfl
  -- Compare the vertices of the chosen squares with the chosen cofibres.
  obtain ⟨e, he⟩ := exists_iso_of_edge_eq (e := hh.toCofiber)
    (e' := h.toCofiber ho) (by rw [IsCofiberSquare.toCofiber_edge, toCofiber_edge])
  obtain ⟨e', he'⟩ := exists_iso_of_edge_eq
    (e := (g.isCofiberSquare_cofiberSquare ho).toCofiber) (e' := g.toCofiber ho)
    (by rw [IsCofiberSquare.toCofiber_edge, toCofiber_edge])
  have hj : homMk j ≫ (i ≪≫ e).hom = homMk (h.toCofiber ho) := by
    rw [Iso.trans_hom, reassoc_of% hi, he]
  refine ⟨_, u, ρ, hρ, i ≪≫ e, i' ≪≫ e', hρo, ?_, ?_⟩
  · rw [← reassoc_of% hsq, hj]
  · rw [← hj, Category.assoc, Iso.hom_inv_id_assoc, Iso.trans_hom, ← he', ← hi',
      Category.assoc, Category.assoc]

end Edge

-- In the point `Δ[0]`, which is a stable quasicategory, the theorem applies to degenerate edges,
-- and all the edges which it gives are degenerate as well.
example (x : (Δ[0] : SSet.{u}) _⦋0⦌) (ho : Δ[0].IsZeroVertex x) :
    ∃ (w : Δ[0] _⦋0⦌) (u : Δ[0].Edge ((Edge.id x).cofiber ho) w) (ρ : Δ[1] ⊗ Δ[1] ⟶ Δ[0])
      (hρ : IsCofiberSquare u ρ), u.edge = (Edge.id x).edge ∧
        hρ.toCofiber.edge = (Edge.id x).edge ∧ square.vertex ρ 0 1 = x := by
  obtain ⟨w, u, ρ, hρ, -, -, h, -⟩ := Edge.exists_isCofiberSquare_of_compStruct (.idCompId x) ho
  exact ⟨w, u, ρ, hρ, stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _,
    stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _, h⟩

end SSet
