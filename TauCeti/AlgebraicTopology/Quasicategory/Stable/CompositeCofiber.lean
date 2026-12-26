/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Pasting

/-!
# The cofibre of a composite edge

Let `f : x ⟶ y` and `g : y ⟶ z` be edges of a stable quasicategory with a composite `h : x ⟶ z`.
The cofibres of `f`, of `h` and of `g` form a cofibre square: this is the pushout part of the
octahedral axiom for the homotopy category (`SSet.Edge.CompStruct.exists_isCofiberSquare`).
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
not equal to `h`. Homotopic edges have isomorphic cofibres
(`SSet.IsCofiberSquare.exists_iso_of_homMk_eq`), so this does not matter.

## Main results

* `SSet.IsCofiberSquare.exists_iso_of_rectangle`,
  `SSet.IsCofiberSquare.exists_iso_of_flip_rectangle`: the cofibres of `h` and of `g` in the two
  rectangles.
* `SSet.Edge.CompStruct.exists_isCofiberSquare`: the cofibres of two composable edges and
  of their composite form a cofibre square.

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

variable [Quasicategory C] {p q : Δ[2] ⊗ Δ[1] ⟶ C}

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
theorem CompStruct.exists_isCofiberSquare (s : CompStruct f g h) (ho : C.IsZeroVertex o) :
    ∃ (w : C _⦋0⦌) (u : C.Edge (f.cofiber ho) w) (ρ : Δ[1] ⊗ Δ[1] ⟶ C) (hρ : IsCofiberSquare u ρ)
      (i : HomotopyCategory.mk w ≅ HomotopyCategory.mk (h.cofiber ho))
      (i' : HomotopyCategory.mk (square.vertex ρ 1 1) ≅ HomotopyCategory.mk (g.cofiber ho)),
      square.vertex ρ 0 1 = o ∧
      homMk (f.toCofiber ho) ≫ homMk u ≫ i.hom = homMk g ≫ homMk (h.toCofiber ho) ∧
      homMk (h.toCofiber ho) ≫ i.inv ≫ homMk hρ.toCofiber ≫ i'.hom = homMk (g.toCofiber ho) := by
  have hf := f.isCofiberSquare_cofiberSquare ho
  have hh := h.isCofiberSquare_cofiberSquare ho
  -- The pushout square `α` of `g` along the edge to the cofibre of `f`, with its new edges.
  obtain ⟨α, hαg, hαf, hα⟩ := g.exists_isPushoutSquare (f.toCofiber ho) IsStable.exists_isColimit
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
  obtain ⟨w, u, ρ, hρ, -, -, h, -⟩ := (Edge.CompStruct.idCompId x).exists_isCofiberSquare ho
  exact ⟨w, u, ρ, hρ, stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _,
    stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _, h⟩

end SSet
