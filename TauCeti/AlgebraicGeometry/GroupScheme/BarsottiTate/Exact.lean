/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.ShortExact
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Exactness of the levels of a Barsotti–Tate group

Let `G` be a Barsotti–Tate group of height `h` over a scheme `S`, with levels `Gᵥ`. By definition
`Gᵥ` is the kernel of multiplication by `p ^ v` on `Gᵥ₊₁`. This file proves that for `v + t = w` the
sequence

`0 ⟶ Gᵥ ⟶ G_w ⟶ G_t ⟶ 0`,

whose second map is induced by multiplication by `p ^ v` on `G_w`, is short exact
(`TauCeti.AlgebraicGeometry.BarsottiTate.isShortExact_levels`). The content is that `G_w ⟶ G_t` is
faithfully flat; it follows from the ranks of the three terms by
`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.isShortExact_iff_finrank_structureMap_eq_mul`.

In particular multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` is finite locally free, surjective and of
constant rank `p ^ h`, and these maps are base changes of one another along the inclusions of the
levels (`TauCeti.AlgebraicGeometry.BarsottiTate.isPullback_mulP`). This is the levelwise form of the
statement that multiplication by `p` on `G` is an isogeny of degree `p ^ h`. On points, it gives the
property to which `p`-divisible groups owe their name: every point of a level becomes divisible by
`p` in the next one after a finite locally free surjective base change.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.isShortExact_levels`: the short exact sequences of levels.
* `TauCeti.AlgebraicGeometry.BarsottiTate.surjective_mulP_hom_hom_hom_left`,
  `TauCeti.AlgebraicGeometry.BarsottiTate.flat_mulP_hom_hom_hom_left`,
  `TauCeti.AlgebraicGeometry.BarsottiTate.finrank_mulP_hom_hom_hom_left`: multiplication
  by `p` from `Gᵥ₊₁` to `Gᵥ` is faithfully flat of rank `p ^ h`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.exists_zpow_eq_comp_diagram_map`: divisibility of points.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.1.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {S : Scheme.{u}} {p h : ℕ} (G : BarsottiTate S p h)

/-! ### The short exact sequences of levels -/

/-- For `v + t = w`, the arrow `Gᵥ ⟶ G_w` of the inductive system of levels is the fibre over the
unit section, that is, the scheme-theoretic kernel, of the arrow `G_w ⟶ G_t` of the projective
system. -/
theorem isPullback_diagram_map_mulPDiagram_map {v t w : ℕ} (hw : v + t = w) (i : v ⟶ w)
    (j : t ⟶ w) :
    IsPullback (G.diagram.map i).hom.hom.hom (toUnit (G.level v).toOver)
      (G.mulPDiagram.map j.op).hom.hom.hom η[(G.level t).toOver] := by
  refine .of_comp_mono (G.diagram.map j).hom.hom.hom ?_
  have := G.isPullback_diagram_map i
  rw [mulPDiagram_map_hom_hom_hom_diagram_map, IsMonHom.one_hom, show w - t = v by lia]
  exact this

/-- **The levels of a Barsotti–Tate group form short exact sequences** `Gᵥ ⟶ G_w ⟶ G_t` for
`v + t = w`: the first map is the inclusion of the `p ^ v`-torsion, and the second, induced by
multiplication by `p ^ v` on `G_w`, is faithfully flat. -/
theorem isShortExact_levels {v t w : ℕ} (hw : v + t = w) (i : v ⟶ w) (j : t ⟶ w) :
    FiniteFlatCommGroupScheme.IsShortExact (A := G.level v) (G := G.level w) (Q := G.level t)
      (G.diagram.map i) (G.mulPDiagram.map j.op) :=
  (FiniteFlatCommGroupScheme.isShortExact_iff_finrank_structureMap_eq_mul (A := G.level v)
    (G := G.level w) (Q := G.level t) (G.isPullback_diagram_map_mulPDiagram_map hw i j)).2
      fun s ↦ by simp only [finrank_level, ← hw, Nat.mul_add, pow_add]

/-- The sequence `G₁ ⟶ Gᵥ₊₁ ⟶ Gᵥ`, with second map multiplication by `p`, is short exact. -/
theorem isShortExact_mulP (v : ℕ) :
    FiniteFlatCommGroupScheme.IsShortExact (A := G.level 1) (G := G.level (v + 1))
      (Q := G.level v) (G.diagram.map (homOfLE (Nat.le_add_left 1 v))) (G.mulP v) := by
  rw [← mulPDiagram_map_homOfLE_succ]
  exact G.isShortExact_levels (Nat.add_comm 1 v) _ _

/-! ### Multiplication by `p` is faithfully flat -/

/-- `isShortExact_levels`, indexed by the arrows of the projective system of levels. -/
private theorem isShortExact_mulPDiagram_map {a b : ℕᵒᵖ} (f : a ⟶ b) :
    FiniteFlatCommGroupScheme.IsShortExact (A := G.level (a.unop - b.unop)) (G := G.level a.unop)
      (Q := G.level b.unop) (G.diagram.map (homOfLE (Nat.sub_le _ _))) (G.mulPDiagram.map f) :=
  G.isShortExact_levels (Nat.sub_add_cancel (leOfHom f.unop)) _ f.unop

/-- The arrows `G_w ⟶ G_t` of the projective system of levels are flat. -/
instance flat_mulPDiagram_map_hom_hom_hom_left {a b : ℕᵒᵖ} (f : a ⟶ b) :
    Flat (G.mulPDiagram.map f).hom.hom.hom.left :=
  (G.isShortExact_mulPDiagram_map f).flat

/-- The arrows `G_w ⟶ G_t` of the projective system of levels are surjective. -/
instance surjective_mulPDiagram_map_hom_hom_hom_left {a b : ℕᵒᵖ} (f : a ⟶ b) :
    Surjective (G.mulPDiagram.map f).hom.hom.hom.left :=
  (G.isShortExact_mulPDiagram_map f).surjective

/-- The arrows `G_w ⟶ G_t` of the projective system of levels are epimorphisms. -/
instance epi_mulPDiagram_map {a b : ℕᵒᵖ} (f : a ⟶ b) : Epi (G.mulPDiagram.map f) :=
  (G.isShortExact_mulPDiagram_map f).epi

/-- The arrow `G_w ⟶ G_t` of the projective system of levels, induced by multiplication by
`p ^ (w - t)`, has constant rank `p ^ (h * (w - t))`. -/
@[simp]
theorem finrank_mulPDiagram_map_hom_hom_hom_left {a b : ℕᵒᵖ} (f : a ⟶ b)
    (y : (G.level b.unop).carrier) :
    (G.mulPDiagram.map f).hom.hom.hom.left.finrank y = p ^ (h * (a.unop - b.unop)) :=
  ((G.isShortExact_mulPDiagram_map f).finrank_hom_hom_hom_left y).trans (G.finrank_level _ _)

/-- Multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` is flat. -/
instance flat_mulP_hom_hom_hom_left (v : ℕ) : Flat (G.mulP v).hom.hom.hom.left :=
  (G.isShortExact_mulP v).flat

/-- **Multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` is surjective.** -/
instance surjective_mulP_hom_hom_hom_left (v : ℕ) : Surjective (G.mulP v).hom.hom.hom.left :=
  (G.isShortExact_mulP v).surjective

/-- **Multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` is an epimorphism.** -/
instance epi_mulP (v : ℕ) : Epi (G.mulP v) :=
  (G.isShortExact_mulP v).epi

/-- **Multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` has degree `p ^ h`**, where `h` is the height. -/
@[simp]
theorem finrank_mulP_hom_hom_hom_left (v : ℕ) (y : (G.level v).carrier) :
    (G.mulP v).hom.hom.hom.left.finrank y = p ^ h := by
  rw [(G.isShortExact_mulP v).finrank_hom_hom_hom_left, finrank_level, Nat.mul_one]

/-- **Barsotti–Tate groups are `p`-divisible.** Every point `x` of a level `Gᵥ` is divisible by
`p ^ k` in `G_w`, for `v + k ≤ w`, after a finite locally free surjective base change. -/
theorem exists_zpow_eq_comp_diagram_map {v w k : ℕ} (hw : v + k ≤ w) (f : v ⟶ w) {Z : Over S}
    (x : Z ⟶ (G.level v).toOver) :
    ∃ (Z' : Over S) (c : Z' ⟶ Z) (y : Z' ⟶ (G.level w).toOver), IsFinite c.left ∧ Flat c.left ∧
      LocallyOfFinitePresentation c.left ∧ Surjective c.left ∧
        y ^ ((p : ℤ) ^ k) = c ≫ x ≫ (G.diagram.map f).hom.hom.hom := by
  -- it suffices to lift `x` along multiplication by `p ^ (w - v)`, a multiple of `p ^ k`
  obtain ⟨Z', c, y, h₁, h₂, h₃, h₄, hy⟩ :=
    (G.isShortExact_mulPDiagram_map f.op).exists_comp_right_eq_comp x
  refine ⟨Z', c, y ^ ((p : ℤ) ^ (w - v - k)), h₁, h₂, h₃, h₄, ?_⟩
  have hk : (p : ℤ) ^ (w - v) = p ^ (w - v - k) * p ^ k := by
    rw [← pow_add, show w - v - k + k = w - v by lia]
  rw [← reassoc_of% hy]
  simp [GrpObj.comp_zpow, hk, zpow_mul]

end TauCeti.AlgebraicGeometry.BarsottiTate
