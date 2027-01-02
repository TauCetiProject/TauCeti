/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CommSq

/-!
# Commutative squares over a base object

If the cospan `X ⟶ Z ⟵ Y` of a commutative square lies over a base object `S`, then the two
projections out of the apex induce the same morphism to `S`.
The boundary of two vertically stacked commutative squares also commutes, with the composite
sides replaced by any morphisms equal to them. Conversely, the top square commutes when the bottom
square and the boundary do and the right vertical side of the bottom square is a monomorphism
(`CategoryTheory.CommSq.w_of_vert_comp_w_of_mono`), for instance when its vertical sides are
isomorphisms.

Let `P` and `Q` be objects over `U`, lying over `X` and `Y` over `M`, compatibly with a morphism
`U ⟶ M`, and let `P ⟶ X` be an epimorphism. A morphism `P ⟶ Q` over `U` whose composite to `Y`
factors through `X` comes from a unique morphism `X ⟶ Y` over `M`
(`CategoryTheory.CommSq.existsUnique_comp_eq_and_comp_eq_comp`).

A functor maps a lift in a commutative square to a lift in the image of the square
(`CategoryTheory.CommSq.LiftStruct.map`).
-/

public section

namespace CategoryTheory.CommSq

variable {C : Type*} [Category* C]

/-- Two commuting squares identify the composites obtained by joining their opposite
corners by an arbitrary morphism. -/
theorem whisker_w {A B D E F G H I : C}
    {u : A ⟶ B} {s : B ⟶ E} {s' : A ⟶ D} {u' : D ⟶ E}
    {t : F ⟶ G} {v : G ⟶ I} {v' : F ⟶ H} {t' : H ⟶ I}
    (h : CommSq s' u u' s) (k : CommSq t v' v t') (f : E ⟶ F) :
    u ≫ (s ≫ f ≫ t) ≫ v = s' ≫ (u' ≫ f ≫ v') ≫ t' := by
  simp only [Category.assoc, k.w]
  rw [← Category.assoc s' u', h.w, Category.assoc]

/-- The boundary equation of two stacked commutative squares with prescribed composite sides. -/
theorem vert_comp_w_of_eq {W W' Y Y' Z Z' : C}
    {r : W' ⟶ W} {t : Y' ⟶ Y} {s : Z' ⟶ Z}
    {a : W ⟶ Y} {d : Y ⟶ Z} {q : W ⟶ Z}
    {a' : W' ⟶ Y'} {d' : Y' ⟶ Z'} {q' : W' ⟶ Z'}
    (wa : r ≫ a = a' ≫ t) (wd : t ≫ d = d' ≫ s)
    (ha : a ≫ d = q) (ha' : a' ≫ d' = q') : r ≫ q = q' ≫ s := by
  rw [← ha, ← ha']
  exact ((CommSq.mk wa).vert_comp (CommSq.mk wd)).w

/-- The top square of two stacked squares commutes when the bottom square and the boundary do and
the vertical side `d` of the bottom square is a monomorphism, with prescribed composite sides. -/
theorem w_of_vert_comp_w_of_mono {W W' Y Y' Z Z' : C}
    {r : W' ⟶ W} {t : Y' ⟶ Y} {s : Z' ⟶ Z}
    {a : W ⟶ Y} {d : Y ⟶ Z} [Mono d] {q : W ⟶ Z}
    {a' : W' ⟶ Y'} {d' : Y' ⟶ Z'} {q' : W' ⟶ Z'}
    (wd : t ≫ d = d' ≫ s) (ha : a ≫ d = q) (ha' : a' ≫ d' = q')
    (w : r ≫ q = q' ≫ s) : r ≫ a = a' ≫ t := by
  rw [← cancel_mono d, Category.assoc, ha, w, ← ha', Category.assoc, Category.assoc, wd]

/-- The top square of two stacked squares commutes when the bottom square and the boundary do and
the vertical sides `d'` and `d` of the bottom square are isomorphisms, with prescribed composite
sides. The hypothesis `wd` is the commutativity of the bottom square, solved for `s`. -/
theorem w_of_vert_comp_w_of_iso {W W' Y Y' Z Z' : C}
    {r : W' ⟶ W} {t : Y' ⟶ Y} {s : Z' ⟶ Z}
    {a : W ⟶ Y} (d : Y ≅ Z) {q : W ⟶ Z}
    {a' : W' ⟶ Y'} (d' : Y' ≅ Z') {q' : W' ⟶ Z'}
    (wd : d'.inv ≫ t ≫ d.hom = s) (ha : a ≫ d.hom = q) (ha' : a' ≫ d'.hom = q')
    (w : r ≫ q = q' ≫ s) : r ≫ a = a' ≫ t :=
  w_of_vert_comp_w_of_mono ((Iso.inv_comp_eq d').mp wd) ha ha' w

variable {P X Y Z S : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {g₁ : X ⟶ Z}
  {g₂ : Y ⟶ Z} {fX : X ⟶ S} {fY : Y ⟶ S} {fZ : Z ⟶ S} {fP : P ⟶ S}

/-- In a commutative square over a cospan `X ⟶ Z ⟵ Y` lying over `S`, the second projection is a
morphism over `S` whenever the first one is. -/
theorem snd_comp_eq_of_fst_comp_eq (h : CommSq p₁ p₂ g₁ g₂) (hg₁ : g₁ ≫ fZ = fX)
    (hg₂ : g₂ ≫ fZ = fY) (hp₁ : p₁ ≫ fX = fP) : p₂ ≫ fY = fP := by
  rw [← hp₁, ← hg₁, ← hg₂, h.w_assoc]

/-- Let `P` and `Q` be objects over `U`, lying over objects `X` and `Y` over `M`, compatibly with
`q : U ⟶ M`, and let `π : P ⟶ X` be an epimorphism. Let `φ : P ⟶ Q` be a morphism over `U` whose
composite with `πY : Q ⟶ Y` factors through `π`. Then it factors through a unique morphism `X ⟶ Y`
over `M`. -/
theorem existsUnique_comp_eq_and_comp_eq_comp {U M X Y P Q : C} {q : U ⟶ M} {f : X ⟶ M}
    {π : P ⟶ X} {s : P ⟶ U} {fY : Y ⟶ M} {πY : Q ⟶ Y} {sY : Q ⟶ U} [Epi π] (hP : π ≫ f = s ≫ q)
    (hQ : πY ≫ fY = sY ≫ q) {φ : P ⟶ Q} (hφs : φ ≫ sY = s)
    (h : ∃ φ₀ : X ⟶ Y, π ≫ φ₀ = φ ≫ πY) :
    ∃! φ₀ : X ⟶ Y, φ₀ ≫ fY = f ∧ π ≫ φ₀ = φ ≫ πY := by
  obtain ⟨φ₀, hφ₀⟩ := h
  refine ⟨φ₀, ⟨?_, hφ₀⟩, fun φ₁ hφ₁ ↦ (cancel_epi π).mp (hφ₁.2.trans hφ₀.symm)⟩
  rw [← cancel_epi π, reassoc_of% hφ₀, hQ, reassoc_of% hφs, hP]

/-- The image under a functor `G` of a lift in a commutative square, as a lift in the image of the
square. -/
-- The projection lemma needs the lift to compute.
@[expose, simps]
def LiftStruct.map {D : Type*} [Category* D] {A B X Y : C} {f : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y}
    {g : B ⟶ Y} {sq : CommSq f i p g} (d : sq.LiftStruct) (G : C ⥤ D) :
    (G.map_commSq sq).LiftStruct where
  l := G.map d.l
  fac_left := by rw [← G.map_comp, d.fac_left]
  fac_right := by rw [← G.map_comp, d.fac_right]

end CategoryTheory.CommSq
