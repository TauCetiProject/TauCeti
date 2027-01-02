/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Homotopy

/-!
# Lifting up to homotopy, and homotopy equivalences between bifibrant objects

If a square formed with a fibration commutes up to left homotopy, then a map out of a cofibrant
object can be corrected within its homotopy class so that it commutes exactly
(`LeftHomotopyRel.exists_lift`); dually for cofibrations and maps into a fibrant object
(`RightHomotopyRel.exists_extension`).

A map between objects that are both fibrant and cofibrant is a weak equivalence as soon as it has
an inverse up to left homotopy. Together with Mathlib's `LeftHomotopyClass.whitehead` this
characterizes the weak equivalences between such objects. The hypotheses on the objects are removed
in `weakEquivalence_of_leftHomotopyRel_id`, whose proof uses the case treated here.

## References

* M. Hovey, *Model categories*, Proposition 1.2.8.
-/

public section

open CategoryTheory

universe v u

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- If `A` is cofibrant and `s : A ⟶ E` composed with a fibration `p : E ⟶ B` is left homotopic to
`f`, then `s` is left homotopic to a lift of `f` along `p`. -/
lemma LeftHomotopyRel.exists_lift {A E B : C} [IsCofibrant A]
    {s : A ⟶ E} {p : E ⟶ B} [Fibration p] {f : A ⟶ B}
    (h : LeftHomotopyRel (s ≫ p) f) :
    ∃ q : A ⟶ E, LeftHomotopyRel s q ∧ q ≫ p = f := by
  obtain ⟨P, _, ⟨h⟩⟩ := h.exists_good_cylinder
  obtain ⟨q, h', hlift⟩ := h.covering_homotopy p s
  exact ⟨q, h'.leftHomotopyRel, by rw [← h'.h₁, Category.assoc, hlift, h.h₁]⟩

/-- If `X` is fibrant and a cofibration `i : A ⟶ B` composed with `s : B ⟶ X` is right homotopic to
`f`, then `s` is right homotopic to an extension of `f` along `i`. -/
lemma RightHomotopyRel.exists_extension {A B X : C} [IsFibrant X]
    {i : A ⟶ B} [Cofibration i] {s : B ⟶ X} {f : A ⟶ X}
    (h : RightHomotopyRel (i ≫ s) f) :
    ∃ q : B ⟶ X, RightHomotopyRel s q ∧ i ≫ q = f := by
  obtain ⟨P, _, ⟨h⟩⟩ := h.exists_good_pathObject
  obtain ⟨q, h', hext⟩ := h.homotopy_extension i s
  exact ⟨q, h'.rightHomotopyRel, by rw [← h'.h₁, ← Category.assoc, hext, h.h₁]⟩

/-- A map between bifibrant objects with a two-sided inverse up to left homotopy is a weak
equivalence. This is the converse of `LeftHomotopyClass.whitehead`, and a step towards
`weakEquivalence_of_leftHomotopyRel_id`, which holds for arbitrary objects. -/
lemma weakEquivalence_of_leftHomotopyRel_id_of_bifibrant {X Y : C}
    [IsCofibrant X] [IsCofibrant Y] [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (g : Y ⟶ X)
    (hgf : LeftHomotopyRel (f ≫ g) (𝟙 X))
    (hfg : LeftHomotopyRel (g ≫ f) (𝟙 Y)) : WeakEquivalence f := by
  -- Factor `f` as a trivial cofibration `d.i` and a fibration `d.p`; the latter has a section, and
  -- is a retract of a map homotopic to the identity.
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f
  have : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
  have : IsFibrant d.Z := isFibrant_of_fibration d.p
  obtain ⟨j, _, hji⟩ := LeftHomotopyClass.whitehead d.i
  have hsec : LeftHomotopyRel ((g ≫ d.i) ≫ d.p) (𝟙 Y) := by
    simpa only [Category.assoc, d.fac] using hfg
  obtain ⟨q, hgq, hqp⟩ := hsec.exists_lift
  have hp : LeftHomotopyRel (j ≫ f) d.p := by
    have h := hji.postcomp d.p
    simpa only [Category.assoc, d.fac, Category.id_comp] using h
  have h₁ : LeftHomotopyRel (d.p ≫ q) (d.p ≫ (g ≫ d.i)) := by
    simpa only [Category.assoc] using (hgq.precomp d.p).symm
  have h₂ : LeftHomotopyRel (d.p ≫ (g ≫ d.i)) ((j ≫ f) ≫ (g ≫ d.i)) := by
    simpa only [Category.assoc] using (hp.postcomp (g ≫ d.i)).symm
  have h₃ : LeftHomotopyRel ((j ≫ f) ≫ (g ≫ d.i)) (j ≫ d.i) := by
    have h := (hgf.precomp j).postcomp d.i
    simpa only [Category.assoc, Category.comp_id] using h
  have hpq : LeftHomotopyRel (d.p ≫ q) (𝟙 d.Z) :=
    (h₁.trans h₂).trans (h₃.trans hji)
  have hpq_we : WeakEquivalence (d.p ≫ q) := by
    obtain ⟨P, ⟨h⟩⟩ := hpq
    exact (h.weakEquivalence_iff).2 inferInstance
  let hr : RetractArrow d.p (d.p ≫ q) :=
    { i := Arrow.homMk' (𝟙 d.Z) q
      r := Arrow.homMk' (𝟙 d.Z) d.p (by simp [Category.assoc, hqp])
      retract := by ext <;> simp [hqp] }
  have hp_we : WeakEquivalence d.p := by
    rw [weakEquivalence_iff]
    exact MorphismProperty.of_retract hr hpq_we.mem
  let _ : WeakEquivalence d.p := hp_we
  rw [← d.fac]
  infer_instance

end HomotopicalAlgebra
