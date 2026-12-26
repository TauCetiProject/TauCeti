/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Simplicial families of allowed parameters

The allowed parameters for a simplex of `X` form a subcomplex of `Y`. They
can only increase when the simplex is restricted along a simplex operator.
A diagram on the resulting region in `Y ⊗ X` is required to send edges of
the parameter simplicial set over constant edges of `X` to equivalences.

This file describes the operation of filling all parameters above one more
subcomplex of `X`. It separates gluing the diagrams from producing the extension
over the new piece.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace SSet

variable {X Y Q : SSet.{u}}

/-- A subcomplex of allowed parameters for each simplex. -/
structure ParameterFamily (X Y : SSet.{u}) where
  /-- The allowed parameters over a simplex. -/
  fiber : ∀ {n}, X.obj n → Y.Subcomplex
  /-- Restriction of a simplex can only enlarge its parameter subcomplex. -/
  mono : ∀ {n m} (θ : n ⟶ m) (x : X.obj n), fiber x ≤ fiber (X.map θ x)

/-- A map on a region of a product takes parameter edges over a fixed vertex
to equivalences. -/
def Subcomplex.SharpOn {L : (Y ⊗ X).Subcomplex} (f : (L : SSet) ⟶ Q) : Prop :=
  ∀ (e : Y _⦋1⦌) (x : X _⦋0⦌) (h : (e, X.σ 0 x) ∈ L.obj _),
    (Edge.mk' (f.app _ ⟨(e, X.σ 0 x), h⟩)).IsEquivalence

namespace ParameterFamily

variable (F : ParameterFamily X Y) (K D : X.Subcomplex)

/-- Over `K`, include all parameters above `D` and the prescribed parameters elsewhere. -/
def region : (Y ⊗ X).Subcomplex where
  obj _ := {s | s.2 ∈ K.obj _ ∧ (s.2 ∈ D.obj _ ∨ s.1 ∈ (F.fiber s.2).obj _)}
  map θ := by
    rintro ⟨y, x⟩ ⟨hx, hd | hy⟩
    · exact ⟨K.map θ hx, Or.inl (D.map θ hd)⟩
    · exact ⟨K.map θ hx, Or.inr (F.mono θ x _ ((F.fiber x).map θ hy))⟩

/-- The part of `K` over which all members of `U` are allowed. -/
def locus (U : Y.Subcomplex) : X.Subcomplex where
  obj _ := {x | x ∈ K.obj _ ∧ U ≤ F.fiber x}
  map θ _ h := ⟨K.map θ h.1, h.2.trans (F.mono θ _)⟩

lemma locus_le (U : Y.Subcomplex) : F.locus K U ≤ K := fun _ _ h => h.1

lemma region_mono {D D' : X.Subcomplex} (h : D ≤ D') : F.region K D ≤ F.region K D' :=
  fun _ _ hs => ⟨hs.1, hs.2.imp_left (h _ ·)⟩

/-- Put all parameters over a new subcomplex. -/
lemma region_sup {C : X.Subcomplex} (h : C ≤ K) :
    F.region K D ⊔ (⊤ : Y.Subcomplex).prod C = F.region K (D ⊔ C) := by
  refine le_antisymm (sup_le (F.region_mono K le_sup_left)
    (fun n _ hs => ⟨h n hs.2, Or.inl (Or.inr hs.2)⟩)) ?_
  rintro n ⟨y, x⟩ ⟨hx, (hd | hc) | hy⟩
  · exact Or.inl ⟨hx, Or.inl hd⟩
  · exact Or.inr ⟨trivial, hc⟩
  · exact Or.inl ⟨hx, Or.inr hy⟩

variable {F K D} {C : X.Subcomplex} {f : (F.region K D : SSet) ⟶ Q}

/-- A compatible diagram on the product with `C` yields an extension over the union. -/
theorem glue (hC : C ≤ K) (hf : Subcomplex.SharpOn f) (g : Y ⊗ (C : SSet) ⟶ Q)
    (hg : ∀ (e : Y _⦋1⦌) (x : (C : SSet) _⦋0⦌),
      (Edge.mk' (g.app _ (e, (C : SSet).σ 0 x))).IsEquivalence)
    (he : ∀ {n} (y : Y.obj n) (x : X.obj n) (hx : x ∈ C.obj n)
      (hl : (y, x) ∈ (F.region K D).obj n), g.app _ (y, ⟨x, hx⟩) = f.app _ ⟨(y, x), hl⟩) :
    ∃ t : (F.region K (D ⊔ C) : SSet) ⟶ Q, Subcomplex.SharpOn t ∧
      Subcomplex.homOfLE (F.region_mono K (show D ≤ D ⊔ C from le_sup_left)) ≫ t = f := by
  let L := F.region K D
  let B := (⊤ : Y.Subcomplex).prod C
  have sq : Subcomplex.BicartSq (L ⊓ B) L B (F.region K (D ⊔ C)) :=
    ⟨F.region_sup K D hC, rfl⟩
  let a : (B : SSet) ⟶ Q :=
    (Subcomplex.prodIso _ _).hom ≫ ((Subcomplex.topIso Y).hom ▷ (C : SSet)) ≫ g
  have hw : Subcomplex.homOfLE sq.le₁₂ ≫ f = Subcomplex.homOfLE sq.le₁₃ ≫ a := by
    ext n s : 4
    exact (he s.val.1 s.val.2 s.property.2.2 s.property.1).symm
  let po := Subcomplex.BicartSq.isPushout sq
  let t := po.desc f a hw
  have h₁ : Subcomplex.homOfLE sq.le₂₄ ≫ t = f := po.inl_desc _ _ _
  have h₂ : Subcomplex.homOfLE sq.le₃₄ ≫ t = a := po.inr_desc _ _ _
  refine ⟨t, ?_, h₁⟩
  intro e x hx
  have hs : (e, X.σ 0 x) ∈ (L ⊔ B).obj _ := by rw [sq.sup_eq]; exact hx
  rcases hs with hs | hs
  · have h := hf e x hs
    rw [← h₁] at h
    exact h
  · have hc : X.σ 0 x ∈ C.obj _ := hs.2
    have hx' : x ∈ C.obj _ := by
      have hm : X.δ (Fin.castSucc 0) (X.σ 0 x) ∈ C.obj _ :=
        C.map (SimplexCategory.δ (0 : Fin 2)).op hc
      simpa only [δ_comp_σ_self_apply] using hm
    have h := congrArg (fun z : (B : SSet) ⟶ Q => z.app _ ⟨(e, X.σ 0 x), hs⟩) h₂
    change t.app _ ⟨(e, X.σ 0 x), hx⟩ = g.app _ (e, (C : SSet).σ 0 ⟨x, hx'⟩) at h
    rw [h]
    exact hg _ _

end ParameterFamily

end SSet
