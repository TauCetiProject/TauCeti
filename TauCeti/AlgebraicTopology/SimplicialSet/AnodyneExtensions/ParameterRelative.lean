/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterExtension

/-!
# Extending diagrams relative to a subcomplex of parameters

We keep the values on the prescribed parameters even outside the domain of the
initial family. First extend the family above its domain. The remaining inclusion
is an inner anodyne pushout-product.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace SSet.ParameterFamily

variable {X Y Q : SSet.{u}} {F : ParameterFamily X Y} {K D : X.Subcomplex}
    {U : Y.Subcomplex} [Q.Quasicategory]

/-- Extend the parameter family relative to `U`, whose values on the entire shape
are prescribed. Over the smaller shape the prescribed parameters must be among
the allowed ones. -/
public theorem exists_extension_relative (hk : innerAnodyneExtensions K.ι)
    (hv : ∀ x : X _⦋0⦌, x ∈ K.obj _) (hfin : (F.fibers K).Finite)
    (ha : ∀ {n} (x : X.obj n), x ∈ K.obj n → anodyneExtensions (F.fiber x).ι)
    (hu : ∀ {n} (x : X.obj n), x ∈ K.obj n → U ≤ F.fiber x)
    {f : (F.region K D ⊔ U.prod ⊤ : (Y ⊗ X).Subcomplex).toSSet ⟶ Q}
    (hf : Subcomplex.SharpOn f) :
    ∃ t : Y ⊗ X ⟶ Q, IsSharp t ∧ (F.region K D ⊔ U.prod ⊤).ι ≫ t = f := by
  let L := F.region K D ⊔ U.prod ⊤
  let j := Subcomplex.homOfLE (show F.region K D ≤ L from le_sup_left)
  let l : (U : SSet) ⊗ X ⟶ L := Subcomplex.lift (U.ι ▷ X) (by
    rintro n _ ⟨⟨u, x⟩, rfl⟩
    exact Or.inr ⟨u.property, trivial⟩)
  have hj : Subcomplex.SharpOn (j ≫ f) := fun e x h => hf e x (Or.inl h)
  obtain ⟨g, hg, he⟩ := exists_extension hk hv hfin ha hj
  have w : U.ι ▷ (K : SSet) ≫ Y ◁ K.ι ≫ g = (U : SSet) ◁ K.ι ≫ l ≫ f := by
    ext n s : 4
    exact congrArg (fun k : (F.region K D : SSet) ⟶ Q => k.app n
      ⟨(s.1.val, s.2.val), s.2.property, Or.inr (hu _ s.2.property _ s.1.property)⟩) he
  let po := Subcomplex.unionProd.isPushout U K
  let b := po.desc _ _ w
  have := innerAnodyneExtensions_unionProd_ι U K hk _
    (mem_innerFibrations (Limits.terminal.from Q))
  have sq : CommSq b (U.unionProd K).ι (Limits.terminal.from Q)
      (Limits.terminal.from (Y ⊗ X)) := ⟨Subsingleton.elim _ _⟩
  have h₁ : Y ◁ K.ι ≫ sq.lift = Y ◁ K.ι ≫ g := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, sq.fac_left,
      po.inl_desc, Subcomplex.unionProd.ι₁_ι]
  have h₂ : U.ι ▷ X ≫ sq.lift = l ≫ f := by
    rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left, po.inr_desc]
  refine ⟨sq.lift, (isSharp_iff _).2 fun e x => ?_, ?_⟩
  · have h := congrArg (fun k : Y ⊗ (K : SSet) ⟶ Q =>
      k.app _ (e, (K : SSet).σ 0 ⟨x, hv x⟩)) h₁
    change sq.lift.app _ (e, X.σ 0 x) = g.app _ (e, X.σ 0 x) at h
    rw [h]
    exact (isSharp_iff _).mp hg e x
  · ext n s : 4
    rcases s.property with h | h
    · exact (congrArg (fun k : Y ⊗ (K : SSet) ⟶ Q =>
        k.app n (s.val.1, ⟨s.val.2, h.1⟩)) h₁).trans
          (congrArg (fun k : (F.region K D : SSet) ⟶ Q => k.app n ⟨s.val, h⟩) he)
    · exact congrArg (fun k : (U : SSet) ⊗ X ⟶ Q =>
        k.app n (⟨s.val.1, h.1⟩, s.val.2)) h₂

end SSet.ParameterFamily
