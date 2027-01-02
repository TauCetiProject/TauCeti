/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterInduction
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Sharp

/-!
# Extending a diagram with varying parameters

Suppose `K ⊆ X` is inner anodyne and the parameter subcomplexes over `K` range over
a finite family of anodyne subcomplexes of `Y`. A diagram in a quasicategory on
the given parameter region over `K` extends to all of `Y ⊗ X`, subject to sending
parameter edges over fixed vertices to equivalences.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace SSet.ParameterFamily

variable {X Y Q : SSet.{u}} {F : ParameterFamily X Y} {K D : X.Subcomplex}
  {f : (F.region K D : SSet) ⟶ Q} [Q.Quasicategory]

/-- Extend a diagram over the locus of a single maximal remaining fiber. -/
private theorem fill_locus (hf : Subcomplex.SharpOn f) (U : Y.Subcomplex)
    (hu : anodyneExtensions U.ι)
    (he : ∀ {n} (x : X.obj n), x ∈ (F.locus K U).obj n → x ∉ D.obj n → F.fiber x = U) :
    ∃ t : (F.region K (D ⊔ F.locus K U) : SSet) ⟶ Q, Subcomplex.SharpOn t ∧
      Subcomplex.homOfLE
        (F.region_mono K (show D ≤ D ⊔ F.locus K U from le_sup_left)) ≫ t = f := by
  let C := F.locus K U
  let S := D ⊓ C
  let j := Subcomplex.homOfLE (show S ≤ C from inf_le_right)
  let a : (U : SSet) ⊗ (C : SSet) ⟶ F.region K D :=
    Subcomplex.lift (U.ι ⊗ₘ C.ι) (by
      rintro n _ ⟨⟨y, x⟩, rfl⟩
      exact ⟨x.property.1, Or.inr (x.property.2 _ y.property)⟩)
  let b : Y ⊗ (S : SSet) ⟶ F.region K D :=
    Subcomplex.lift (Y ◁ S.ι) (by
      rintro n _ ⟨⟨_, x⟩, rfl⟩
      exact ⟨x.property.2.1, Or.inl x.property.1⟩)
  have ha : IsSharp (a ≫ f) := (isSharp_iff _).2 fun e x => hf e.val x.val _
  have hb : IsSharp (b ≫ f) := (isSharp_iff _).2 fun e x => hf e x.val _
  obtain ⟨g, hg, hl, hr⟩ := exists_isSharp_extension U.ι hu j _ _ ha hb (by rfl)
  refine glue (F.locus_le K U) hf g ((isSharp_iff g).mp hg) ?_
  intro n y x hx h
  by_cases hd : x ∈ D.obj n
  · exact congrArg (fun k : Y ⊗ (S : SSet) ⟶ Q => k.app n (y, ⟨x, hd, hx⟩)) hr
  · have hy : y ∈ U.obj n := by
      rw [← he x hx hd]
      exact h.2.resolve_left hd
    exact congrArg (fun k : (U : SSet) ⊗ (C : SSet) ⟶ Q =>
      k.app n (⟨y, hy⟩, ⟨x, hx⟩)) hl

/-- A finite family of anodyne parameter inclusions over an inner anodyne
subcomplex suffices for extension to the full product. The extension agrees
strictly with the given family, including all prescribed values above `D`. -/
public theorem exists_extension (hk : innerAnodyneExtensions K.ι)
    (hv : ∀ x : X _⦋0⦌, x ∈ K.obj _) (hfin : (F.fibers K).Finite)
    (ha : ∀ {n} (x : X.obj n), x ∈ K.obj n → anodyneExtensions (F.fiber x).ι)
    (hf : Subcomplex.SharpOn f) :
    ∃ t : Y ⊗ X ⟶ Q, IsSharp t ∧ (F.region K D).ι ≫ t = f := by
  let M (B : X.Subcomplex) := ∀ g : (F.region K B : SSet) ⟶ Q, Subcomplex.SharpOn g →
    ∃ t : Y ⊗ X ⟶ Q, IsSharp t ∧ (F.region K B).ι ≫ t = g
  suffices M D from this f hf
  apply F.induction K hfin M
  · intro B hb g hg
    obtain ⟨t, ht, he⟩ := exists_extension_of_le hk hv hb hg
    exact ⟨t, (isSharp_iff _).mpr ht, he⟩
  · rintro B _ ⟨n, x, hx, rfl⟩ he ih g hg
    obtain ⟨g', hg', e⟩ := fill_locus hg _ (ha _ hx) he
    obtain ⟨t, ht, et⟩ := ih g' hg'
    refine ⟨t, ht, ?_⟩
    rw [← e, ← et, Subcomplex.homOfLE_ι_assoc]

end SSet.ParameterFamily
