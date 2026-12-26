/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Products with glued schemes

Let a scheme `P` over `S` be glued from `X` and `Y` along a common open `U`, that is, let `P` be the
pushout of open immersions `X ← U → Y` over `S`. For every scheme `G` over `S`, the product
`G ×_S P` is then glued from `G ×_S X` and `G ×_S Y` along `G ×_S U`: the functor `G ×_S -`
preserves pushouts of open immersions. This gives access to morphisms out of `G ×_S P`, for instance
the action morphism of a group scheme `G` on `P` (`CategoryTheory.IsPushout.modObj`).

## References

* The Stacks Project, Section 26.14, *Gluing schemes* (Tag 01JA).
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (G : Over S) {U X Y : Over S}

/-- **Products of schemes commute with gluing along opens**: the functor `G ×_S -` preserves
pushouts of open immersions of schemes over `S`. -/
instance preservesColimit_span_tensorLeft (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f.left]
    [IsOpenImmersion g.left] : PreservesColimit (span f g) (tensorLeft G) := by
  -- It suffices to consider the pushout `P` of the underlying schemes, with its two charts.
  let P : Over S := Over.mk (pushout.desc X.hom Y.hom (by rw [Over.w, Over.w]) :
    pushout f.left g.left ⟶ S)
  let i : X ⟶ P := Over.homMk (pushout.inl f.left g.left) (pushout.inl_desc _ _ _)
  let j : Y ⟶ P := Over.homMk (pushout.inr f.left g.left) (pushout.inr_desc _ _ _)
  have h : IsPushout f g i j :=
    .of_map_of_faithful (Over.forget S) (.of_hasPushout f.left g.left)
  -- The scheme glued from `G ×_S X` and `G ×_S Y` along `G ×_S U` is the fibre product `G ×_S P`.
  have hP := Hom.isPullback_pushout_map_desc_of_isPullback f.left g.left (G ◁ f).left (G ◁ g).left
    _ _ _ X.hom Y.hom (by rw [Over.w, Over.w])
    (pushout.desc (pullback.fst G.hom X.hom) (pullback.fst G.hom Y.hom) (by simp)) G.hom
    (Over.isPullback_whiskerLeft G f) (Over.isPullback_whiskerLeft G g)
    (by simpa using (IsPullback.of_hasPullback G.hom X.hom).flip)
    (by simpa using (IsPullback.of_hasPullback G.hom Y.hom).flip)
  have hG : IsPullback (pullback.snd G.hom P.hom) (pullback.fst G.hom P.hom) P.hom G.hom :=
    (IsPullback.of_hasPullback G.hom P.hom).flip
  let e : pushout (G ◁ f).left (G ◁ g).left ≅ (G ⊗ P).left := hP.isoIsPullback _ _ hG
  have h₁ : e.hom ≫ pullback.snd G.hom P.hom = _ := hP.isoIsPullback_hom_fst _ _ hG
  have h₂ : e.hom ≫ pullback.fst G.hom P.hom = _ := hP.isoIsPullback_hom_snd _ _ hG
  have hS : IsPushout (G ◁ f).left (G ◁ g).left (G ◁ i).left (G ◁ j).left :=
    (IsPushout.of_hasPushout _ _).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp)
      (by simp) (hG.hom_ext (by simp [i, h₁]) (by simp [i, h₂]))
      (hG.hom_ext (by simp [j, h₁]) (by simp [j, h₂]))
  exact h.preservesColimit_span_iff.mpr (.of_map_of_faithful (Over.forget S) hS)

end AlgebraicGeometry.Scheme
