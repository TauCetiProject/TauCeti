/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Sheafification of presheaves of small sets on large sites

Let `(C, J)` be a site with objects in `Type u` and morphisms in `Type v`. Presheaves with values in
`Type (max u v)` always have a sheafification, but presheaves with values in a smaller universe
`Type w` need not: the plus construction takes a colimit over all covering sieves. We say that `J`
*has cofinal `w`-small covers* (`CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers`) if
every object `X` has a `w`-small family of morphisms to `X` such that, for every covering sieve `R`
of `X`, the members of the family that lie in `R` generate a covering sieve. The big étale and fppf
sites of a scheme in `Scheme.{u}` have cofinal `u`-small covers. This property can fail for big fpqc
sites.

Under this condition, presheaves with values in `Type w` have a left exact sheafification, and the
morphisms that it inverts are the locally bijective ones. The sheafification is the one in
`Type (max u v w)`: a section `s` of it over `X` is determined by the sections of the presheaf on
the members of the family that represent the restrictions of `s`, so these sections form a
`w`-small set.

## Main declarations

* `CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers`: every object has a `w`-small family
  of morphisms that generates a cofinal set of covering sieves.
* `CategoryTheory.GrothendieckTopology.hasCofinalSmallCovers_of_small`: the property holds if the
  slices of `C` have `w`-small sets of objects.
* `CategoryTheory.GrothendieckTopology.hasCofinalSmallCovers_over`: the property passes to slices.
* `CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers.small_obj`: a separated presheaf with a
  locally surjective morphism from a presheaf with `w`-small sections has `w`-small sections.
* `CategoryTheory.Sheaf.essImage_sheafCompose_uliftFunctor_iff`: a sheaf of types comes from a
  smaller universe if and only if its sections are small.
* `CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers.hasSheafify` and
  `CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers.wEqualsLocallyBijective`: the
  sheafification of presheaves with values in `Type w`. The universe lift preserves it
  (`HasCofinalSmallCovers.preservesSheafification_uliftFunctor`).

## References

* W. C. Waterhouse, *Basically bounded functors and flat sheaves*, Pacific J. Math. 57 (1975), for
  a presheaf without fpqc sheafification.
-/

public section

universe w w' v u

open CategoryTheory Limits Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

variable {J} in
/-- A sheaf of types comes from a sheaf with values in the smaller universe `Type w` if and only if
its sections are `w`-small. -/
theorem Sheaf.essImage_sheafCompose_uliftFunctor_iff (F : Sheaf J (Type (max w w'))) :
    (sheafCompose J uliftFunctor.{w', w}).essImage F ↔ ∀ X, Small.{w} (F.obj.obj X) := by
  refine ⟨fun ⟨G, ⟨e⟩⟩ X ↦ ?_, fun _ ↦ ?_⟩
  · exact ⟨G.obj.obj X,
      ⟨(((sheafToPresheaf J _).mapIso e).app X).toEquiv.symm.trans Equiv.ulift⟩⟩
  · let e : FunctorToTypes.shrink.{w} F.obj ⋙ uliftFunctor.{w', w} ≅ F.obj :=
      NatIso.ofComponents (fun X ↦ (Equiv.ulift.trans (equivShrink _).symm).toIso)
    refine ⟨⟨FunctorToTypes.shrink.{w} F.obj, ?_⟩, ⟨ObjectProperty.isoMk _ e⟩⟩
    rw [isSheaf_iff_isSheaf_of_type, ← Presieve.isSheaf_comp_uliftFunctor_iff.{w, w'},
      ← isSheaf_iff_isSheaf_of_type]
    exact (Presheaf.isSheaf_of_iso_iff e).2 F.property

namespace GrothendieckTopology

/-- The Grothendieck topology `J` has cofinal `w`-small covers if every object `X` has a family of
morphisms to `X`, indexed by a type in `Type w`, such that for every covering sieve `R` of `X` the
members of the family that lie in `R` generate a covering sieve. -/
class HasCofinalSmallCovers : Prop where
  exists_ofArrows_mem (X : C) : ∃ (ι : Type w) (Y : ι → C) (f : ∀ i, Y i ⟶ X), ∀ R ∈ J X,
    Sieve.ofArrows (fun i : { i // R (f i) } ↦ Y i) (fun i ↦ f i) ∈ J X

/-- If every object of `C` has only `w`-small many morphisms to it, then every topology on `C` has
cofinal `w`-small covers. By `small_max`, this applies to `C : Type u` with morphisms in `Type v`
for the universe `max u v w`. -/
lemma hasCofinalSmallCovers_of_small [∀ X : C, Small.{w} (Over X)] :
    HasCofinalSmallCovers.{w} J where
  exists_ofArrows_mem X := by
    let e := equivShrink.{w} (Over X)
    refine ⟨Shrink.{w} (Over X), fun i ↦ (e.symm i).left, fun i ↦ (e.symm i).hom, fun R hR ↦ ?_⟩
    refine J.superset_covering (fun Y g hg ↦ ?_) hR
    obtain ⟨i, hi⟩ := e.symm.surjective (Over.mk g)
    have hle : Sieve.ofArrows (fun i : { i // R (e.symm i).hom } ↦ (e.symm i).left)
        (fun i ↦ (e.symm i).hom) (Over.mk g).hom := by
      rw [← hi]
      exact Sieve.ofArrows_mk _ _ (⟨i, by rw [hi]; exact hg⟩ : { i // R (e.symm i).hom })
    exact hle

/-- If `J` has cofinal `w`-small covers, so have its slices. -/
instance hasCofinalSmallCovers_over [HasCofinalSmallCovers.{w} J] (U : C) :
    HasCofinalSmallCovers.{w} (J.over U) where
  exists_ofArrows_mem (X : Over U) := by
    obtain ⟨ι, Y, f, h⟩ := HasCofinalSmallCovers.exists_ofArrows_mem.{w} (J := J) X.left
    refine ⟨ι, fun i ↦ Over.mk (f i ≫ X.hom), fun i ↦ Over.homMk (f i), fun R hR ↦ ?_⟩
    obtain ⟨R, rfl⟩ := (Sieve.overEquiv X).symm.surjective R
    rw [mem_over_iff, OrderIso.apply_symm_apply] at hR
    rw [mem_over_iff, Sieve.overEquiv_ofArrows]
    exact h R hR

/-- If `J` has cofinal `w`-small covers and `φ : P ⟶ F` is a locally surjective morphism to a
separated presheaf, then `F` has `w`-small sections when `P` has. -/
theorem HasCofinalSmallCovers.small_obj [HasCofinalSmallCovers.{w} J] {P F : Cᵒᵖ ⥤ Type w'}
    (φ : P ⟶ F) [Presheaf.IsLocallySurjective J φ] (hF : Presieve.IsSeparated J F)
    [∀ X, Small.{w} (P.obj X)] (X : Cᵒᵖ) : Small.{w} (F.obj X) := by
  obtain ⟨ι, Y, f, h⟩ := exists_ofArrows_mem.{w} (J := J) X.unop
  -- A section `s` is determined by the sections of `P` over the `Y i` that map to the `s|_{Y i}`.
  let g (s : F.obj X) (i : ι) : Set (P.obj (op (Y i))) := {p | φ.app _ p = F.map (f i).op s}
  refine small_of_injective (f := g) fun s t hst ↦
    (hF _ (h _ (Presheaf.imageSieve_mem J φ s))).ext ?_
  rintro _ _ ⟨_, a, _, ⟨i, p, hp⟩, rfl⟩
  have hp' : φ.app _ p = F.map (f i).op t := (Set.ext_iff.1 (congrFun hst i) p).1 hp
  simp only [op_comp, Functor.map_comp_apply]
  exact congrArg (F.map a.op) (hp.symm.trans hp')

namespace HasCofinalSmallCovers

variable [HasCofinalSmallCovers.{w} J]

/-- The sheafification in `Type (max w v u)` of a presheaf with values in `Type w` comes from a
sheaf with values in `Type w`. -/
private theorem essImage_presheafToSheaf (P : Cᵒᵖ ⥤ Type w) :
    (sheafCompose J uliftFunctor.{max v u, w}).essImage
      ((presheafToSheaf J (Type (max w v u))).obj (P ⋙ uliftFunctor.{max v u})) := by
  have (X : Cᵒᵖ) : Small.{w} ((P ⋙ uliftFunctor.{max v u}).obj X) :=
    inferInstanceAs (Small.{w} (ULift.{max v u} (P.obj X)))
  exact (Sheaf.essImage_sheafCompose_uliftFunctor_iff _).2 <|
    small_obj.{w} J (CategoryTheory.toSheafify J (P ⋙ uliftFunctor.{max v u}))
      ((isSheaf_iff_isSheaf_of_type J _).1 (presheafToSheaf J _ |>.obj _).property).isSeparated

/-- The sheafification functor for presheaves with values in `Type w`, obtained from the one in
`Type (max w v u)`. -/
private noncomputable def sheafification : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf J (Type w) :=
  Functor.essImage.liftFunctor
    ((Functor.whiskeringRight _ _ _).obj uliftFunctor.{max v u, w} ⋙
      presheafToSheaf J (Type (max w v u)))
    (sheafCompose J uliftFunctor.{max v u, w}) (essImage_presheafToSheaf J)

/-- `sheafification J` is the sheafification in `Type (max w v u)`, up to the universe lift. -/
private noncomputable def sheafificationCompIso :
    sheafification J ⋙ sheafCompose J uliftFunctor.{max v u, w} ≅
      (Functor.whiskeringRight _ _ _).obj uliftFunctor.{max v u, w} ⋙
        presheafToSheaf J (Type (max w v u)) :=
  Functor.essImage.liftFunctorCompIso _ _ _

/-- `sheafification J` is left adjoint to the inclusion of sheaves, as the universe lifts are fully
faithful. -/
private noncomputable def adjunction : sheafification.{w} J ⊣ sheafToPresheaf J (Type w) :=
  (sheafificationAdjunction J (Type (max w v u))).restrictFullyFaithful
    (fullyFaithfulULiftFunctor.whiskeringRight _) (.ofFullyFaithful _)
    (sheafificationCompIso J).symm (Iso.refl _)

/-- If `J` has cofinal `w`-small covers, presheaves with values in `Type w` have a left exact
sheafification. -/
instance hasSheafify : HasSheafify J (Type w) :=
  have : PreservesFiniteLimits (sheafification.{w} J ⋙ sheafCompose J uliftFunctor.{max v u, w}) :=
    preservesFiniteLimits_of_natIso (sheafificationCompIso J).symm
  have := preservesFiniteLimits_of_reflects_of_preserves (sheafification.{w} J)
    (sheafCompose J uliftFunctor.{max v u, w})
  .mk' J _ (adjunction J)

/-- If `J` has cofinal `w`-small covers, a morphism of presheaves with values in `Type w` becomes an
isomorphism after sheafification if and only if it is locally bijective. -/
instance wEqualsLocallyBijective : J.WEqualsLocallyBijective (Type w) where
  iff f := by
    rw [← Presheaf.isLocallyInjective_whiskerRight_uliftFunctor_iff.{w, max v u},
      ← Presheaf.isLocallySurjective_whiskerRight_uliftFunctor_iff.{w, max v u},
      ← J.W_iff_isLocallyBijective, J.W_iff, J.W_iff]
    have e := (adjunction.{w} J).leftAdjointUniq (sheafificationAdjunction J (Type w))
    rw [← NatIso.isIso_map_iff e,
      ← isIso_iff_of_reflects_iso _ (sheafCompose J uliftFunctor.{max v u, w})]
    exact NatIso.isIso_map_iff (sheafificationCompIso J) f

/-- If `J` has cofinal `w`-small covers, the universe lift from `Type w` to `Type (max w v u)`
preserves sheafification. -/
instance preservesSheafification_uliftFunctor :
    J.PreservesSheafification uliftFunctor.{max v u, w} where
  le P Q f hf := by
    rw [MorphismProperty.inverseImage_iff, J.W_iff_isLocallyBijective]
    simpa using (J.W_iff_isLocallyBijective f).1 hf

end HasCofinalSmallCovers

end GrothendieckTopology

end CategoryTheory
