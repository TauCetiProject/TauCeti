/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Grassmannian.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.GroupScheme
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward

/-!
# The universal family over the Hopf-ideal locus of a group scheme over an arbitrary base

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, and let
`k` be a natural number. The relative Grassmannian `G(k, π_* 𝒪_G)` of the function algebra carries
the universal quotient closed subscheme `Q ⊆ G(k, π_* 𝒪_G) ×_X G`
(`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalIdeal`), and the closed subscheme
`L ⊆ G(k, π_* 𝒪_G)` of Hopf ideals (`CategoryTheory.Over.grassmannianHopfIdealLocus`). This file
defines the **universal family over the Hopf-ideal locus**, the base change
`Z = Q ×_{G(k, π_* 𝒪_G)} L` of `Q` to `L` (`CategoryTheory.Over.grassmannianHopfIdealLocusFamily`),
and proves that it is finite, flat and of finite presentation over `L`, of constant rank `k`. This
is the relative form of the corresponding statements over an affine base, for
`Module.Grassmannian.schemeHopfIdealLocusFamily`.

The proof is local on `L`. Over an affine open `U` of `X`, write `R = Γ(X, U)` and
`H = Γ(G ×_X Spec R, ⊤)` for the coordinate Hopf algebra of the base change of `G` to `U`, and
`e : G(k, Γ(π_* 𝒪_G, U)) ≅ G(k, H)` for the isomorphism of Grassmannians induced by
`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`. Then:

* the part of `G(k, π_* 𝒪_G) ×_X G` over `U` is identified with `G(k, H) ×_{Spec R} Spec H`,
  compatibly with `e` (`AlgebraicGeometry.Scheme.Hom.grassmannianPullbackChartHom`), and the
  universal quotient closed subscheme restricts to that of `H`
  (`AlgebraicGeometry.Scheme.Hom.comap_pullbackFst_grassmannianUniversalIdeal`);
* the part `L_U` of `L` over `U` is carried by `e` into the closed subscheme of Hopf ideals of
  `G(k, H)` (`CategoryTheory.Over.comap_grassmannianι_grassmannianHopfIdealLocus`).

Pasting the resulting cartesian squares, the base change of `Z ⟶ L` to `L_U` is also the base
change of the universal family `Module.Grassmannian.schemeHopfIdealLocusFamily R H k` along the
induced morphism from `L_U` to the Hopf-ideal locus of `G(k, H)`. Finiteness, flatness and finite
presentation are stable under base change and local on the target, and so is the rank, so all four
statements follow from the affine ones.

That `Z` is a closed subgroup scheme of the base change of `G` to `L`, and its compatibility with
base change on `X`, are not treated here.

## Main definitions

* `CategoryTheory.Over.grassmannianHopfIdealLocusFamily G k`: the universal family over the
  Hopf-ideal locus of `G(k, π_* 𝒪_G)`.
* `CategoryTheory.Over.grassmannianHopfIdealLocusFamilyHom G k`: its projection to the Hopf-ideal
  locus.
* `CategoryTheory.Over.grassmannianHopfIdealLocusFamilyι G k`: its inclusion into the universal
  quotient closed subscheme of `G(k, π_* 𝒪_G) ×_X G`, a closed immersion.

## Main results

* `CategoryTheory.Over.isPullback_grassmannianHopfIdealLocusFamily`: the family is the base change
  of the universal quotient closed subscheme to the Hopf-ideal locus.
* `CategoryTheory.Over.isFinite_grassmannianHopfIdealLocusFamilyHom`,
  `CategoryTheory.Over.flat_grassmannianHopfIdealLocusFamilyHom` and
  `CategoryTheory.Over.locallyOfFinitePresentation_grassmannianHopfIdealLocusFamilyHom`: the family
  is finite locally free over the Hopf-ideal locus.
* `CategoryTheory.Over.finrank_grassmannianHopfIdealLocusFamilyHom`: it has constant rank `k`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its universal quotient.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Module.Grassmannian Scheme.IdealSheafData

namespace CategoryTheory.Over

variable {X : Scheme.{u}} (G : Over X) [GrpObj G] [IsAffineHom G.hom] (k : ℕ)

/-- The **universal family over the Hopf-ideal locus**: for a group scheme `G` affine over `X`, the
base change of the universal quotient closed subscheme of `G(k, π_* 𝒪_G) ×_X G`
(`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalIdeal`) to the closed subscheme of Hopf ideals
of `G(k, π_* 𝒪_G)` (`CategoryTheory.Over.grassmannianHopfIdealLocus`). It is finite locally free of
rank `k` over the Hopf-ideal locus. -/
noncomputable def grassmannianHopfIdealLocusFamily : Scheme.{u} :=
  Limits.pullback ((G.hom.grassmannianUniversalIdeal k).subschemeι ≫ pullback.fst _ _)
    (G.grassmannianHopfIdealLocus k).subschemeι

/-- The projection of the universal family over the Hopf-ideal locus to the Hopf-ideal locus. It
is finite locally free of rank `k`
(`CategoryTheory.Over.finrank_grassmannianHopfIdealLocusFamilyHom`). -/
noncomputable def grassmannianHopfIdealLocusFamilyHom :
    G.grassmannianHopfIdealLocusFamily k ⟶ (G.grassmannianHopfIdealLocus k).subscheme :=
  pullback.snd _ _

/-- The inclusion of the universal family over the Hopf-ideal locus into the universal quotient
closed subscheme of `G(k, π_* 𝒪_G) ×_X G`. It is a closed immersion, as the base change of the
inclusion of the Hopf-ideal locus. -/
noncomputable def grassmannianHopfIdealLocusFamilyι :
    G.grassmannianHopfIdealLocusFamily k ⟶ (G.hom.grassmannianUniversalIdeal k).subscheme :=
  pullback.fst _ _

/-- The universal family over the Hopf-ideal locus is the base change of the universal quotient
closed subscheme to the Hopf-ideal locus. -/
theorem isPullback_grassmannianHopfIdealLocusFamily :
    IsPullback (G.grassmannianHopfIdealLocusFamilyι k) (G.grassmannianHopfIdealLocusFamilyHom k)
      ((G.hom.grassmannianUniversalIdeal k).subschemeι ≫ pullback.fst _ _)
      (G.grassmannianHopfIdealLocus k).subschemeι :=
  IsPullback.of_hasPullback _ _

instance isClosedImmersion_grassmannianHopfIdealLocusFamilyι :
    IsClosedImmersion (G.grassmannianHopfIdealLocusFamilyι k) :=
  MorphismProperty.of_isPullback (G.isPullback_grassmannianHopfIdealLocusFamily k).flip
    inferInstance

section AffineOpen

variable (U : X.affineOpens)

/-- The isomorphism `G(k, Γ(π_* 𝒪_G, U)) ≅ G(k, Γ(G ×_X Spec Γ(X, U), ⊤))` of Grassmannians over
`Spec Γ(X, U)` induced by the identification of the sections of `π_* 𝒪_G` over an affine open `U`
with the coordinate Hopf algebra of the base change of `G` to `U`. -/
private noncomputable abbrev chartIso :
    Scheme.Modules.grassmannianChart G.hom.pushforwardStructureAlgebra.X k U ≅
      scheme Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k :=
  schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)

/-- The part over an affine open `U` of the universal quotient closed subscheme of
`G(k, π_* 𝒪_G) ×_X G`. -/
private noncomputable abbrev universalIdealOver :
    (Limits.pullback
      (pullback.fst (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) G.hom)
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)).IdealSheafData :=
  (G.hom.grassmannianUniversalIdeal k).comap (pullback.fst _ _)

omit [GrpObj G] in
/-- The part over an affine open `U` of the universal quotient closed subscheme is the base change
of the universal quotient closed subscheme along the part `G(k, Γ(π_* 𝒪_G, U))` of the relative
Grassmannian over `U`. -/
private theorem isPullback_universalIdealOver :
    IsPullback (subschemeMap (G.universalIdealOver k U) (G.hom.grassmannianUniversalIdeal k)
        (pullback.fst _ _) (le_map_comap _ _))
      ((G.universalIdealOver k U).subschemeι ≫ pullback.snd _ _)
      ((G.hom.grassmannianUniversalIdeal k).subschemeι ≫ pullback.fst _ _)
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U) :=
  IsPullback.paste_vert
    (isPullback_of_isClosedImmersion _ _ _ _ (subschemeMap_subschemeι _ _ _ _).symm
      (by rw [ker_subschemeι, ker_subschemeι])).flip
    (IsPullback.of_hasPullback _ _)

omit [GrpObj G] in
/-- The part over an affine open `U` of the universal quotient closed subscheme is also the base
change, along the isomorphism `chartIso`, of the universal quotient closed subscheme of the
Grassmannian of the coordinate Hopf algebra `Γ(G ×_X Spec Γ(X, U), ⊤)`. -/
private theorem isPullback_universalIdealOver_schemeUniversalIdeal :
    IsPullback (subschemeMap (G.universalIdealOver k U)
        (schemeUniversalIdeal Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k)
        (G.hom.grassmannianPullbackChartHom k U)
        (by
          simp only [universalIdealOver, Scheme.Hom.comap_pullbackFst_grassmannianUniversalIdeal]
          exact le_map_comap _ _))
      ((G.universalIdealOver k U).subschemeι ≫ pullback.snd _ _)
      ((schemeUniversalIdeal Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
        k).subschemeι ≫ pullback.fst _ _)
      (G.chartIso k U).hom :=
  IsPullback.paste_vert
    (isPullback_of_isClosedImmersion _ _ _ _ (subschemeMap_subschemeι _ _ _ _).symm
      (by
        simp only [ker_subschemeι, universalIdealOver,
          Scheme.Hom.comap_pullbackFst_grassmannianUniversalIdeal])).flip
    (IsPullback.of_horiz_isIso ⟨G.hom.grassmannianPullbackChartHom_fst k U⟩)

/-- The morphism from the part over an affine open `U` of the Hopf-ideal locus of
`G(k, π_* 𝒪_G)` to the Hopf-ideal locus of the Grassmannian of `Γ(G ×_X Spec Γ(X, U), ⊤)`, induced
by `chartIso`. -/
private noncomputable def toSchemeHopfIdealLocus :
    Limits.pullback (G.grassmannianHopfIdealLocus k).subschemeι
        (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U) ⟶
      (schemeHopfIdealLocus Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
        k).subscheme :=
  IsClosedImmersion.lift (subschemeι _) (pullback.snd _ _ ≫ (G.chartIso k U).hom) <| by
    rw [ker_subschemeι, Scheme.Hom.ker_comp, le_map_iff_comap_le]
    refine (G.comap_grassmannianι_grassmannianHopfIdealLocus k U).symm.trans_le ?_
    rw [← le_map_iff_comap_le, ← Scheme.Hom.ker_comp, ← pullback.condition, Scheme.Hom.ker_comp]
    calc G.grassmannianHopfIdealLocus k = (⊥ : Scheme.IdealSheafData _).map (subschemeι _) := by
          rw [Scheme.IdealSheafData.map_bot, ker_subschemeι]
      _ ≤ _ := map_mono _ bot_le

@[reassoc]
private theorem toSchemeHopfIdealLocus_subschemeι :
    G.toSchemeHopfIdealLocus k U ≫ subschemeι _ = pullback.snd _ _ ≫ (G.chartIso k U).hom :=
  IsClosedImmersion.lift_fac _ _ _

/-- **The universal family over the part of the Hopf-ideal locus over an affine open.** Over the
part `L_U` of the Hopf-ideal locus over an affine open `U` of `X`, the universal family is the base
change of the universal family over the Hopf-ideal locus of the Grassmannian of the coordinate Hopf
algebra `Γ(G ×_X Spec Γ(X, U), ⊤)`: some morphism `x` to `L_U` is a base change both of
`grassmannianHopfIdealLocusFamilyHom G k` along `L_U ⟶ L` and of
`Module.Grassmannian.schemeHopfIdealLocusFamilyHom` along `toSchemeHopfIdealLocus`. -/
private theorem exists_isPullback_grassmannianHopfIdealLocusFamilyHom :
    ∃ (W : Scheme.{u}) (x : W ⟶ Limits.pullback (G.grassmannianHopfIdealLocus k).subschemeι
        (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U))
      (t : W ⟶ G.grassmannianHopfIdealLocusFamily k)
      (t' : W ⟶ schemeHopfIdealLocusFamily Γ(X, U.val)
        Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k),
      IsPullback t x (G.grassmannianHopfIdealLocusFamilyHom k) (pullback.fst _ _) ∧
        IsPullback t' x (schemeHopfIdealLocusFamilyHom _ _ k) (G.toSchemeHopfIdealLocus k U) := by
  have hW := IsPullback.of_hasPullback
    ((G.universalIdealOver k U).subschemeι ≫ pullback.snd _ _)
    (pullback.snd (G.grassmannianHopfIdealLocus k).subschemeι
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U))
  have h₁ := hW.paste_horiz (G.isPullback_universalIdealOver k U)
  rw [← pullback.condition] at h₁
  have h₂ := hW.paste_horiz (G.isPullback_universalIdealOver_schemeUniversalIdeal k U)
  rw [← toSchemeHopfIdealLocus_subschemeι] at h₂
  exact ⟨_, _, _, _, h₁.of_right' (G.isPullback_grassmannianHopfIdealLocusFamily k),
    h₂.of_right' (isPullback_schemeHopfIdealLocusFamily _ _ k)⟩

end AffineOpen

/-- The open cover of the Hopf-ideal locus by its parts over the affine opens of `X`. -/
private noncomputable abbrev hopfIdealLocusOpenCover :
    (G.grassmannianHopfIdealLocus k).subscheme.OpenCover :=
  (Scheme.Modules.grassmannianOpenCover G.hom.pushforwardStructureAlgebra.X k).pullback₁
    (G.grassmannianHopfIdealLocus k).subschemeι

/-- A property of morphisms which is stable under base change and local on the target holds for
the universal family over the Hopf-ideal locus as soon as it holds, for every affine open `U` of
`X`, for the universal family over the Hopf-ideal locus of the Grassmannian of the coordinate Hopf
algebra `Γ(G ×_X Spec Γ(X, U), ⊤)`. -/
private theorem grassmannianHopfIdealLocusFamilyHom_of_forall {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    (hP : ∀ U : X.affineOpens, P (schemeHopfIdealLocusFamilyHom Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k)) :
    P (G.grassmannianHopfIdealLocusFamilyHom k) := by
  refine IsZariskiLocalAtTarget.of_openCover (G.hopfIdealLocusOpenCover k)
    fun (U : X.affineOpens) ↦ ?_
  obtain ⟨W, x, t, t', h, h'⟩ := G.exists_isPullback_grassmannianHopfIdealLocusFamilyHom k U
  have hx : P x := MorphismProperty.of_isPullback h' (hP U)
  rw [← h.isoPullback_hom_snd] at hx
  exact (P.cancel_left_of_respectsIso h.isoPullback.hom _).1 hx

/-- The universal family over the Hopf-ideal locus is finite over the Hopf-ideal locus. -/
instance isFinite_grassmannianHopfIdealLocusFamilyHom :
    IsFinite (G.grassmannianHopfIdealLocusFamilyHom k) :=
  G.grassmannianHopfIdealLocusFamilyHom_of_forall k fun _ ↦ inferInstance

/-- The universal family over the Hopf-ideal locus is flat over the Hopf-ideal locus. -/
instance flat_grassmannianHopfIdealLocusFamilyHom :
    AlgebraicGeometry.Flat (G.grassmannianHopfIdealLocusFamilyHom k) := by
  -- Instance search does not find the locality of flatness through `HasRingHomProperty`.
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @AlgebraicGeometry.Flat
  exact G.grassmannianHopfIdealLocusFamilyHom_of_forall k fun _ ↦ inferInstance

/-- The universal family over the Hopf-ideal locus is locally of finite presentation over the
Hopf-ideal locus. -/
instance locallyOfFinitePresentation_grassmannianHopfIdealLocusFamilyHom :
    LocallyOfFinitePresentation (G.grassmannianHopfIdealLocusFamilyHom k) := by
  -- Instance search does not find the locality of finite presentation through
  -- `HasRingHomProperty`.
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  exact G.grassmannianHopfIdealLocusFamilyHom_of_forall k fun _ ↦ inferInstance

/-- The universal family over the Hopf-ideal locus has constant rank `k` over the Hopf-ideal
locus. -/
@[simp]
theorem finrank_grassmannianHopfIdealLocusFamilyHom
    (y : (G.grassmannianHopfIdealLocus k).subscheme) :
    Scheme.Hom.finrank (G.grassmannianHopfIdealLocusFamilyHom k) y = k := by
  let U : X.affineOpens := (G.hopfIdealLocusOpenCover k).idx y
  obtain ⟨z, hz⟩ : y ∈ Set.range (pullback.fst (G.grassmannianHopfIdealLocus k).subschemeι
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)) :=
    (G.hopfIdealLocusOpenCover k).covers y
  obtain ⟨W, x, t, t', h, h'⟩ := G.exists_isPullback_grassmannianHopfIdealLocusFamilyHom k U
  rw [← hz]
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ h z).symm.trans
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ h' z).trans
      (finrank_schemeHopfIdealLocusFamilyHom _))

end CategoryTheory.Over
