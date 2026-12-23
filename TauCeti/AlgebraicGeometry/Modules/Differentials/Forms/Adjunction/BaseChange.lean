/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Base change of the adjunction line of a regular immersion

Let `i : X ⟶ P` be a regular immersion of codimension `c` into a scheme smooth over `Spec R`. Its
adjunction line `ω = i^*(det Ω_{P/R}) ⊗ (det (I/I²))^∨`
(`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundle`) is the relative dualizing
sheaf of `X` over `Spec R`, computed in the embedding `i`: the exterior powers there are those of
`Ω_{P/R}` and of the normal sheaf, the dual of `I/I²`. The definition does not require `X` to be
smooth over `R`, and applies in particular to a family of nodal curves embedded in a smooth family.

This file shows that the formation of `ω` commutes with base change `R → S`, with no flatness
assumption on `R → S`: if `X' ⟶ P'` is the base change of `X ⟶ P`, and is again a regular
immersion of codimension `c`, then the pullback of `ω_{X/R}` along `X' ⟶ X` is `ω_{X'/S}`.
Regularity of the base change is a hypothesis because it can fail: the equation `t = 0` in
`Spec k[t]`, regarded as a scheme over itself, pulls back to `0 = 0` along `k[t] → k`, `t ↦ 0`.

The determinant of the conormal sheaf is compared through
`Scheme.Hom.IsRegularImmersion.pullbackConormalIso`, and the determinant of the differentials
through `relativeDifferentialsBaseChangeIso`. The same argument applies to a morphism `f : P' ⟶ P`
over a fixed base `Spec R` with invertible cotangent map, for example an open immersion. So `ω` is
also local on `P`.

## Main declarations

* `TauCeti.AlgebraicGeometry.detRelativeDifferentialsBaseChangeIso`: the isomorphism
  `f^* det Ω_{P/R} ≅ det Ω_{P'/S}` for a base change `P' = P ×_R S`.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundleBaseChangeIso`: the
  isomorphism `g^* ω_{X/R} ≅ ω_{X'/S}` for a base change `R → S`.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.pullbackAdjunctionLineBundleIso`: the
  isomorphism `g^* ω_{X/R} ≅ ω_{X'/R}` along a morphism `P' ⟶ P` over `Spec R` with invertible
  cotangent map.

## References

* [The Stacks Project, Lemma 48.29.2](https://stacks.math.columbia.edu/tag/0E9Z).
* [The Stacks Project, Section 0E6N](https://stacks.math.columbia.edu/tag/0E6N).
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X X' : Scheme.{u}}
  [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))] [Smooth (X ↘ Spec (.of R))]
  [Smooth (X' ↘ Spec (.of S))] {g : X' ⟶ X}

/-- **The determinant of the relative differentials commutes with base change.** For a cartesian
square `X' = X ×_{Spec R} Spec S`, the isomorphism `g^* det Ω_{X/R} ≅ det Ω_{X'/S}` given by the
determinant of `relativeDifferentialsBaseChangeIso`. -/
def detRelativeDifferentialsBaseChangeIso
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (InvertibleSheaf.pullback g).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X).det ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials S X').det :=
  pullbackDetIsoOfIso g (ObjectProperty.isoMk _
    (eqToIso (by
        rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
          FiniteLocallyFreeSheaf.relativeDifferentials_obj]) ≪≫
      relativeDifferentialsBaseChangeIso H ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S X').symm))

/-- `detRelativeDifferentialsBaseChangeIso` is the determinant of
`relativeDifferentialsBaseChangeIso`, regarded as an isomorphism of finite locally free sheaves. -/
theorem detRelativeDifferentialsBaseChangeIso_def
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    detRelativeDifferentialsBaseChangeIso H =
      pullbackDetIsoOfIso g (ObjectProperty.isoMk _
        (eqToIso (by
            rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
              FiniteLocallyFreeSheaf.relativeDifferentials_obj]) ≪≫
          relativeDifferentialsBaseChangeIso H ≪≫
          eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S X').symm)) :=
  (rfl)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

section Conormal

variable {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsImmersion i] [IsImmersion i'] {c : ℕ}

/-- For a cartesian square whose two immersions are regular of codimension `c`, the isomorphism
`g^* det (I/I²) ≅ det (I'/I'²)` given by the determinant of `pullbackConormalIso`. -/
def pullbackDeterminantConormalIso (hi : i.IsRegularImmersion c) (hi' : i'.IsRegularImmersion c)
    (h : IsPullback i' g f i) :
    (InvertibleSheaf.pullback g).obj ((determinant X c).obj hi.conormal) ≅
      (determinant X' c).obj hi'.conormal :=
  (pullbackDeterminantIso g c).app hi.conormal ≪≫
    (determinant X' c).mapIso (hi.pullbackConormalIso hi' h)

/-- `pullbackDeterminantConormalIso` is the compatibility of the determinant with pullback,
followed by the determinant of `pullbackConormalIso`. -/
theorem pullbackDeterminantConormalIso_def (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i) :
    hi.pullbackDeterminantConormalIso hi' h =
      (pullbackDeterminantIso g c).app hi.conormal ≪≫
        (determinant X' c).mapIso (hi.pullbackConormalIso hi' h) :=
  (rfl)

end Conormal

variable {R S : Type u} [CommRing R] [CommRing S] {X P X' P' : Scheme.{u}}
  [P.Over (Spec (.of R))] [Smooth (P ↘ Spec (.of R))]
  [P'.Over (Spec (.of S))] [Smooth (P' ↘ Spec (.of S))]
  {i : X ⟶ P} {i' : X' ⟶ P'} {g : X' ⟶ X} {f : P' ⟶ P} [IsImmersion i] [IsImmersion i'] {c : ℕ}

/-- For a cartesian square of regular immersions of codimension `c` into smooth schemes, an
isomorphism `e : f^* det Ω_{P/R} ≅ det Ω_{P'/S}` of the ambient canonical lines gives an
isomorphism `g^* ω_{X/R} ≅ ω_{X'/S}` of the adjunction lines. -/
def adjunctionLineBundlePullbackIsoOfIso (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i)
    (e : (InvertibleSheaf.pullback f).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R P)) ≅
      det (FiniteLocallyFreeSheaf.relativeDifferentials S P')) :
    (InvertibleSheaf.pullback g).obj (hi.adjunctionLineBundle R) ≅ hi'.adjunctionLineBundle S :=
  eqToIso (congrArg (InvertibleSheaf.pullback g).obj (hi.adjunctionLineBundle_def R)) ≪≫
    InvertibleSheaf.pullbackTensorProductIso g _ _ ≪≫
    InvertibleSheaf.tensorProductCongrLeft
      ((InvertibleSheaf.pullbackCompIsoOfEq h.w.symm).app _ ≪≫
        ((InvertibleSheaf.pullbackComp i' f).app _).symm ≪≫
        (InvertibleSheaf.pullback i').mapIso e) ≪≫
    InvertibleSheaf.tensorProductCongrRight
      (InvertibleSheaf.pullbackDualIso g _ ≪≫
        InvertibleSheaf.dualCongr (hi.pullbackDeterminantConormalIso hi' h)) ≪≫
    eqToIso (hi'.adjunctionLineBundle_def S).symm

/-- `adjunctionLineBundlePullbackIsoOfIso` is the tensor product of the pullback of `e` to `X'`
with the dual of `pullbackDeterminantConormalIso`, after commuting pullback with the tensor
product. -/
theorem adjunctionLineBundlePullbackIsoOfIso_def (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i)
    (e : (InvertibleSheaf.pullback f).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R P)) ≅
      det (FiniteLocallyFreeSheaf.relativeDifferentials S P')) :
    hi.adjunctionLineBundlePullbackIsoOfIso hi' h e =
      eqToIso (congrArg (InvertibleSheaf.pullback g).obj (hi.adjunctionLineBundle_def R)) ≪≫
        InvertibleSheaf.pullbackTensorProductIso g _ _ ≪≫
        InvertibleSheaf.tensorProductCongrLeft
          ((InvertibleSheaf.pullbackCompIsoOfEq h.w.symm).app _ ≪≫
            ((InvertibleSheaf.pullbackComp i' f).app _).symm ≪≫
            (InvertibleSheaf.pullback i').mapIso e) ≪≫
        InvertibleSheaf.tensorProductCongrRight
          (InvertibleSheaf.pullbackDualIso g _ ≪≫
            InvertibleSheaf.dualCongr (hi.pullbackDeterminantConormalIso hi' h)) ≪≫
        eqToIso (hi'.adjunctionLineBundle_def S).symm :=
  (rfl)

/-- **The relative dualizing sheaf of an embedded family commutes with base change.** Let
`i : X ⟶ P` be a regular immersion of codimension `c` into a scheme smooth over `Spec R`, and let
`i' : X' ⟶ P'` be its base change along a ring homomorphism `R → S`. If `i'` is again regular of
codimension `c`, then the pullback of the adjunction line of `i` is the adjunction line of `i'`. No
flatness of `R → S` is assumed. -/
def adjunctionLineBundleBaseChangeIso [Algebra R S] (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i)
    (H : IsPullback f (P' ↘ Spec (.of S)) (P ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (InvertibleSheaf.pullback g).obj (hi.adjunctionLineBundle R) ≅ hi'.adjunctionLineBundle S :=
  hi.adjunctionLineBundlePullbackIsoOfIso hi' h (detRelativeDifferentialsBaseChangeIso H)

/-- `adjunctionLineBundleBaseChangeIso` is induced by the base change of the ambient canonical
line, `detRelativeDifferentialsBaseChangeIso`. -/
theorem adjunctionLineBundleBaseChangeIso_def [Algebra R S] (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i)
    (H : IsPullback f (P' ↘ Spec (.of S)) (P ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    hi.adjunctionLineBundleBaseChangeIso hi' h H =
      hi.adjunctionLineBundlePullbackIsoOfIso hi' h (detRelativeDifferentialsBaseChangeIso H) :=
  (rfl)

/-- The class of the relative dualizing sheaf of an embedded family commutes with base change. -/
theorem pullback_mk_adjunctionLineBundle_of_isPullback [Algebra R S] (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i)
    (H : IsPullback f (P' ↘ Spec (.of S)) (P ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    LineBundleClass.pullback g (LineBundleClass.mk (hi.adjunctionLineBundle R)) =
      LineBundleClass.mk (hi'.adjunctionLineBundle S) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (hi.adjunctionLineBundleBaseChangeIso hi' h H)⟩

section SameBase

variable [P'.Over (Spec (.of R))] [Smooth (P' ↘ Spec (.of R))] [f.IsOver (Spec (.of R))]
  [IsIso (cotangentMap R f)]

variable (R) in
/-- **The adjunction line is local on the ambient scheme.** For a cartesian square of regular
immersions of codimension `c` over a morphism `f : P' ⟶ P` of smooth `R`-schemes with invertible
cotangent map, such as an open immersion, the pullback of the adjunction line of `i` is the
adjunction line of `i'`. -/
def pullbackAdjunctionLineBundleIso (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i) :
    (InvertibleSheaf.pullback g).obj (hi.adjunctionLineBundle R) ≅ hi'.adjunctionLineBundle R :=
  hi.adjunctionLineBundlePullbackIsoOfIso hi' h (pullbackDetRelativeDifferentialsIso R f)

variable (R) in
/-- `pullbackAdjunctionLineBundleIso` is induced by the determinant of the cotangent map of the
ambient schemes, `pullbackDetRelativeDifferentialsIso`. -/
theorem pullbackAdjunctionLineBundleIso_def (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i) :
    hi.pullbackAdjunctionLineBundleIso R hi' h =
      hi.adjunctionLineBundlePullbackIsoOfIso hi' h (pullbackDetRelativeDifferentialsIso R f) :=
  (rfl)

end SameBase

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion
