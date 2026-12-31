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

/-!
# Base change of the adjunction line of a regular immersion

Let `i : X ⟶ P` be a regular immersion of codimension `c` into a scheme smooth over `Spec R`. Its
adjunction line `ω = i^*(det Ω_{P/R}) ⊗ (det (I/I²))^∨`
(`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundle`) is defined for
every such `i`; its second factor is the dual of the top exterior power of the conormal sheaf
`I/I²`. The definition does not require `X` to be smooth over `R`, and applies in particular to a
family of nodal curves embedded in a smooth family. For `X` flat over a Noetherian ring `R`, this
line is expected to be the relative dualizing sheaf of `X` over `Spec R`, computed in the embedding
`i` (see the Stacks Project references below). That identification is not proved here, and the
results below are statements about `ω` only.

This file shows that the formation of `ω` commutes with base change `R → S`, with no flatness
assumption on `R → S`: if `X' ⟶ P'` is the base change of `X ⟶ P`, and is again a regular
immersion of codimension `c`, then the pullback of `ω_{X/R}` along `X' ⟶ X` is `ω_{X'/S}`.
That the base change is regular of the same codimension `c` is a hypothesis because it can fail: the
closed subscheme `t = 0` of `Spec k[t]`, of codimension 1, regarded over `Spec k[t]`, pulls back
along `k[t] → k`, `t ↦ 0`, to an isomorphism, which is regular of codimension 0. If `X` is flat over
`R`, the hypothesis holds for every `R → S`, by
`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.of_isPullback`.

The determinant of the conormal sheaf is compared through
`Scheme.Hom.IsRegularImmersion.pullbackDeterminantConormalIso`, and the determinant of the
differentials through `detRelativeDifferentialsBaseChangeIso`. The same argument applies to a
morphism `f : P' ⟶ P` over a fixed base `Spec R` with invertible cotangent map, for example an open
immersion. So `ω` is also local on `P`.

## Main declarations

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

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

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

/-- **The adjunction line of a regular immersion commutes with base change.** Let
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

/-- The class of the adjunction line of a regular immersion commutes with base change. -/
theorem pullback_mk_adjunctionLineBundle_baseChange [Algebra R S] (hi : i.IsRegularImmersion c)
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

variable (R) in
/-- The class of the adjunction line is local on the ambient scheme: it is compatible with pullback
along a morphism `f : P' ⟶ P` of smooth `R`-schemes with invertible cotangent map. -/
theorem pullback_mk_adjunctionLineBundle (hi : i.IsRegularImmersion c)
    (hi' : i'.IsRegularImmersion c) (h : IsPullback i' g f i) :
    LineBundleClass.pullback g (LineBundleClass.mk (hi.adjunctionLineBundle R)) =
      LineBundleClass.mk (hi'.adjunctionLineBundle R) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (hi.pullbackAdjunctionLineBundleIso R hi' h)⟩

end SameBase

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion
