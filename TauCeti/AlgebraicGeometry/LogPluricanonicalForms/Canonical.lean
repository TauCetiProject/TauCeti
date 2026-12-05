/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# The canonical line with an effective Cartier pole twist

For a scheme smooth over an affine base, `logCanonical R X hE` is
`det Ω¹_{X/R} ⊗ 𝒪_X(E)`. Here `𝒪_X(E)` is the dual of the invertible ideal of the
effective Cartier divisor `E`. The rank of the differential sheaf may vary between connected
components; the determinant uses its locally constant rank.

The internal-Hom comparison identifies this line with `𝓗om(𝒪_X(-E), det Ω¹_{X/R})`.
Thus a twisted top form evaluates on a local boundary equation to give a regular top form.
The empty boundary recovers the ordinary determinant line. Restriction along an open immersion
commutes with the construction, with the boundary pulled back as an ideal sheaf.

No reducedness or normal-crossing condition is needed to construct this line. Its identification
with top logarithmic differential forms for a reduced strict normal-crossing boundary is a
further comparison.

## References

* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, Section 2,
  Definition 2.1 and Properties 2.2(b,c).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [Smooth (X ↘ Spec (.of R))]

/-- The determinant of smooth relative differentials twisted by the dual of the boundary ideal.
The dual allows poles along the effective Cartier divisor. -/
def logCanonical {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) : InvertibleSheaf X :=
  (FiniteLocallyFreeSheaf.relativeDifferentials R X).det.tensorProduct
    hE.toInvertibleSheaf.dual

/-- The defining pole twist of the canonical line. -/
lemma logCanonical_def {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    logCanonical R X hE =
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).det.tensorProduct
        hE.toInvertibleSheaf.dual :=
  (rfl)

/-- The underlying twisted canonical sheaf is the tensor product of the determinant line
with the dual of the boundary ideal. -/
def logCanonicalObjIso {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    (logCanonical R X hE).obj ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).det.obj ⊗
        hE.toInvertibleSheaf.dual.obj :=
  eqToIso (congrArg (·.obj) (logCanonical_def R X hE)) ≪≫
    InvertibleSheaf.tensorProductObjIso _ _

/-- A twisted canonical form is equivalently a homomorphism from the boundary ideal to the
ordinary determinant line. Evaluation on a boundary equation clears its allowed pole. -/
def logCanonicalIhomIso {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    (logCanonical R X hE).obj ≅
      (ihom E.sheaf).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X).det.obj :=
  logCanonicalObjIso R X hE ≪≫
    hE.toInvertibleSheaf.tensorDualIhomIso _ ≪≫
    eqToIso (congrArg (fun M : X.Modules ↦
      (ihom M).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X).det.obj)
      hE.toInvertibleSheaf_obj)

/-- Evaluation of a twisted canonical form against the boundary ideal gives a regular top
form. In local coordinates this multiplies the meromorphic form by the boundary equation. -/
def logCanonicalEvaluation {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    E.sheaf ⊗ (logCanonical R X hE).obj ⟶
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).det.obj :=
  E.sheaf ◁ (logCanonicalIhomIso R X hE).hom ≫
    (ihom.ev E.sheaf).app _

/-- The pole-clearing pairing is evaluation through the internal-Hom comparison. -/
lemma logCanonicalEvaluation_def {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    logCanonicalEvaluation R X hE =
      E.sheaf ◁ (logCanonicalIhomIso R X hE).hom ≫ (ihom.ev E.sheaf).app _ :=
  (rfl)

/-- For the empty boundary, the twisted canonical line is the determinant of smooth
relative differentials. -/
def logCanonicalTopIso :
    logCanonical R X (Scheme.IdealSheafData.isEffectiveCartier_top X) ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).det := by
  let e : (⊤ : X.IdealSheafData).sheaf ≅ 𝟙_ X.Modules :=
    asIso (⊤ : X.IdealSheafData).sheafι
  exact ObjectProperty.isoMk _ <|
    logCanonicalIhomIso R X _ ≪≫
      asIso ((pre e.inv).app _) ≪≫ unitIsoSelf _

variable {X} {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
  [Smooth (Y ↘ Spec (.of R))]

/-- Open restriction of the twisted canonical line. Both the differential determinant and
the effective Cartier ideal are compared through their canonical pullback maps. -/
def logCanonicalPullbackIso (f : X ⟶ Y) [IsOpenImmersion f]
    [f.IsOver (Spec (.of R))] {E : Y.IdealSheafData} (hE : E.IsEffectiveCartier) :
    (InvertibleSheaf.pullback f).obj (logCanonical R Y hE) ≅
      logCanonical R X (hE.comap f) := by
  let ΩY := FiniteLocallyFreeSheaf.relativeDifferentials R Y
  let ΩX := FiniteLocallyFreeSheaf.relativeDifferentials R X
  let eΩ : (FiniteLocallyFreeSheaf.pullback f).obj ΩY ≅ ΩX :=
    ObjectProperty.isoMk _ <|
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f ΩY) ≪≫
      (Scheme.Modules.pullback f).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R Y)) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app (Y.relativeDifferentials R)).symm ≪≫
      relativeDifferentialsRestrictIso R f ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X).symm
  let eω := FiniteLocallyFreeSheaf.pullbackDetIso f ΩY ≪≫
    (eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj
      ⟨(FiniteLocallyFreeSheaf.pullback f).obj ΩY⟩)).symm ≪≫
    (FiniteLocallyFreeSheaf.determinantCore X).mapIso (Core.isoMk eΩ) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj ⟨ΩX⟩)
  have hE' := hE.comap f
  have := E.isIso_pullbackSheafHom f hE hE'
  let eI := asIso (E.pullbackSheafHom f)
  let I := (InvertibleSheaf.toFiniteLocallyFree Y).obj hE.toInvertibleSheaf
  refine ObjectProperty.isoMk _ <|
    eqToIso (InvertibleSheaf.pullback_obj_obj f _) ≪≫
      (Scheme.Modules.pullback f).mapIso (logCanonicalIhomIso R Y hE) ≪≫
      ?_ ≪≫
      asIso ((pre eI.inv).app _) ≪≫
      (ihom (E.comap f).sheaf).mapIso
        ((SheafOfModules.isInvertible X).ι.mapIso eω) ≪≫
      (logCanonicalIhomIso R X hE').symm
  have hI : I.obj = E.sheaf := hE.toInvertibleSheaf_obj
  have eHom := (FiniteLocallyFreeSheaf.pullbackIhomIso I f).app ΩY.det.obj
  dsimp only [Functor.comp_obj] at eHom
  rw [hI] at eHom
  simpa only [ObjectProperty.ι_obj, InvertibleSheaf.pullback_obj_obj] using eHom

end

end TauCeti.AlgebraicGeometry
