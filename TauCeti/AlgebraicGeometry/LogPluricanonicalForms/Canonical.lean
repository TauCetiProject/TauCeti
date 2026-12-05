/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Determinant
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.CategoryTheory.Monoidal.Closed.Unit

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

/-- The canonical-line tensor comparison uses the defining pole twist followed by the
tensor-product comparison of invertible sheaves. -/
lemma logCanonicalObjIso_def {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    logCanonicalObjIso R X hE =
      eqToIso (congrArg (·.obj) (logCanonical_def R X hE)) ≪≫
        InvertibleSheaf.tensorProductObjIso _ _ :=
  (rfl)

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
  eqToHom hE.toInvertibleSheaf_obj.symm ▷ _ ≫
    hE.toInvertibleSheaf.obj ◁ (logCanonicalObjIso R X hE).hom ≫
    hE.toInvertibleSheaf.tensorDualEvaluation _

/-- The pole-clearing pairing uses evaluation of the dual of the boundary line bundle. -/
lemma logCanonicalEvaluation_def {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    logCanonicalEvaluation R X hE =
      eqToHom hE.toInvertibleSheaf_obj.symm ▷ _ ≫
        hE.toInvertibleSheaf.obj ◁ (logCanonicalObjIso R X hE).hom ≫
        hE.toInvertibleSheaf.tensorDualEvaluation _ :=
  (rfl)

/-- The pole-clearing pairing is evaluation through the internal-Hom comparison. -/
lemma logCanonicalEvaluation_eq_ihom {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    logCanonicalEvaluation R X hE =
      E.sheaf ◁ (logCanonicalIhomIso R X hE).hom ≫ (ihom.ev E.sheaf).app _ := by
  simp only [logCanonicalEvaluation_def, logCanonicalIhomIso,
    InvertibleSheaf.tensorDualEvaluation_def, Iso.trans_hom, eqToIso.hom,
    whiskerLeft_comp, Category.assoc]
  rw [← pre_eqToHom_app hE.toInvertibleSheaf_obj.symm, id_tensor_pre_app_comp_ev]
  simp only [← whisker_exchange_assoc]

/-- The unit-ideal inclusion, viewed in the category used for the empty-boundary
canonical-line comparison. -/
private def logCanonicalTopBoundaryIso (X : Scheme.{u}) :
    (⊤ : X.IdealSheafData).sheaf ≅ 𝟙_ X.Modules :=
  asIso (⊤ : X.IdealSheafData).sheafι

/-- For the empty boundary, the twisted canonical line is the determinant of smooth
relative differentials. -/
def logCanonicalTopIso :
    logCanonical R X (Scheme.IdealSheafData.isEffectiveCartier_top X) ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).det := by
  let e := logCanonicalTopBoundaryIso X
  exact ObjectProperty.isoMk _ <|
    logCanonicalIhomIso R X _ ≪≫
      asIso ((pre (C := X.Modules) e.inv).app _) ≪≫ unitIsoSelf (C := X.Modules) _

/-- On underlying sheaves, the empty-boundary comparison is induced by the internal-Hom
comparison and the unit-ideal identification. -/
lemma logCanonicalTopIso_hom_hom :
    (logCanonicalTopIso R X).hom.hom =
      (logCanonicalIhomIso R X _).hom ≫
        (pre (C := X.Modules) (asIso (⊤ : X.IdealSheafData).sheafι :
          (⊤ : X.IdealSheafData).sheaf ≅ 𝟙_ X.Modules).inv).app _ ≫
        (unitIsoSelf (C := X.Modules) _).hom :=
  (rfl)

/-- With empty boundary, pole-clearing evaluation is the boundary inclusion followed by the
left unitor and the ordinary top-form identification. -/
@[simp]
lemma logCanonicalEvaluation_top :
    logCanonicalEvaluation R X (Scheme.IdealSheafData.isEffectiveCartier_top X) =
      (⊤ : X.IdealSheafData).sheafι ▷ _ ≫ (λ_ _).hom ≫
        (logCanonicalTopIso R X).hom.hom := by
  let D := (FiniteLocallyFreeSheaf.relativeDifferentials R X).det.obj
  let e := logCanonicalTopBoundaryIso X
  let i := logCanonicalIhomIso R X (Scheme.IdealSheafData.isEffectiveCartier_top X)
  rw [logCanonicalEvaluation_eq_ihom, logCanonicalTopIso_hom_hom]
  -- The inclusion is defined in `SheafOfModules`; fix its category to `X.Modules` before
  -- whiskering.
  change (⊤ : X.IdealSheafData).sheaf ◁ i.hom ≫ (ihom.ev _).app D =
    e.hom ▷ _ ≫ (λ_ _).hom ≫ i.hom ≫
      (pre (C := X.Modules) e.inv).app D ≫ (unitIsoSelf (C := X.Modules) D).hom
  rw [unitIsoSelf_hom, leftUnitor_inv_naturality_assoc,
    leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc, id_tensor_pre_app_comp_ev]
  simp only [← whisker_exchange_assoc]
  dsimp only [D]
  rw [hom_inv_whiskerRight_assoc]

variable {X} {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
  [Smooth (Y ↘ Spec (.of R))]

/-- Open restriction of the twisted canonical line. Both the differential determinant and
the effective Cartier ideal are compared through their canonical pullback maps. -/
def logCanonicalPullbackIso (f : X ⟶ Y) [IsOpenImmersion f]
    [f.IsOver (Spec (.of R))] {E : Y.IdealSheafData} (hE : E.IsEffectiveCartier) :
    (InvertibleSheaf.pullback f).obj (logCanonical R Y hE) ≅
      logCanonical R X (hE.comap f) := by
  let eω := FiniteLocallyFreeSheaf.relativeDifferentialsDetPullbackIso R f
  have hE' := hE.comap f
  have := E.isIso_pullbackSheafHom f hE hE'
  have := hE.isInvertible_sheaf
  let eI := asIso (E.pullbackSheafHom f)
  let I : FiniteLocallyFreeSheaf Y := ⟨E.sheaf, ⟨inferInstance, inferInstance⟩⟩
  exact ObjectProperty.isoMk _ <|
    eqToIso (InvertibleSheaf.pullback_obj_obj f _) ≪≫
      (Scheme.Modules.pullback f).mapIso (logCanonicalIhomIso R Y hE) ≪≫
      (FiniteLocallyFreeSheaf.pullbackIhomIso I f).app _ ≪≫
      asIso ((pre eI.inv).app _) ≪≫
      (ihom (E.comap f).sheaf).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj f _).symm ≪≫
          (SheafOfModules.isInvertible X).ι.mapIso eω) ≪≫
      (logCanonicalIhomIso R X hE').symm

/-- Open pullback preserves pole-clearing evaluation through the canonical boundary-ideal
and differential-determinant comparisons. -/
@[reassoc (attr := simp)]
lemma logCanonicalPullbackIso_hom_evaluation (f : X ⟶ Y) [IsOpenImmersion f]
    [f.IsOver (Spec (.of R))] {E : Y.IdealSheafData} (hE : E.IsEffectiveCartier) :
    E.pullbackSheafHom f ▷ _ ≫
        (E.comap f).sheaf ◁ (logCanonicalPullbackIso R f hE).hom.hom ≫
        logCanonicalEvaluation R X (hE.comap f) =
      eqToHom (congrArg ((Scheme.Modules.pullback f).obj E.sheaf ⊗ ·)
        (InvertibleSheaf.pullback_obj_obj f (logCanonical R Y hE))) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) E.sheaf (logCanonical R Y hE).obj ≫
        (Scheme.Modules.pullback f).map (logCanonicalEvaluation R Y hE) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f _).symm ≫
        (FiniteLocallyFreeSheaf.relativeDifferentialsDetPullbackIso R f).hom.hom := by
  have := E.isIso_pullbackSheafHom f hE (hE.comap f)
  simp only [logCanonicalEvaluation_eq_ihom, logCanonicalPullbackIso,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, ObjectProperty.ι_map,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_hom, eqToIso.hom, whiskerLeft_comp, Category.assoc]
  simp only [whiskerLeft_inv_hom_assoc]
  rw [ihom.ev_naturality (E.comap f).sheaf
    (eqToHom (InvertibleSheaf.pullback_obj_obj f _).symm ≫
      (FiniteLocallyFreeSheaf.relativeDifferentialsDetPullbackIso R f).hom.hom),
    id_tensor_pre_app_comp_ev_assoc]
  simp only [← whisker_exchange_assoc, asIso_inv, Functor.comp_obj]
  rw [hom_inv_whiskerRight'_assoc]
  simp only [Iso.app_hom, FiniteLocallyFreeSheaf.pullbackIhomIso_hom,
    Functor.ihomComparison_ev_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.map_comp, Category.assoc, whiskerLeft_eqToHom]

end

end TauCeti.AlgebraicGeometry
