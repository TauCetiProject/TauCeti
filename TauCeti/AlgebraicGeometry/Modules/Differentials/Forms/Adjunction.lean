/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic

/-!
# Adjunction for a regular immersion into a smooth scheme

For a regular immersion `i : D ⟶ X` into a scheme smooth over an affine base, the adjunction
line bundle is the restriction of the determinant of the ambient differentials tensored with
the dual of the determinant of the conormal bundle. It comes with the evaluation
`ω ⊗ det (I/I²) ≅ i^* det Ω_{X/R}` (`adjunctionEvaluation`). For an effective Cartier divisor the
adjunction line bundle is the restriction of `det Ω_{X/R} ⊗ 𝒪_X(D)`. The formula also defines a
line bundle when the divisor is singular. When the closed subscheme is smooth, the determinant of
the conormal exact sequence identifies this line with its top relative differential forms.

## References

* [The Stacks Project, Lemma 48.29.2](https://stacks.math.columbia.edu/tag/0E9Z).
* R. Hartshorne, *Algebraic Geometry*, Proposition II.8.20.
* This construction follows the conormal and determinant approach in
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0), in
  `QPainleve/AlgebraicGeometry/Modules/Differentials/Conormal.lean` and
  `QPainleve/AlgebraicGeometry/VectorBundle/Determinant.lean`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

variable {X D : Scheme.{u}} {i : D ⟶ X} [IsImmersion i] {c : ℕ}
  (h : i.IsRegularImmersion c) (R : Type u) [CommRing R]
  [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]

/-- The adjunction line of a regular immersion into a smooth scheme is
`i^*(det Ω_{X/R}) ⊗ (det (I/I²))∨`. -/
def adjunctionLineBundle : InvertibleSheaf D :=
  InvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback i).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R X)))
    (InvertibleSheaf.dual ((determinant D c).obj h.conormal))

/-- The adjunction line is the restricted ambient canonical bundle tensored with the dual of the
conormal determinant. -/
theorem adjunctionLineBundle_def :
    h.adjunctionLineBundle R =
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback i).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R X)))
        (InvertibleSheaf.dual ((determinant D c).obj h.conormal)) :=
  (rfl)

/-- The class of the adjunction line in the Picard group is the restriction of the class of the
ambient canonical line, divided by the class of the conormal determinant. -/
theorem mk_adjunctionLineBundle :
    LineBundleClass.mk (h.adjunctionLineBundle R) =
      LineBundleClass.pullback i
          (LineBundleClass.mk (det (FiniteLocallyFreeSheaf.relativeDifferentials R X))) *
        (LineBundleClass.mk ((determinant D c).obj h.conormal))⁻¹ := by
  rw [adjunctionLineBundle_def, LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk,
    LineBundleClass.inv_mk]

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

namespace AlgebraicGeometry.Scheme.Hom

section AmbientDeterminant

variable {X P : Scheme.{u}} (i : X ⟶ P) (R : Type u) [CommRing R] [P.Over (Spec (.of R))]
  (n : ℕ) [Smooth (P ↘ Spec (.of R))] [SmoothOfRelativeDimension n (P ↘ Spec (.of R))]

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

/-- The restriction to `X` of the canonical bundle of the ambient scheme is the determinant of the
restriction of its differentials. -/
def pullbackAmbientDeterminantIso :
    ((InvertibleSheaf.pullback i).obj
        (det (FiniteLocallyFreeSheaf.relativeDifferentials R P))).obj ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)] :=
  (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback i).mapIso
      (eqToIso (congrArg det (FixedRank.relativeDifferentials_obj R P n).symm) ≪≫
        detIsoDeterminant (FixedRank.relativeDifferentials R P n)) ≪≫
    (pullbackDeterminantIso i n).app _) ≪≫
    eqToIso ((determinant_obj_obj ((FixedRank.pullback i).obj _)).trans (congrArg (D[n,·]) (by
      rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
        FixedRank.relativeDifferentials_obj_obj])))

/-- `pullbackAmbientDeterminantIso` is the comparison `det Ω_{P/R} ≅ ⋀ⁿ Ω_{P/R}`, pulled back to
`X`, followed by the compatibility of determinants with pullback. -/
theorem pullbackAmbientDeterminantIso_def :
    i.pullbackAmbientDeterminantIso R n =
      (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback i).mapIso
          (eqToIso (congrArg det (FixedRank.relativeDifferentials_obj R P n).symm) ≪≫
            detIsoDeterminant (FixedRank.relativeDifferentials R P n)) ≪≫
        (pullbackDeterminantIso i n).app _) ≪≫
        eqToIso ((determinant_obj_obj ((FixedRank.pullback i).obj _)).trans (congrArg (D[n,·]) (by
          rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
            FixedRank.relativeDifferentials_obj_obj]))) :=
  (rfl)

end AmbientDeterminant

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

section Evaluation

variable {X P : Scheme.{u}} {i : X ⟶ P} [IsImmersion i] {c : ℕ} (h : i.IsRegularImmersion c)
  (R : Type u) [CommRing R] [P.Over (Spec (.of R))]

variable (n : ℕ) [Smooth (P ↘ Spec (.of R))] [SmoothOfRelativeDimension n (P ↘ Spec (.of R))]

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

/-- The evaluation isomorphism `ω ⊗ det (I/I²) ≅ i^* det Ω_{P/R}` of the adjunction line bundle
`ω = i^* det Ω_{P/R} ⊗ det (I/I²)^∨` of a regular immersion `i : X ⟶ P`. -/
def adjunctionEvaluation :
    (h.adjunctionLineBundle R).obj ⊗ D[c,i.conormalModule] ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)] :=
  let A := (InvertibleSheaf.pullback i).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R P))
  let K := (determinant X c).obj h.conormal
  whiskerRightIso ((ObjectProperty.ι _).mapIso (eqToIso (h.adjunctionLineBundle_def R)) ≪≫
      InvertibleSheaf.tensorProductObjIso A K.dual) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso A.obj (whiskerLeftIso K.dual.obj
        (eqToIso (by rw [determinant_obj_obj, h.conormal_obj_obj])) ≪≫
      β_ _ _ ≪≫ InvertibleSheaf.evaluationDualIso K) ≪≫ ρ_ _ ≪≫
    i.pullbackAmbientDeterminantIso R n

/-- `adjunctionEvaluation` is the evaluation `det (I/I²)^∨ ⊗ det (I/I²) ≅ 𝒪_X`, tensored with
`i^* det Ω_{P/R}` and followed by `pullbackAmbientDeterminantIso`. -/
theorem adjunctionEvaluation_def :
    letI A := (InvertibleSheaf.pullback i).obj
      (det (FiniteLocallyFreeSheaf.relativeDifferentials R P))
    letI K := (determinant X c).obj h.conormal
    h.adjunctionEvaluation R n =
      whiskerRightIso ((ObjectProperty.ι _).mapIso (eqToIso (h.adjunctionLineBundle_def R)) ≪≫
          InvertibleSheaf.tensorProductObjIso A K.dual) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso A.obj (whiskerLeftIso K.dual.obj
            (eqToIso (by rw [determinant_obj_obj, h.conormal_obj_obj])) ≪≫
          β_ _ _ ≪≫ InvertibleSheaf.evaluationDualIso K) ≪≫ ρ_ _ ≪≫
        i.pullbackAmbientDeterminantIso R n :=
  (rfl)

end Evaluation

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

local notation "i" => I.subschemeι

/-- On an effective Cartier divisor, the determinant of the conormal bundle identifies with the
restriction of the ideal line bundle `𝒪_X(-D)`. -/
def IsEffectiveCartier.conormalDeterminantIso (hI : I.IsEffectiveCartier) :
    (determinant I.subscheme 1).obj hI.isRegularImmersion_subschemeι.conormal ≅
      (InvertibleSheaf.pullback i).obj hI.toInvertibleSheaf :=
  let E := hI.isRegularImmersion_subschemeι.conormal
  ObjectProperty.isoMk _ <|
    (Scheme.Modules.isFiniteLocallyFree I.subscheme).ι.mapIso
      ((determinantOneIso I.subscheme).app E) ≪≫
    eqToIso hI.isRegularImmersion_subschemeι.conormal_obj_obj ≪≫
    (i).conormalObjIsoPullbackKer ≪≫ eqToIso (by
      rw [ker_subschemeι, InvertibleSheaf.pullback_obj_obj, hI.toInvertibleSheaf_obj])

section Cartier

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  [Smooth (X ↘ Spec (.of R))]

/-- The adjunction line on an effective Cartier divisor is the restriction of the ambient
canonical line twisted by the divisor. -/
def IsEffectiveCartier.adjunctionLineBundleIso (hI : I.IsEffectiveCartier) :
    hI.isRegularImmersion_subschemeι.adjunctionLineBundle R ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback i).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R X)))
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback i).obj hI.toInvertibleSheaf)) :=
  InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.dualCongr hI.conormalDeterminantIso)

/-- The class of the adjunction line of an effective Cartier divisor `D` is the restriction to `D`
of the class of `det Ω_{X/R} ⊗ 𝒪_X(D)`. -/
theorem IsEffectiveCartier.mk_adjunctionLineBundle (hI : I.IsEffectiveCartier) :
    LineBundleClass.mk (hI.isRegularImmersion_subschemeι.adjunctionLineBundle R) =
      LineBundleClass.pullback i
        (LineBundleClass.mk (det (FiniteLocallyFreeSheaf.relativeDifferentials R X)) *
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) := by
  rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, LineBundleClass.pullback_mk,
    LineBundleClass.pullback_mk, LineBundleClass.inv_mk, ← LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (hI.adjunctionLineBundleIso R)⟩

end Cartier

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

open Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

local notation "i" => I.subschemeι

variable {c n : ℕ} (hI : I.subschemeι.IsRegularImmersion c)
  (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  [SmoothOfRelativeDimension (c + n) (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension n (I.subscheme ↘ Spec (.of R))]

/-- The determinant of the conormal sequence for a smooth regular closed subscheme identifies
the tensor product of its conormal determinant and its canonical bundle with the restriction
of the ambient canonical bundle. -/
def determinantConormalSequenceIso :
    InvertibleSheaf.tensorProduct
      ((determinant I.subscheme c).obj hI.conormal)
      ((determinant I.subscheme n).obj (FixedRank.relativeDifferentials R I.subscheme n)) ≅
    (InvertibleSheaf.pullback i).obj ((determinant X (c + n)).obj
      (FixedRank.relativeDifferentials R X (c + n))) := by
  let E := hI.conormal
  let A := FixedRank.relativeDifferentials R X (c + n)
  let F := (FixedRank.pullback i).obj A
  let G := FixedRank.relativeDifferentials R I.subscheme n
  -- Transport the conormal sequence to the three fixed-rank bundles for the determinant.
  let e₁ : E.obj.obj ≅ (I.conormalSequence R).X₁ :=
    eqToIso hI.conormal_obj_obj ≪≫
      (i).conormalObjIsoPullbackKer ≪≫ eqToIso (by rw [ker_subschemeι])
  let e₂ : F.obj.obj ≅ (I.conormalSequence R).X₂ :=
    eqToIso (by
      dsimp only [F, A]
      rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
        FixedRank.relativeDifferentials_obj_obj])
  let e₃ : G.obj.obj ≅ (I.conormalSequence R).X₃ :=
    eqToIso (FixedRank.relativeDifferentials_obj_obj R I.subscheme n)
  let f := e₁.hom ≫ (I.conormalSequence R).f ≫ e₂.inv
  let g := e₂.hom ≫ (I.conormalSequence R).g ≫ e₃.inv
  have hfg : f ≫ g = 0 := by
    simp [f, g, Category.assoc, (I.conormalSequence R).zero_assoc]
  let e : ShortComplex.mk f g hfg ≅ I.conormalSequence R :=
    ShortComplex.isoMk e₁ e₂ e₃ (by simp [f, Category.assoc]) (by simp [g, Category.assoc])
  haveI := SmoothOfRelativeDimension.smooth n (I.subscheme ↘ Spec (.of R))
  exact determinantShortExactIso (E := E) (F := F) (G := G)
    (ShortComplex.shortExact_of_iso e.symm (I.shortExact_conormalSequence R)) ≪≫
      ((pullbackDeterminantIso i (c + n)).app A).symm

/-- On a smooth regular closed subscheme the adjunction line is canonically isomorphic to
the sheaf of top relative differential forms. -/
def adjunctionLineBundleIsoDifferentialForms :
    haveI := SmoothOfRelativeDimension.smooth (c + n) (X ↘ Spec (.of R))
    (hI.adjunctionLineBundle R).obj ≅
      differentialForms R (I.subscheme ↘ Spec (.of R)) n := by
  haveI := SmoothOfRelativeDimension.smooth (c + n) (X ↘ Spec (.of R))
  haveI := SmoothOfRelativeDimension.smooth n (I.subscheme ↘ Spec (.of R))
  let C := (determinant I.subscheme c).obj hI.conormal
  let K := (determinant I.subscheme n).obj (FixedRank.relativeDifferentials R I.subscheme n)
  let L := (InvertibleSheaf.pullback i).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R X))
  let eX := eqToIso (congrArg det (FixedRank.relativeDifferentials_obj R X (c + n)).symm) ≪≫
    detIsoDeterminant (FixedRank.relativeDifferentials R X (c + n))
  let e := (InvertibleSheaf.pullback i).mapIso eX ≪≫
    (hI.determinantConormalSequenceIso R).symm
  let Cdual := InvertibleSheaf.dual C
  exact InvertibleSheaf.tensorProductObjIso L Cdual ≪≫
    whiskerRightIso ((ObjectProperty.ι _).mapIso e ≪≫
      InvertibleSheaf.tensorProductObjIso C K ≪≫ β_ C.obj K.obj) Cdual.obj ≪≫
    α_ K.obj C.obj Cdual.obj ≪≫
    whiskerLeftIso K.obj (InvertibleSheaf.evaluationDualIso C) ≪≫
    ρ_ K.obj ≪≫
    (ObjectProperty.ι _).mapIso
      ((detIsoDeterminant (FixedRank.relativeDifferentials R I.subscheme n)).symm ≪≫
        eqToIso (congrArg det (FixedRank.relativeDifferentials_obj R I.subscheme n))) ≪≫
    (differentialFormsIsoDet R I.subscheme n).symm

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion
