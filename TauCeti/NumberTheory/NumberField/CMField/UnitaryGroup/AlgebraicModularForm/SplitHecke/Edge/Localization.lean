/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Coordinates
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Localization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup

/-!
# Localized edge coordinates for split Hecke operators

Let `E` be a CM field and `v` a split finite place of `E`
(`IsDedekindDomain.HeightOneSpectrum (𝓞 E)`).
The edge-Hecke machinery in `TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke` operates over
the localization `Localization.AtPrime v.asIdeal` rather than the completion
`v.adicCompletionIntegers E`, because the embeddings into integral scalars `𝒪 ⊆ ℂ` are defined on
the localization.

This file lifts the completion-based edge coordinates of `T_{v,j}` on the standard definite space
in `SplitHecke.Edge.Coordinates` to `Localization.AtPrime v.asIdeal`:
* `Subgroup.locEdgeCosetSystem`: the coset system at `v` attached to localized parahoric
  representatives and a uniformizer in `Eˣ`.
* `Subgroup.splitEdgeCoordinatesLoc`: the `EdgeCoordinates` of `T_{v,j}` on the standard definite
  space over `Localization.AtPrime v.asIdeal`, together with computation lemmas for its origin,
  target change, extra factor, and origin change over both `E` and `v.adicCompletionIntegers E`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum HeckeRing.GLn IsLocalRing Matrix
  NumberField TauCeti TauCeti.FrobeniusCycle TauCeti.GeneralLinear
  TauCeti.finiteAdelicUnitaryGroup

namespace Subgroup

section EdgeCoordinatesLoc

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q,
    DoubleCoset.mk (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints J (c q) = q)
  {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
  (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v}) (hJv : J ≤ integralOn E (Fin n) {v})
  (hJ : sphericalSubgroup E (Fin n) v hv ≤ J)
  (hfree : ∀ q,
    mackeySubgroup (c q) J (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints = ⊥)
  {ϖ : Localization.AtPrime v.asIdeal} (πE : Eˣ) (hϖ : Irreducible ϖ)
  (hπE : algebraMap (Localization.AtPrime v.asIdeal) E ϖ = πE) (j : ℕ)
  (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n j →
    GL (Fin n) (Localization.AtPrime v.asIdeal))
  (hg : ∀ b, QuotientGroup.mk (g b) = b)
  {R H : Type*} [CommRing R] [Fintype H] [DecidableEq H]
  (μ : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
      ParahoricCosets (Localization.AtPrime v.asIdeal) n j → GL H R)

/-- The coset system at `v` attached to localized parahoric representatives `g` and uniformizer
`πE`, for a class `x`. -/
def locEdgeCosetSystem
    (x : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) : GL (Fin n) (v.adicCompletion E) :=
  (proj E (Fin n) v (c x))⁻¹ *
    (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
        (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g b)) *
      minusculeDiag (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE) n j)

@[simp]
theorem locEdgeCosetSystem_def
    (x : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    J.locEdgeCosetSystem c πE j g x b =
      (proj E (Fin n) v (c x))⁻¹ *
        (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
            (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g b)) *
          minusculeDiag (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE) n j) :=
  (rfl)

/-- The change of basis at the origin of an edge `(x, b)` lifted to
`GL (Fin n) (Localization.AtPrime v.asIdeal)`. -/
private lemma exists_splitEdgeOriginChangeLoc
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    ∃ h : GL (Fin n) (Localization.AtPrime v.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
        (((FramedHermitianSpace.standard E (Fin n)).splitEdgeRationalPart J c hc hv e.1
            (J.locEdgeCosetSystem c πE j g e.1) e.2 :
              unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram).val)⁻¹ *
          GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g e.2) *
          minusculeDiag πE n j ∧
      GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) h =
        (FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv e.1
          (J.locEdgeCosetSystem c πE j g e.1) e.2 (hcv _) hJv := by
  refine v.exists_gl_localization_of_map_eq _ _ ?_
  rw [FramedHermitianSpace.map_splitEdgeOriginChange, locEdgeCosetSystem, mul_inv_cancel_left]
  simp only [map_mul, map_inv, FramedHermitianSpace.proj_finiteRationalEmbedding_standard,
    map_minusculeDiag, mul_assoc]
  have hcomp : GeneralLinearGroup.map (algebraMap E (v.adicCompletion E))
      (GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g e.2)) =
      GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
        (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g e.2)) := by
    refine Units.ext (Matrix.ext fun a b ↦ ?_)
    have h := RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := E))
      ((g e.2).val a b)
    simpa [GeneralLinearGroup.val_map_apply] using h.symm
  rw [hcomp]
  rfl

include hcv hJv hJ hfree hϖ hπE hg in
/-- **Edge coordinates of `T_{v,j}` on the standard definite space over
`Localization.AtPrime v.asIdeal`.** The origin, change of basis at the origin, and target change of
basis live over `𝒪_{E,v}`, so this pairs directly with a
`FrobeniusCycle (Localization.AtPrime v.asIdeal) R N`. -/
def splitEdgeCoordinatesLoc :
    EdgeCoordinates (Localization.AtPrime v.asIdeal) R
      (DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E (Fin n)))
        (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) H n j where
  origin e := (FramedHermitianSpace.standard E (Fin n)).splitEdgeOrigin J c hv e.1
    (J.locEdgeCosetSystem c πE j g e.1) e.2
  originChange e := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g e).choose
  targetChange b := (g b)⁻¹
  mk_targetChange_inv b := by rw [inv_inv, hg]
  extra := μ
  origin_prodMk_inverseTranspose_injective := by
    let ϖc := v.localizationToCompletionIntegers (K := E) ϖ
    let πc := Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE
    have hϖc : Irreducible ϖc := v.irreducible_localizationToCompletionIntegers_iff.mpr hϖ
    have hπc : algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E) ϖc = πc := by
      have h := RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := E)) ϖ
      simp only [RingHom.comp_apply] at h
      exact h.trans (by rw [hπE]; rfl)
    rintro ⟨x, b⟩ ⟨x', b'⟩ heq
    obtain ⟨horigin, hchange⟩ := Prod.mk.inj heq
    have hch1 := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g (x, b)).choose_spec.2
    have hch2 := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g (x', b')).choose_spec.2
    have hchange' : (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
        ((FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv x
          (J.locEdgeCosetSystem c πE j g x) b (hcv _) hJv)) :
          ParahoricCosets (v.adicCompletionIntegers E) n j) =
        QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
          ((FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv x'
            (J.locEdgeCosetSystem c πE j g x') b' (horigin ▸ hcv _) hJv)) := by
      have hmap := congrArg (v.parahoricCosetsEquiv (K := E) n j) hchange
      simp only [parahoricCosetsEquiv_mk, GeneralLinearGroup.map_inverseTranspose, hch1,
        hch2] at hmap
      exact hmap
    obtain ⟨rfl, hb⟩ :=
      (FramedHermitianSpace.standard E (Fin n)).eq_and_mk_eq_mk_of_splitEdgeOrigin_eq J c hc hv hJv
        hJ hϖc hπc (hcv x) (hcv x') (hcv _) (hfree x)
        (by rw [locEdgeCosetSystem, mul_inv_cancel_left])
        (by rw [locEdgeCosetSystem, mul_inv_cancel_left]) horigin hchange'
    have hb' : v.parahoricCosetsEquiv (K := E) n j b = v.parahoricCosetsEquiv (K := E) n j b' := by
      rw [← hg b, ← hg b', parahoricCosetsEquiv_mk, parahoricCosetsEquiv_mk]
      exact hb
    exact Prod.ext rfl ((v.parahoricCosetsEquiv (K := E) n j).injective hb')

@[simp]
theorem splitEdgeCoordinatesLoc_origin
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    (J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).origin e =
      (FramedHermitianSpace.standard E (Fin n)).splitEdgeOrigin J c hv e.1
        (J.locEdgeCosetSystem c πE j g e.1) e.2 :=
  (rfl)

@[simp]
theorem splitEdgeCoordinatesLoc_targetChange
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    (J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).targetChange b =
      (g b)⁻¹ :=
  (rfl)

@[simp]
theorem splitEdgeCoordinatesLoc_extra :
    (J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).extra = μ :=
  (rfl)

include hcv hJv hJ hfree hϖ hπE hg in
/-- Over `E`, the localized origin change of `(x, b)` equals `γ_{x,b}⁻¹ · g b · diag(π 1_j, 1)`. -/
theorem map_splitEdgeCoordinatesLoc_originChange
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E)
        ((J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).originChange e) =
      (((FramedHermitianSpace.standard E (Fin n)).splitEdgeRationalPart J c hc hv e.1
          (J.locEdgeCosetSystem c πE j g e.1) e.2 :
            unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram).val)⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g e.2) *
        minusculeDiag πE n j :=
  (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g e).choose_spec.1

include hcv hJv hJ hfree hϖ hπE hg in
/-- Under `localizationToCompletionIntegers`, the localized origin change maps to the
completion-based `splitEdgeOriginChange`. -/
@[simp]
theorem map_localizationToCompletionIntegers_splitEdgeCoordinatesLoc_originChange
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E))
        ((J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).originChange e) =
      (FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv e.1
        (J.locEdgeCosetSystem c πE j g e.1) e.2 (hcv _) hJv :=
  (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g e).choose_spec.2

end EdgeCoordinatesLoc

end Subgroup
