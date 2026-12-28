/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Coordinates
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Parahoric
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Parahoric

/-!
# Localized edge coordinates for split Hecke operators

Let `E` be a CM field and `v` a split finite place of `E`
(`IsDedekindDomain.HeightOneSpectrum (𝓞 E)`).
The general edge-Hecke API in `TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke` works over
an arbitrary local ring `W`. In this application we specialize it to the localization
`W = Localization.AtPrime v.asIdeal` rather than the completion `v.adicCompletionIntegers E`,
because the letter embeddings into integral scalars `𝒪 ⊆ ℂ` are defined on the localization.

This file lifts the completion-based edge coordinates of `T_{v,j}` in
`SplitHecke.Edge.Coordinates` to `Localization.AtPrime v.asIdeal`:
* `TauCeti.FramedHermitianSpace.locEdgeCosetSystem`: for any framed hermitian space `V`, the coset
  system at `v` attached to localized parahoric representatives and a uniformizer in `Eˣ`, together
  with `isCosetSystem_locEdgeCosetSystem` and the localized Hecke sum formula
  `splitHeckeOperator_apply_rep_eq_sum_locEdge`.
* `Subgroup.splitEdgeCoordinatesLoc`: the `EdgeCoordinates` of `T_{v,j}` on the standard definite
  space over `Localization.AtPrime v.asIdeal`, together with computation lemmas for its origin,
  target change, extra factor, and origin change over both `E` and `v.adicCompletionIntegers E`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum HeckeRing.GLn IsLocalRing Matrix
  NumberField Representation TauCeti TauCeti.FrobeniusCycle TauCeti.GeneralLinear
  TauCeti.finiteAdelicUnitaryGroup

private lemma irreducible_and_map_localizationToCompletionIntegers
    {E : Type*} [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)}
    {ϖ : Localization.AtPrime v.asIdeal} {πE : Eˣ} (hϖ : Irreducible ϖ)
    (hπE : algebraMap (Localization.AtPrime v.asIdeal) E ϖ = πE) :
    Irreducible (v.localizationToCompletionIntegers (K := E) ϖ) ∧
      algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E)
          (v.localizationToCompletionIntegers (K := E) ϖ) =
        Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE := by
  refine ⟨v.irreducible_localizationToCompletionIntegers_iff.mpr hϖ, ?_⟩
  have h := RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := E)) ϖ
  simp only [RingHom.comp_apply] at h
  exact h.trans (by rw [hπE]; rfl)

namespace TauCeti.FramedHermitianSpace

section LocEdgeCosetSystem

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {s : Fin n → ℤˣ}
  (V : FramedHermitianSpace E s) (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
  (hJ : sphericalSubgroup E (Fin n) v hv ≤ J)
  {ϖ : Localization.AtPrime v.asIdeal} (πE : Eˣ) (hϖ : Irreducible ϖ)
  (hπE : algebraMap (Localization.AtPrime v.asIdeal) E ϖ = πE) (j : ℕ)
  (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n j →
    GL (Fin n) (Localization.AtPrime v.asIdeal))
  (hg : ∀ b, QuotientGroup.mk (g b) = b)

/-- The coset system at `v` attached to localized parahoric representatives `g` and uniformizer
`πE`, for a class `x`. -/
def locEdgeCosetSystem
    (x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) : GL (Fin n) (v.adicCompletion E) :=
  (proj E (Fin n) v (c x))⁻¹ *
    (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
        (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g b)) *
      minusculeDiag (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE) n j)

@[simp]
theorem locEdgeCosetSystem_def
    (x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    V.locEdgeCosetSystem J c πE j g x b =
      (proj E (Fin n) v (c x))⁻¹ *
        (GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E))
            (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g b)) *
          minusculeDiag (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE) n j) :=
  (rfl)

include hϖ hπE hg in
/-- `locEdgeCosetSystem` is a coset system for the minuscule double coset of `πE` at `v`. -/
theorem isCosetSystem_locEdgeCosetSystem
    {x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))}
    (hcvx : c x ∈ integralOn E (Fin n) {v}) :
    Subgroup.IsCosetSystem
      (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n))
      (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n))
      (minusculeDiag (Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE) n j)
      (V.locEdgeCosetSystem J c πE j g x) := by
  obtain ⟨hϖc, hπc⟩ := irreducible_and_map_localizationToCompletionIntegers hϖ hπE
  let πc := Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE
  let e := v.parahoricCosetsEquiv (K := E) (twoBlockLabel (k := n) j)
  let gc : ParahoricCosets (v.adicCompletionIntegers E) n j →
      GL (Fin n) (v.adicCompletionIntegers E) :=
    fun b ↦ GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) (g (e.symm b))
  have hgc : ∀ b, QuotientGroup.mk (gc b) = b := fun b ↦ by
    rw [← e.apply_symm_apply b]
    simp [gc, e, ← parahoricCosetsEquiv_mk, hg]
  have hd : (proj E (Fin n) v (c x))⁻¹ ∈
      integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n) :=
    inv_mem (mem_integralOn_iff.mp hcvx v rfl)
  have hbase : Subgroup.IsCosetSystem
      (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n))
      (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n))
      (minusculeDiag πc n j)
      (fun b ↦ (proj E (Fin n) v (c x))⁻¹ *
        (GeneralLinearGroup.map (algebraMap _ _) (gc b) * minusculeDiag πc n j)) :=
    Subgroup.IsCosetSystem.mul_left_of_mem hd (isCosetSystem_minusculeDiag_of_parahoric hϖc hπc hgc)
  have hfun : (fun b ↦ (proj E (Fin n) v (c x))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _) (gc b) * minusculeDiag πc n j)) ∘ e =
      V.locEdgeCosetSystem J c πE j g x :=
    funext fun b ↦ by simp [gc, locEdgeCosetSystem_def, πc]
  exact hfun ▸ hbase.comp_equiv e

include hJ hϖ hπE hg in
/-- **The split Hecke operator at a class representative, summed over localized parahoric cosets.**
For any framed hermitian space `V` and coefficient representation `ρ`, if `J` contains `K_v` and
`c x` is integral at `v`, then `(T_{v,j} F)(c x)` is the finite sum over
`b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j` of `γ_{x,b} · F(c(origin(x, b)))`. -/
theorem splitHeckeOperator_apply_rep_eq_sum_locEdge
    {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
    (ρ : Representation A (infiniteAdelicUnitaryGroup E s) M)
    {x : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))}
    (hcvx : c x ∈ integralOn E (Fin n) {v})
    {F : V.algebraicModularFormsOfLevel ρ J 1} :
    let _ := v.finite_residueField
    let _ := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime v.asIdeal) n j)
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator v hv j F.val).val
        (c x) =
      ∑ b : ParahoricCosets (Localization.AtPrime v.asIdeal) n j,
        V.coefficientRep ρ (V.splitEdgeRationalPart J c hc hv x
            (V.locEdgeCosetSystem J c πE j g x) b)
          (F.val.val (c (V.splitEdgeOrigin J c hv x (V.locEdgeCosetSystem J c πE j g x) b))) := by
  intro _ _
  obtain ⟨hϖc, hπc⟩ := irreducible_and_map_localizationToCompletionIntegers hϖ hπE
  rw [V.splitHeckeOperator_apply_rep_eq_finsum ρ J c hc hv (V.locEdgeCosetSystem J c πE j g x)
    hϖc hπc (V.isCosetSystem_locEdgeCosetSystem J c πE hϖ hπE j g hg hcvx) hJ F.property,
    finsum_eq_sum_of_fintype]

end LocEdgeCosetSystem

end TauCeti.FramedHermitianSpace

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
            ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g e.1) e.2 :
              unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram).val)⁻¹ *
          GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g e.2) *
          minusculeDiag πE n j ∧
      GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E)) h =
        (FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv e.1
          ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g e.1) e.2
          (hcv _) hJv := by
  refine v.exists_gl_localization_of_map_eq _ _ ?_
  rw [FramedHermitianSpace.map_splitEdgeOriginChange, FramedHermitianSpace.locEdgeCosetSystem,
    mul_inv_cancel_left]
  simp only [map_mul, map_inv, FramedHermitianSpace.proj_finiteRationalEmbedding_standard,
    map_minusculeDiag, mul_assoc]
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, ← GeneralLinearGroup.map_comp,
    v.algebraMap_comp_localizationToCompletionIntegers (K := E)]
  rfl

include hcv hJv hJ hfree hϖ hπE hg in
/-- **Edge coordinates of `T_{v,j}` on the standard definite space over
`Localization.AtPrime v.asIdeal`.** The origin of each edge is the double-coset class
`splitEdgeOrigin` in `Γ_{V,f} \ G_f / J`, while both change-of-basis matrices (`originChange` and
`targetChange`) live in `GL_n(𝒪_{E,v})`, so this pairs directly with a
`FrobeniusCycle (Localization.AtPrime v.asIdeal) R N`. -/
def splitEdgeCoordinatesLoc :
    EdgeCoordinates (Localization.AtPrime v.asIdeal) R
      (DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E (Fin n)))
        (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) H n j where
  origin e := (FramedHermitianSpace.standard E (Fin n)).splitEdgeOrigin J c hv e.1
    ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g e.1) e.2
  originChange e := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g e).choose
  targetChange b := (g b)⁻¹
  mk_targetChange_inv b := by rw [inv_inv, hg]
  extra := μ
  origin_prodMk_inverseTranspose_injective := by
    obtain ⟨hϖc, hπc⟩ := irreducible_and_map_localizationToCompletionIntegers hϖ hπE
    rintro ⟨x, b⟩ ⟨x', b'⟩ heq
    obtain ⟨horigin, hchange⟩ := Prod.mk.inj heq
    have hch1 := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g (x, b)).choose_spec.2
    have hch2 := (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g (x', b')).choose_spec.2
    have hchange' : (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
        ((FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv x
          ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g x) b
          (hcv _) hJv)) :
          ParahoricCosets (v.adicCompletionIntegers E) n j) =
        QuotientGroup.mk (GeneralLinearGroup.inverseTranspose
          ((FramedHermitianSpace.standard E (Fin n)).splitEdgeOriginChange J c hc hv x'
            ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g x') b'
            (horigin ▸ hcv _) hJv)) := by
      have hmap := congrArg (v.parahoricCosetsEquiv (K := E) (twoBlockLabel (k := n) j)) hchange
      simp only [parahoricCosetsEquiv_mk, GeneralLinearGroup.map_inverseTranspose, hch1,
        hch2] at hmap
      exact hmap
    obtain ⟨rfl, hb⟩ :=
      (FramedHermitianSpace.standard E (Fin n)).eq_and_mk_eq_mk_of_splitEdgeOrigin_eq J c hc hv hJv
        hJ hϖc hπc (hcv x) (hcv x') (hcv _) (hfree x)
        (by rw [FramedHermitianSpace.locEdgeCosetSystem, mul_inv_cancel_left])
        (by rw [FramedHermitianSpace.locEdgeCosetSystem, mul_inv_cancel_left]) horigin hchange'
    have hb' : v.parahoricCosetsEquiv (K := E) (twoBlockLabel (k := n) j) b =
        v.parahoricCosetsEquiv (K := E) (twoBlockLabel (k := n) j) b' := by
      rw [← hg b, ← hg b', parahoricCosetsEquiv_mk, parahoricCosetsEquiv_mk]
      exact hb
    exact Prod.ext rfl ((v.parahoricCosetsEquiv (K := E) (twoBlockLabel (k := n) j)).injective hb')

@[simp]
theorem splitEdgeCoordinatesLoc_origin
    (e : DoubleCoset.Quotient ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n j) :
    (J.splitEdgeCoordinatesLoc c hc hv hcv hJv hJ hfree πE hϖ hπE j g hg μ).origin e =
      (FramedHermitianSpace.standard E (Fin n)).splitEdgeOrigin J c hv e.1
        ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g e.1) e.2 :=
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
          ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g e.1) e.2 :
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
        ((FramedHermitianSpace.standard E (Fin n)).locEdgeCosetSystem J c πE j g e.1) e.2
        (hcv _) hJv :=
  (exists_splitEdgeOriginChangeLoc J c hc hv hcv hJv πE j g e).choose_spec.2

end EdgeCoordinatesLoc

end Subgroup
