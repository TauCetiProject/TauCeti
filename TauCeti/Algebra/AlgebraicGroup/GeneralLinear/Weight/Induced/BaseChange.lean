/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Induced.DualWeylModule
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Arbitrary base change of the lower-Borel induced modules of GLₙ

Extending scalars in the comodule induced from a character of the lower triangular Borel
of `GLₙ` gives the comodule induced over the new base ring. The comparison extends coefficients
of regular functions. For dominant weights it sends each standard bideterminant basis vector to
its counterpart, and for non-dominant weights both induced modules vanish.
This applies, in particular, to reduction from the integral lattice to positive characteristic.

The proof uses the standard basis from
`TauCeti.GeneralLinear.lowerInducedStandardBasis` and the fact that the comparison on coordinate
Hopf algebras respects comultiplication. See Jantzen, *Representations of Algebraic Groups*,
2nd ed., I.3.5 and II.2.6.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}
variable (hw : StrictMono w) (d : Fin n → ℤ) (l : DominantWeight n)

-- Restrict the notation for the induced module to this file.
local notation "∇[" A "," h "," a "]" =>
  GroupLike.leftWeightSubcomodule (weightParabolicWeightGroupLike A (StrictMono.injective h)
    a) (BialgHom.toCoalgHom (CommHopfAlgCat.Hom.hom
      (weightParabolicCoordinateMap A _)))

private noncomputable def lowerInducedBasisBaseChangeEquiv :
    S ⊗[R] ∇[R,hw,l.val] ≃ₗ[S] ∇[S,hw,l.val] :=
  ((lowerInducedStandardBasis R hw l).baseChange S).equiv
    (lowerInducedStandardBasis S hw l) (Equiv.refl _)

private theorem coe_lowerInducedBasisBaseChangeEquiv_apply (x : S ⊗[R] ∇[R,hw,l.val]) :
    (lowerInducedBasisBaseChangeEquiv R S hw l x : coordinateHopfAlgebra S n) =
      coordinateHopfAlgebraBaseChangeBialgEquiv R S n
        (((SMulMemClass.subtype (∇[R,hw,l.val])).baseChange S) x) := by
  let b := (lowerInducedStandardBasis R hw l).baseChange S
  have heq : (SMulMemClass.subtype (∇[S,hw,l.val])).comp
      (lowerInducedBasisBaseChangeEquiv R S hw l).toLinearMap =
      (coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toAlgEquiv.toLinearMap.comp
        ((SMulMemClass.subtype (∇[R,hw,l.val])).baseChange S) := by
    apply b.ext
    intro T
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lowerInducedBasisBaseChangeEquiv,
      Module.Basis.equiv_apply, Equiv.refl_apply, LinearMap.comp_apply]
    simp only [b, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
      SMulMemClass.subtype_apply, AlgEquiv.toLinearMap_apply, BialgEquiv.coe_toAlgEquiv]
    rw [coe_lowerInducedStandardBasis (R := S) hw l T,
      coe_lowerInducedStandardBasis (R := R) hw l T]
    rw [← Algebra.TensorProduct.includeRight_apply, map_mul, map_mul]
    simp only [Algebra.TensorProduct.includeRight_apply]
    congr 1
    · rw [coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_transposeCoordinateAlgEquiv,
        coordinateHopfAlgebraBaseChangeBialgEquiv_tmul_coordinateRingMap]
      simp only [one_smul, DualWeylModule.map_bideterminant]
    · rw [coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_determinantGroupLike_zpow]
  exact DFunLike.congr_fun heq x

private noncomputable def lowerInducedBaseChangeToRegular :
    letI := Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n) (M := ∇[R,hw,d]) S
    letI : Comodule S (coordinateHopfAlgebra S n) (S ⊗[R] ∇[R,hw,d]) :=
      Comodule.Corestrict (coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toBialgHom.toCoalgHom
    Comodule.Hom S (coordinateHopfAlgebra S n) (S ⊗[R] ∇[R,hw,d])
      (coordinateHopfAlgebra S n) := by
  dsimp only
  let c := (coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toBialgHom.toCoalgHom
  letI := Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n) (M := ∇[R,hw,d]) S
  let extendedInclusion : Comodule.Hom S (S ⊗[R] coordinateHopfAlgebra R n) (S ⊗[R] ∇[R,hw,d])
      (S ⊗[R] coordinateHopfAlgebra R n) :=
    { toLinearMap := (SMulMemClass.subtype (∇[R,hw,d])).baseChange S
      map_coact := by
        have h :=
          letI := Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n)
            (M := coordinateHopfAlgebra R n) S
          (Comodule.Hom.baseChange S (Subcomodule.subtype (R := R) (∇[R,hw,d]))).map_coact
        rw [Comodule.Hom.baseChange_toLinearMap, Subcomodule.subtype_toLinearMap,
          Comodule.baseChange_self (R := R) (H := coordinateHopfAlgebra R n) S] at h
        exact h }
  letI : Comodule S (coordinateHopfAlgebra S n) (S ⊗[R] coordinateHopfAlgebra R n) :=
    Comodule.Corestrict c
  letI : Comodule S (coordinateHopfAlgebra S n) (S ⊗[R] ∇[R,hw,d]) :=
    Comodule.Corestrict c
  exact c.toComoduleHom.comp (Comodule.corestrictHom c extendedInclusion)

private theorem lowerInducedBaseChangeToRegular_apply (x : S ⊗[R] ∇[R,hw,d]) :
    lowerInducedBaseChangeToRegular R S hw d x =
      coordinateHopfAlgebraBaseChangeBialgEquiv R S n
        ((SMulMemClass.subtype (∇[R,hw,d])).baseChange S x) := by
  unfold lowerInducedBaseChangeToRegular
  simp only [id_eq, Comodule.Hom.comp_apply, CoalgHom.toComoduleHom_apply,
    Comodule.corestrictHom_apply, BialgHom.toCoalgHom_apply, BialgEquiv.coe_toBialgHom]
  -- The linear map of `extendedInclusion` is the scalar extension of the subtype inclusion.
  rfl

private theorem lowerInduced_subsingleton (hd : ¬Antitone d) : Subsingleton ∇[R,hw,d] := by
  exact Submodule.subsingleton_iff_eq_bot.mpr
    (Subcomodule.toSubmodule_eq_bot.mpr
      (leftWeightSubcomodule_weightParabolicWeightGroupLike_eq_bot_of_not_antitone R hw hd))

private theorem lowerInducedBaseChangeToRegular_mem (x : S ⊗[R] ∇[R,hw,d]) :
    lowerInducedBaseChangeToRegular R S hw d x ∈ ∇[S,hw,d] := by
  by_cases hd : Antitone d
  · rw [lowerInducedBaseChangeToRegular_apply,
      ← coe_lowerInducedBasisBaseChangeEquiv_apply R S hw ⟨d, hd⟩]
    exact (lowerInducedBasisBaseChangeEquiv R S hw ⟨d, hd⟩ x).property
  · have := lowerInduced_subsingleton R hw d hd
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

/-- The canonical scalar extension morphism for the lower-Borel induced comodule of a
character, with the coefficient coalgebra identified with the general linear coordinate Hopf algebra
over the new base. -/
noncomputable def lowerInducedBaseChangeHom :
    letI := Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n) (M := ∇[R,hw,d]) S
    letI : Comodule S (coordinateHopfAlgebra S n) (S ⊗[R] ∇[R,hw,d]) :=
      Comodule.Corestrict
        (coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toBialgHom.toCoalgHom
    Comodule.Hom S (coordinateHopfAlgebra S n) (S ⊗[R] ∇[R,hw,d]) (∇[S,hw,d]) :=
  letI := Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n) (M := ∇[R,hw,d]) S
  letI : Comodule S (coordinateHopfAlgebra S n) (S ⊗[R] ∇[R,hw,d]) :=
    Comodule.Corestrict
      (coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toBialgHom.toCoalgHom
  (lowerInducedBaseChangeToRegular R S hw d).codRestrict (∇[S,hw,d])
    (lowerInducedBaseChangeToRegular_mem R S hw d)

/-- The base-change morphism is the coordinate Hopf algebra comparison on regular functions. -/
@[simp]
theorem coe_lowerInducedBaseChangeHom_apply (x : S ⊗[R] ∇[R,hw,d]) :
    (lowerInducedBaseChangeHom R S hw d x : coordinateHopfAlgebra S n) =
      coordinateHopfAlgebraBaseChangeBialgEquiv R S n
        ((SMulMemClass.subtype (∇[R,hw,d])).baseChange S x) := by
  let := Comodule.baseChange (R := R) (H := coordinateHopfAlgebra R n) (M := ∇[R,hw,d]) S
  let : Comodule S (coordinateHopfAlgebra S n) (S ⊗[R] ∇[R,hw,d]) :=
    Comodule.Corestrict
      (coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toBialgHom.toCoalgHom
  rw [lowerInducedBaseChangeHom, Comodule.Hom.codRestrict_apply]
  exact lowerInducedBaseChangeToRegular_apply R S hw d x

private theorem lowerInducedBaseChangeHom_eq_basisEquiv (x : S ⊗[R] ∇[R,hw,l.val]) :
    lowerInducedBaseChangeHom R S hw l.val x = lowerInducedBasisBaseChangeEquiv R S hw l x :=
  Subtype.ext ((coe_lowerInducedBaseChangeHom_apply R S hw l.val x).trans
    (coe_lowerInducedBasisBaseChangeEquiv_apply R S hw l x).symm)

/-- Base change sends a standard bideterminant basis vector to the basis vector for the same
tableau over the new base. -/
@[simp]
theorem lowerInducedBaseChangeHom_one_tmul_lowerInducedStandardBasis
    (T : BoundedSSYT n l.detShiftShape) :
    lowerInducedBaseChangeHom R S hw l.val (1 ⊗ₜ[R] lowerInducedStandardBasis R hw l T) =
      lowerInducedStandardBasis S hw l T := by
  rw [lowerInducedBaseChangeHom_eq_basisEquiv, ← Module.Basis.baseChange_apply,
    lowerInducedBasisBaseChangeEquiv, Module.Basis.equiv_apply, Equiv.refl_apply]

/-- Induction from any integral character of the lower Borel commutes with arbitrary base change. -/
theorem lowerInducedBaseChangeHom_bijective :
    Function.Bijective (lowerInducedBaseChangeHom R S hw d) := by
  by_cases hd : Antitone d
  · rw [funext (lowerInducedBaseChangeHom_eq_basisEquiv R S hw ⟨d, hd⟩)]
    exact (lowerInducedBasisBaseChangeEquiv R S hw ⟨d, hd⟩).bijective
  · have := lowerInduced_subsingleton R hw d hd
    have := lowerInduced_subsingleton S hw d hd
    exact Function.bijective_of_subsingleton' _

end TauCeti.GeneralLinear
