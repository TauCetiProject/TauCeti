/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pinning.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.PointConjugation

/-!
# Conjugating the standard pinning of `SL₂` by a diagonal matrix

These checks fix the sign in `TauCeti.Pinning.comapOfIso_innerConjugationIso`. For a unit `a` of a
ring `R` with connected spectrum, conjugation by `diag(a, a⁻¹)` multiplies the root vector `E₁₂` of
the standard pinning of `SL₂` by `a²`, and not by `a⁻²`, in accordance with
`diag(a, a⁻¹) E₁₂ diag(a, a⁻¹)⁻¹ = a² E₁₂`. So it fixes the standard pinning exactly when `a² = 1`:
over `ℚ`, the unit `2` gives a different pinning, and `-1` gives the same pinning. For a commutative
group, such as a torus, every inner automorphism is the identity.
-/

public noncomputable section

open CategoryTheory WithConv TauCeti TauCeti.SpecialLinear

namespace TauCeti.PinningPointConjugationExamples

universe u

variable {R : Type u} [CommRing R]

/-- The point of the rank-one split torus with coordinate `a`. -/
def torusPoint (a : Rˣ) :
    WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) →ₐ[R] R) :=
  SplitTorus.pointsMulEquiv.symm fun _ ↦ a

/-- The point of `SL₂` given by `torusPoint a` is the matrix `diag(a, a⁻¹)`. -/
theorem pointsMulEquiv_mapDomain_torusPoint (a : Rˣ) :
    (SpecialLinear.pointsMulEquiv (R := R) (A := R) 2
        (BialgHom.mapDomain (splitMaximalTorus R 1).coordinateMap.hom (torusPoint a)) :
      Matrix (Fin 2) (Fin 2) R) = !![(a : R), 0; 0, (a⁻¹ : Rˣ)] := by
  have h : BialgHom.mapDomain (splitMaximalTorus R 1).coordinateMap.hom (torusPoint a) =
      diagonalTorusPoints 1 R R (torusPoint a) := by
    rw [diagonalTorusPoints_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      BialgHom.mapDomain_apply, splitMaximalTorus_coordinateMap]
  rw [h, ← Matrix.SpecialLinearGroup.coe_GL_coe_matrix, toGL_pointsMulEquiv_diagonalTorusPoints,
    torusPoint, MulEquiv.apply_symm_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusCharacter_def, -diagonalTorusWeight_apply]

/-- The simple root of `SL₂` takes the value `a²` at `diag(a, a⁻¹)`. -/
theorem charOfPoint_torusPoint_simpleRoot (a : Rˣ) :
    DiagonalizableGroup.charOfPoint (torusPoint a).ofConv
      (Multiplicative.ofAdd ((diagonalRootDatum.{u} 1).root (diagonalSimpleRootIndex 1 0))) =
        a ^ 2 := by
  rw [charOfPoint_ofAdd_diagonalRootDatum_root, torusPoint, MulEquiv.apply_symm_apply]
  simp [torusCharacter_def, sq]

variable [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)]

/-- The standard pinning of `SL₂`, transported along conjugation by `diag(a, a⁻¹)`. -/
def conjugatePinning (a : Rˣ) : Pinning R (coordinateHopfAlgebra R 2) 1 :=
  (standardPinning R 1).comapOfIso <| (coordinateHopfAlgebra R 2).innerConjugationIso <|
    BialgHom.mapDomain (standardPinning R 1).torus.coordinateMap.hom (torusPoint a)

/-- Conjugation by `diag(a, a⁻¹)` carries the root vector `E₁₂` to `a² E₁₂`. -/
theorem conjugatePinning_rootVector (a : Rˣ)
    (h : (conjugatePinning a).torus.IsSimpleRoot (conjugatePinning a).borel
      (standardPinningSimpleRootEquiv (R := R) (r := 1) 0).val) :
    (conjugatePinning a).rootVector ⟨_, h⟩ =
      a ^ 2 • SpecialLinear.rootVector (R := R) (diagonalSimpleRootIndex 1 0) := by
  have hP : conjugatePinning a = (standardPinning R 1).rescale fun χ ↦
      DiagonalizableGroup.charOfPoint (torusPoint a).ofConv (Multiplicative.ofAdd χ) := by
    rw [conjugatePinning, Pinning.comapOfIso_innerConjugationIso]
  rw [Pinning.rootVector_congr hP _ h (hP ▸ h), Pinning.rescale_rootVector,
    standardPinning_rootVector, standardPinningSimpleRootEquiv_apply,
    charOfPoint_torusPoint_simpleRoot]

/-- Conjugation by `diag(a, a⁻¹)` fixes the standard pinning of `SL₂` exactly when `a² = 1`. -/
theorem conjugatePinning_eq_iff (a : Rˣ) :
    conjugatePinning a = standardPinning R 1 ↔ a ^ 2 = 1 := by
  rw [conjugatePinning, Pinning.comapOfIso_innerConjugationIso_eq_self_iff]
  simp only [standardPinning_torus, standardPinning_borel,
    isSimpleRoot_iff_exists_diagonalSimpleRoot, Fin.exists_fin_one, forall_eq,
    charOfPoint_torusPoint_simpleRoot]

/-- Over `ℚ`, conjugation by `diag(2, 1/2)` changes the standard pinning of `SL₂`. -/
example : conjugatePinning (Units.mk0 (2 : ℚ) two_ne_zero) ≠ standardPinning ℚ 1 := by
  rw [Ne, conjugatePinning_eq_iff, Units.ext_iff]
  norm_num

/-- Over `ℚ`, conjugation by the central matrix `diag(-1, -1)` fixes the standard pinning. -/
example : conjugatePinning (-1 : ℚˣ) = standardPinning ℚ 1 := by
  rw [conjugatePinning_eq_iff, neg_one_sq]

omit [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] in
/-- Inner automorphisms of a commutative group, for example of a torus, are trivial. -/
theorem innerConjugationIso_eq_refl (H : CommHopfAlgCat.{u} R) [Coalgebra.IsCocomm R H]
    (g : WithConv (H →ₐ[R] R)) : H.innerConjugationIso g = Iso.refl H := by
  ext1
  apply CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  rw [CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  simpa using (BialgHom.id R H).comp_pointConjugationAlgHom_mapDomain_of_isCocomm g

end TauCeti.PinningPointConjugationExamples
