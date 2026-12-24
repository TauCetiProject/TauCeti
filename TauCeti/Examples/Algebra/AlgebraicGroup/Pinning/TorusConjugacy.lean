/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.TorusConjugacy
public import TauCeti.Examples.Algebra.AlgebraicGroup.Pinning.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ContravariantDual
import TauCeti.FieldTheory.IsAlgClosed.Units

/-!
# Pinnings that are, and that are not, conjugate by a point of the torus

These checks concern `TauCeti.Pinning.forall_exists_comapOfIso_innerConjugationIso_eq_iff`, which
says when all the pinnings with a given torus and Borel subgroup are conjugate by points of the
torus, and the hypotheses of `TauCeti.SplitMaximalTorus.simpleRootValues_surjective`.

* Over an algebraically closed field, every pinning of `SL_{r+1}` with the diagonal torus and the
  upper triangular Borel subgroup is conjugate to the standard one by a point of the torus.
* The units of the base ring must be divisible. Over any ring with connected spectrum, the pinning
  of `SL₂` with the root vector `c E₁₂` is conjugate to the standard one by a point of the torus
  exactly when the unit `c` is a square. So over `ℚ` no point of the torus carries the standard
  pinning to the one with the root vector `2 E₁₂`, and the simple root takes neither the value `2`
  nor the value `1/2`.
* The tori must have the same coordinate map, and not only the same defining ideal. The transport
  of the standard pinning of `𝔾ₘ = GL₁` along the inversion has the same torus and the same Borel
  subgroup as closed subgroups, and there are no simple roots, but the two parametrizations of the
  torus differ. No inner automorphism carries one pinning to the other.
* If there are no simple roots, two pinnings with the same torus and the same Borel subgroup are
  equal, and the point `1` conjugates one to the other.
-/

public noncomputable section

open CategoryTheory WithConv TauCeti

namespace TauCeti.PinningTorusConjugacyExamples

universe u

/-! ### The special linear group -/

section SpecialLinear

open SpecialLinear PinningPointConjugationExamples

variable {R : Type u} [CommRing R] [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)]

/-- The simple roots of the standard pinning of `SL_{r+1}` are linearly independent. -/
theorem linearIndepOn_isSimpleRoot_standardPinning (r : ℕ) :
    LinearIndepOn ℤ id
      {α | (standardPinning R r).torus.IsSimpleRoot (standardPinning R r).borel α} := by
  have h : {α | (standardPinning R r).torus.IsSimpleRoot (standardPinning R r).borel α} =
      (diagonalRootDatum.{u} r).root '' (diagonalRootBase.{u} r).support := by
    ext α
    simp only [standardPinning_torus, standardPinning_borel, Set.mem_ofPred_eq,
      isSimpleRoot_iff_exists_diagonalSimpleRoot, Set.mem_image, SetLike.mem_coe,
      mem_diagonalRootBase_support, exists_exists_eq_and, eq_comm (a := α)]
  rw [h]
  exact (diagonalRootBase.{u} r).linearIndepOn_root.id_image

/-- Over an algebraically closed field, every pinning of `SL_{r+1}` with the standard torus and
Borel subgroup is conjugate to the standard pinning by a point of the torus. -/
example (k : Type u) [Field k] [IsAlgClosed k] (r : ℕ)
    (Q : Pinning k (coordinateHopfAlgebra k (r + 1)) r)
    (htorus : (standardPinning k r).torus = Q.torus)
    (hborel : (standardPinning k r).borel = Q.borel) :
    ∃ t, (standardPinning k r).comapOfIso ((coordinateHopfAlgebra k (r + 1)).innerConjugationIso
      (BialgHom.mapDomain (standardPinning k r).torus.coordinateMap.hom t)) = Q :=
  (standardPinning k r).forall_exists_comapOfIso_innerConjugationIso_eq_iff.mpr
    (SplitMaximalTorus.simpleRootValues_surjective
      (linearIndepOn_isSimpleRoot_standardPinning r)) Q htorus hborel

omit [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] in
/-- The values of the simple root of `SL₂` at the points of the torus are the squares. -/
theorem exists_charOfPoint_simpleRoot_eq_iff_isSquare (c : Rˣ) :
    (∃ t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) →ₐ[R] R),
      DiagonalizableGroup.charOfPoint t.ofConv
        (Multiplicative.ofAdd ((diagonalRootDatum.{u} 1).root (diagonalSimpleRootIndex 1 0))) =
          c) ↔ IsSquare c := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨SplitTorus.pointsMulEquiv t ⟨0⟩, ?_⟩
    rw [charOfPoint_ofAdd_diagonalRootDatum_root]
    simp [torusCharacter_def, Unique.eq_default (⟨0⟩ : ULift.{u} (Fin 1))]
  · rintro ⟨a, rfl⟩
    exact ⟨torusPoint a, by rw [charOfPoint_torusPoint_simpleRoot, sq]⟩

/-- The pinning of `SL₂` with the root vector `c E₁₂` is conjugate to the standard pinning by a
point of the torus exactly when the unit `c` is a square. -/
theorem exists_comapOfIso_eq_rescale_iff_isSquare (c : Rˣ) :
    (∃ t, (standardPinning R 1).comapOfIso ((coordinateHopfAlgebra R 2).innerConjugationIso
        (BialgHom.mapDomain (standardPinning R 1).torus.coordinateMap.hom t)) =
      (standardPinning R 1).rescale fun _ ↦ c) ↔ IsSquare c := by
  rw [← exists_charOfPoint_simpleRoot_eq_iff_isSquare]
  refine exists_congr fun t ↦ ?_
  rw [eq_comm, Pinning.rescale_eq_comapOfIso_innerConjugationIso_iff]
  simp only [standardPinning_torus, standardPinning_borel,
    isSimpleRoot_iff_exists_diagonalSimpleRoot, Fin.exists_fin_one, forall_eq]

/-- The unit `2` of `ℚ` is not a square. -/
theorem not_isSquare_two : ¬ IsSquare (Units.mk0 (2 : ℚ) two_ne_zero) := fun h ↦ by
  have h2 : IsSquare (2 : ℚ) := h.map (Units.coeHom ℚ)
  rw [Rat.isSquare_ofNat_iff] at h2
  exact Nat.prime_two.prime.not_isSquare h2

/-- Over `ℚ`, the simple root of `SL₂` does not take the value `2` on the torus. -/
example (t : WithConv (MonoidAlgebra ℚ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) →ₐ[ℚ] ℚ)) :
    DiagonalizableGroup.charOfPoint t.ofConv
      (Multiplicative.ofAdd ((diagonalRootDatum.{0} 1).root (diagonalSimpleRootIndex 1 0))) ≠
        Units.mk0 (2 : ℚ) two_ne_zero := fun h ↦
  not_isSquare_two ((exists_charOfPoint_simpleRoot_eq_iff_isSquare _).mp ⟨t, h⟩)

/-- Over `ℚ`, the simple root of `SL₂` does not take the value `1/2` on the torus. -/
example (t : WithConv (MonoidAlgebra ℚ (Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) →ₐ[ℚ] ℚ)) :
    DiagonalizableGroup.charOfPoint t.ofConv
      (Multiplicative.ofAdd ((diagonalRootDatum.{0} 1).root (diagonalSimpleRootIndex 1 0))) ≠
        (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ := fun h ↦
  not_isSquare_two (isSquare_inv.mp
    ((exists_charOfPoint_simpleRoot_eq_iff_isSquare _).mp ⟨t, h⟩))

/-- Over `ℚ`, there is a pinning of `SL₂` with the standard torus and Borel subgroup and with the
root vector `2 E₁₂`, and no point of the torus carries the standard pinning to it. -/
example : ∃ Q : Pinning ℚ (coordinateHopfAlgebra ℚ 2) 1,
    (standardPinning ℚ 1).torus = Q.torus ∧ (standardPinning ℚ 1).borel = Q.borel ∧
      (∀ h, Q.rootVector ⟨(standardPinningSimpleRootEquiv (R := ℚ) (r := 1) 0).val, h⟩ =
        (2 : ℚ) • SpecialLinear.rootVector (R := ℚ) (diagonalSimpleRootIndex 1 0)) ∧
      ¬ ∃ t, (standardPinning ℚ 1).comapOfIso ((coordinateHopfAlgebra ℚ 2).innerConjugationIso
        (BialgHom.mapDomain (standardPinning ℚ 1).torus.coordinateMap.hom t)) = Q := by
  refine ⟨(standardPinning ℚ 1).rescale fun _ ↦ Units.mk0 2 two_ne_zero,
    (Pinning.rescale_torus _ _).symm, (Pinning.rescale_borel _ _).symm, fun h ↦ ?_,
    fun h ↦ not_isSquare_two ((exists_comapOfIso_eq_rescale_iff_isSquare _).mp h)⟩
  rw [Pinning.rescale_rootVector, standardPinning_rootVector, Units.smul_def, Units.val_mk0]

end SpecialLinear

/-! ### The multiplicative group -/

section MultiplicativeGroup

open GeneralLinear PinningPointConjugationExamples

variable (R : Type u) [CommRing R]

/-- `GL₁` is commutative. -/
theorem isCocomm_coordinateHopfAlgebra_one :
    Coalgebra.IsCocomm R (GeneralLinear.coordinateHopfAlgebra R 1) := by
  rw [← HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm, commute_iff_eq]
  apply (GeneralLinear.pointsMulEquiv 1).injective
  rw [map_mul, map_mul]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

variable [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)]

/-- The pinning of `𝔾ₘ = GL₁` whose torus is parametrized by the inversion: the transport of the
standard pinning along `g ↦ (g⁻¹)ᵀ`, which is the inversion on `GL₁`. -/
def inversePinning : Pinning R (GeneralLinear.coordinateHopfAlgebra R 1) 1 :=
  (GeneralLinear.standardPinning R 0).comapOfIso (inverseTransposeCoordinateIso R 1)

/-- The coordinate map of the torus of `inversePinning` is that of the standard torus followed by
the antipode, that is, by the inversion. -/
theorem inversePinning_torus_coordinateMap_apply (x : GeneralLinear.coordinateHopfAlgebra R 1) :
    (inversePinning R).torus.coordinateMap.hom x =
      HopfAlgebra.antipode R ((GeneralLinear.standardPinning R 0).torus.coordinateMap.hom x) := by
  have h := diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode
    (R := R) (n := 1) (HopfAlgebra.antipode R x)
  rw [HopfAlgebra.antipode_antipode] at h
  rw [← BialgHomClass.map_antipode]
  simpa [inversePinning] using h

/-- `GL₁` has no simple roots. -/
theorem not_isSimpleRoot_standardPinning_zero (α : ULift.{u} (Fin 1) →₀ ℤ) :
    ¬ (GeneralLinear.standardPinning R 0).torus.IsSimpleRoot
      (GeneralLinear.standardPinning R 0).borel α := fun h ↦
  (GeneralLinear.standardPinningSimpleRootEquiv (R := R) (r := 0)).symm ⟨α, h⟩ |>.elim0

/-- The two pinnings of `𝔾ₘ` have the same torus as a closed subgroup. -/
theorem inversePinning_torus_definingIdeal :
    (inversePinning R).torus.definingIdeal =
      (GeneralLinear.standardPinning R 0).torus.definingIdeal := by
  ext x
  rw [SplitMaximalTorus.mem_definingIdeal, SplitMaximalTorus.mem_definingIdeal,
    inversePinning_torus_coordinateMap_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← HopfAlgebra.antipode_antipode (R := R)
    ((GeneralLinear.standardPinning R 0).torus.coordinateMap.hom x), h, map_zero]

/-- The two pinnings of `𝔾ₘ` have the same Borel subgroup. -/
theorem inversePinning_borel :
    (inversePinning R).borel = (GeneralLinear.standardPinning R 0).borel := by
  -- In size one the Borel subgroup is the whole group, so its ideal is zero.
  have hbot : (GeneralLinear.standardPinning R 0).borel = ⊥ := by
    rw [GeneralLinear.standardPinning_borel, eq_bot_iff]
    intro x hx
    exact GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal_le_ker R 1 (RingHom.id _)
      (fun i j hij ↦ by omega) hx
  ext x
  rw [inversePinning, Pinning.comapOfIso_borel, HopfIdeal.mem_comapOfSurjective, hbot,
    HopfIdeal.mem_bot, HopfIdeal.mem_bot]
  exact map_eq_zero_iff _
    (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso R 1).hom).1

/-- The two pinnings of `𝔾ₘ` have different parametrized tori. -/
theorem inversePinning_torus_ne :
    (inversePinning R).torus ≠ (GeneralLinear.standardPinning R 0).torus := fun h ↦ by
  obtain ⟨x, hx⟩ := (GeneralLinear.standardPinning R 0).torus.surjective
    (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)) 1)
  have hS := inversePinning_torus_coordinateMap_apply R x
  rw [h, hx] at hS
  -- The generator of the character group would be equal to its inverse.
  have hinv := hS.trans (MonoidAlgebra.antipode_single (R := R) _ _)
  rw [HopfAlgebra.antipode_one] at hinv
  have hgen : (Finsupp.single ⟨0⟩ 1 : ULift.{u} (Fin 1) →₀ ℤ) = -Finsupp.single ⟨0⟩ 1 :=
    congrArg Multiplicative.toAdd (MonoidAlgebra.single_left_injective one_ne_zero hinv)
  simpa using DFunLike.congr_fun hgen ⟨0⟩

/-- No inner automorphism carries the standard pinning of `𝔾ₘ` to `inversePinning`. -/
example (g : WithConv (GeneralLinear.coordinateHopfAlgebra R 1 →ₐ[R] R)) :
    (GeneralLinear.standardPinning R 0).comapOfIso
        ((GeneralLinear.coordinateHopfAlgebra R 1).innerConjugationIso g) ≠
      inversePinning R := fun h ↦ by
  have := isCocomm_coordinateHopfAlgebra_one R
  refine inversePinning_torus_ne R ?_
  rw [← h, innerConjugationIso_eq_refl, Pinning.comapOfIso_torus]
  ext1
  rw [SplitMaximalTorus.comapOfIso_coordinateMap, Iso.refl_hom, Category.id_comp]

end MultiplicativeGroup

/-- If there are no simple roots, the point `1` of the torus conjugates any two pinnings with the
same torus and the same Borel subgroup. -/
example {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
    [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {r : ℕ} {P Q : Pinning R H r}
    (h : ∀ α, ¬ P.torus.IsSimpleRoot P.borel α) (htorus : P.torus = Q.torus)
    (hborel : P.borel = Q.borel) :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom 1)) =
      Q := by
  rw [(P.comapOfIso_innerConjugationIso_eq_self_iff 1).mpr fun α hα ↦ (h α hα).elim]
  exact Pinning.ext_rootVector htorus hborel fun α hα ↦ (h α hα).elim

end TauCeti.PinningTorusConjugacyExamples
