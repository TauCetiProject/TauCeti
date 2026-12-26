/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pinning.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence

/-!
# Existence of pinnings for `SL₂` and for commutative groups

These checks apply the existence of pinnings to `SL₂` over a field of characteristic zero, with the
diagonal torus and the upper triangular Borel subgroup. The pinnings with this torus and this Borel
subgroup correspond to the nonzero multiples `c E₁₂` of the root vector `E₁₂`, and `c = 1` gives the
standard pinning. A commutative group, for example a torus, has no simple roots, so its pinnings
have no root vectors and are determined by the torus and the Borel subgroup.
-/

public section

open TauCeti TauCeti.SpecialLinear

namespace TauCeti.PinningExistenceExamples

universe u

section SpecialLinear

variable {k : Type u} [Field k]

/-- The diagonal torus and the upper triangular Borel subgroup of `SL₂` are those of a pinning. -/
example [CharZero k] : ∃ P : Pinning k (coordinateHopfAlgebra k 2) 1,
    P.torus = (standardPinning k 1).torus ∧ P.borel = (standardPinning k 1).borel :=
  (standardPinning k 1).torus.exists_pinning
    (standardPinning k 1).reductive.reductiveCommHopfAlgProperty (standardPinning k 1).isBorel
    (standardPinning k 1).borel_le_torus

/-- The root vector of the standard pinning of `SL₂` at its only simple root is `E₁₂`. -/
theorem standardPinning_rootVector_eq (α : ULift.{u} (Fin 1) →₀ ℤ)
    (hα : (standardPinning k 1).torus.IsSimpleRoot (standardPinning k 1).borel α) :
    (standardPinning k 1).rootVector ⟨α, hα⟩ =
      rootVector (R := k) (diagonalSimpleRootIndex 1 0) := by
  obtain ⟨i, hi⟩ := (standardPinningSimpleRootEquiv (R := k) (r := 1)).surjective ⟨α, hα⟩
  rw [← hi, standardPinning_rootVector, Subsingleton.elim i 0]

variable [CharZero k]

/-- For every `c ≠ 0`, exactly one pinning of `SL₂` has the diagonal torus, the upper triangular
Borel subgroup and the root vector `c E₁₂`. -/
theorem existsUnique_pinning_rootVector_eq_smul {c : k} (hc : c ≠ 0) :
    ∃! P : Pinning k (coordinateHopfAlgebra k 2) 1, P.torus = (standardPinning k 1).torus ∧
      P.borel = (standardPinning k 1).borel ∧ ∀ α (hα : P.torus.IsSimpleRoot P.borel α),
        P.rootVector ⟨α, hα⟩ = c • rootVector (R := k) (diagonalSimpleRootIndex 1 0) := by
  refine (standardPinning k 1).torus.existsUnique_pinning_rootVector_eq
    (standardPinning k 1).reductive.reductiveCommHopfAlgProperty (standardPinning k 1).isBorel
    (standardPinning k 1).borel_le_torus (fun _ ↦ _) (fun α hα ↦ ?_) fun α hα h ↦ hc ?_
  · rw [← standardPinning_rootVector_eq α hα]
    exact Submodule.smul_mem _ c ((standardPinning k 1).rootVector_mem ⟨α, hα⟩)
  · refine (standardPinning k 1).smul_rootVector_injective ⟨α, hα⟩ ?_
    beta_reduce
    rw [standardPinning_rootVector_eq α hα, h, zero_smul]

/-- The pinning of `SL₂` with root vector `E₁₂` is the standard one. -/
example (P : Pinning k (coordinateHopfAlgebra k 2) 1)
    (hT : P.torus = (standardPinning k 1).torus) (hB : P.borel = (standardPinning k 1).borel)
    (hP : ∀ α (hα : P.torus.IsSimpleRoot P.borel α),
      P.rootVector ⟨α, hα⟩ = rootVector (R := k) (diagonalSimpleRootIndex 1 0)) :
    P = standardPinning k 1 := by
  refine (existsUnique_pinning_rootVector_eq_smul (one_ne_zero (α := k))).unique
    ⟨hT, hB, fun α hα ↦ by rw [hP α hα, one_smul]⟩ ⟨rfl, rfl, fun α hα ↦ ?_⟩
  rw [standardPinning_rootVector_eq α hα, one_smul]

end SpecialLinear

section Commutative

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] [Coalgebra.IsCocomm R H] {r : ℕ}

/-- A pinning of a commutative group, for example of a torus, has no simple roots. -/
example (P : Pinning R H r) : IsEmpty {α // P.torus.IsSimpleRoot P.borel α} :=
  ⟨fun α ↦ P.torus.not_isSimpleRoot_of_isCocomm P.borel α.val α.property⟩

/-- A pinning of a commutative group is determined by its torus and its Borel subgroup. -/
example (P Q : Pinning R H r) (hT : P.torus = Q.torus) (hB : P.borel = Q.borel) : P = Q :=
  Pinning.ext_rootVector hT hB fun α hα _ ↦ absurd hα (by simp)

end Commutative

end TauCeti.PinningExistenceExamples
