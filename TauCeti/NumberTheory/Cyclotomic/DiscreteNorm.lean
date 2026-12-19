/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.ClosedSubgroup
public import TauCeti.RingTheory.RootsOfUnity.DiscreteNorm
public import TauCeti.RingTheory.Valuation.Spectral
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Cyclotomic image over a complete discretely normed field

If `‖(p : K)‖ < 1`, a primitive p-power root of unity forces a lower bound on the
integer-normalized valuation of p, by the cyclotomic polynomial's value at one. Thus a discretely
normed field with p of norm less than one cannot contain
primitive p-power roots of every order.

A finite extension of a complete discretely normed ultrametric field has a
discrete spectral valuation. This proves that its full p-power cyclotomic tower
is infinite. Its cyclotomic Galois group embeds into the p-adic units with
closed infinite image, which is open by the principal-unit subgroup classification.
The argument applies also at p = 2.

## References

* O. Brinon and B. Conrad, *CMI Summer School Notes on p-adic Hodge Theory* (2009), §1.3, p. 8.
* J.-P. Serre, *Local Fields* (Springer, 1979), Chapter IV, §4.
-/

open TauCeti
open scoped NNReal WithZero

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

section CyclotomicImage

variable (K L : Type*) [NormedField K] [IsUltrametricDist K] [CharZero K]
  [CompleteSpace K] [(NormedField.valuation (K := K)).IsRankOneDiscrete]
  [Field L] [Algebra K L] [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

/-- The full cyclotomic tower over a complete discretely normed field in which p has
norm less than one is infinite-dimensional. -/
theorem not_finiteDimensional_cyclotomicTower_of_discreteNorm (hpK : ‖(p : K)‖ < 1) :
    ¬ FiniteDimensional K (cyclotomicTower p K L) := by
  intro hfin
  let : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne
    ⟨(p : K), Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, hpK.ne⟩
  let F := cyclotomicTower p K L
  have : FiniteDimensional K F := hfin
  let : NormedField F := spectralNorm.normedField K F
  let : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  -- The local norm and ultrametric instances are precisely those in `spectralValuation`.
  have : (NormedField.valuation (K := F)).IsRankOneDiscrete := by
    rw [valuation_spectralNorm_normedField (K := K) (L := F)]
    infer_instance
  have hpF : ‖(p : F)‖ < 1 := by
    -- The norm of the local `spectralNorm.normedField K F` instance unfolds to the spectral norm.
    change spectralNorm K F (p : F) < 1
    rw [← map_natCast (algebraMap K F), spectralNorm_extends]
    exact hpK
  exact not_hasEnoughRootsOfUnity_all_prime_pow p F hpF (fun n ↦ inferInstance)

/-- The image of the cyclotomic character of the full tower over a complete discretely
normed field is open in the p-adic units when p has norm less than one. -/
theorem isOpen_range_cyclotomicTowerCharacter_of_discreteNorm (hpK : ‖(p : K)‖ < 1) :
    IsOpen ((cyclotomicTowerCharacter p K L).range : Set ℤ_[p]ˣ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let F := cyclotomicTower p K L
  have : Infinite (F ≃ₐ[K] F) := not_finite_iff_infinite.mp fun hf ↦
    not_finiteDimensional_cyclotomicTower_of_discreteNorm p K L hpK
      (IsGalois.finiteDimensional_of_finite K F)
  have : Infinite (cyclotomicTowerCharacter p K L).range :=
    Infinite.of_injective (cyclotomicTowerCharacter p K L).rangeRestrict
      (fun a b hab ↦ cyclotomicTowerCharacter_injective p K L (congrArg Subtype.val hab))
  exact Subgroup.isOpen_padicUnits_of_isClosed_of_not_finite _
    (by rw [range_cyclotomicTowerCharacter]; exact isClosed_range_localCyclotomicCharacter p K)
    (not_finite_iff_infinite.mpr ‹_›)

end CyclotomicImage

/-- The absolute cyclotomic character of any characteristic-zero complete discretely normed
ultrametric field in which p has norm less than one has open image. -/
theorem isOpen_range_localCyclotomicCharacter_of_discreteNorm
    (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete] (hpK : ‖(p : K)‖ < 1) :
    IsOpen ((localCyclotomicCharacter p K).range : Set ℤ_[p]ˣ) := by
  have : NeZero (p : AlgebraicClosure K) :=
    ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  rw [← range_cyclotomicTowerCharacter p K (AlgebraicClosure K)]
  exact isOpen_range_cyclotomicTowerCharacter_of_discreteNorm p K (AlgebraicClosure K) hpK

end TauCeti
