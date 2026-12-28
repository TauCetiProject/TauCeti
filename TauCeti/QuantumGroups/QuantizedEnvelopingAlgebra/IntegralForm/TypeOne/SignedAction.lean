/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre.Signed.Action
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower

/-!
# Type-1 modules at a sign as actions of the Chevalley generators up to signs

Let `k` be a field with a parameter `ζ`, and `D` a Cartan datum. If `ζᵢ = ζ^(dᵢ)` is a sign `σᵢ` for
every `i`, then on a type-1 module the commutator of `Eᵢ` and `Fᵢ` is
`σᵢ^(⟨μ, hᵢ⟩ - 1) ⟨μ, hᵢ⟩` on the weight `μ`. So `Eᵢ` and `Fᵢ` satisfy the relations between the
Chevalley generators `eᵢ` and `fⱼ` up to signs, in the sense of `TauCeti.IsSignedChevalleyAction`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.isSignedChevalleyAction`: type-1
  modules at a parameter for which every `ζᵢ` is a sign.
* `TauCeti.QuantizedEnvelopingAlgebra.sum_range_two_laurentEval_smul`: the right side of the
  relation between `Eᵢ` and `Fᵢ` at a sign.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33, for the quasi-classical case, in which every `vᵢ` is `±1`.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

/-- The right side of the relation between `Eᵢ` and `Fᵢ`, with the Gaussian binomials `[c choose t]`
for `t = 0, 1`, if the parameter `u` is a sign `σ`. -/
theorem sum_range_two_laurentEval_smul {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {u : Aˣ} {σ : ℤˣ} (hu : (u : A) = ((σ : ℤ) : A)) (c : ℤ) (f : ℕ → M) :
    ∑ t ∈ range 2, laurentEval (R := ℤ) u (signedLaurentQuantumBinomial c t) • f t =
      f 0 + σ ^ (c - 1) • c • f 1 := by
  -- The value of `Units.map φ σ` is `φ σ` by definition.
  obtain rfl : u = Units.map (Int.castRingHom A) σ := Units.ext hu
  have hsq : Units.map (Int.castRingHom A : ℤ →* A) σ ^ 2 = 1 := by
    rw [← map_pow, Int.units_sq, map_one]
  have hσ : σ ^ (1 - c) = σ ^ (c - 1) := by rw [← neg_sub, zpow_neg, Int.units_inv_eq_self]
  have hc : laurentEval (R := ℤ) (Units.map (Int.castRingHom A) σ) (laurentQuantumInteger c) =
      (((σ ^ (c - 1) : ℤˣ) : ℤ) : A) * c := by
    rw [laurentEval_laurentQuantumInteger_of_sq_eq_one hsq, ← map_zpow, hσ, Units.coe_map]
    simp
  simp [sum_range_succ, hc, mul_smul, Int.cast_smul_eq_zsmul, Units.smul_def]

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X}

/-- **Type-1 modules at a parameter for which every `ζᵢ = ζ^(dᵢ)` is a sign `σᵢ`:** the operators
`Eᵢ` and `Fᵢ` satisfy the relations between the Chevalley generators `eᵢ` and `fⱼ` up to the signs
`σᵢ`. -/
theorem SatisfiesWeightLaws.isSignedChevalleyAction (h : SatisfiesWeightLaws D M G.piece)
    {σ : ι → ℤˣ} (hσ : ∀ i, laurentParameter k ^ D.symmetrizer i = ((σ i : ℤ) : k)) :
    IsSignedChevalleyAction D.root (fun i => (D.pairing.flip (D.coroot i)).toAddMonoidHom) σ G
      (fun i => Algebra.lsmul k k M (specializedDividedE D k i 1))
      fun i => Algebra.lsmul k k M (specializedDividedF D k i 1) where
  isHomogeneous_e i := LinearMap.isHomogeneous_def.2 fun μ x hx => by
    simpa using h.dividedE_smul_mem hx i 1
  isHomogeneous_f i := LinearMap.isHomogeneous_def.2 fun μ x hx => by
    simpa [sub_eq_add_neg] using h.dividedF_smul_mem hx i 1
  e_f_of_ne hij x := by
    simp only [Algebra.lsmul_coe]
    rw [← mul_smul, (commute_specializedDividedE_specializedDividedF hij _ _).eq, mul_smul]
  e_f_self {μ x} hx i := by
    simp only [Algebra.lsmul_coe]
    rw [h.dividedE_smul_dividedF_smul hx, min_self,
      sum_range_two_laurentEval_smul (by simpa using hσ i)]
    simp

end TauCeti.QuantizedEnvelopingAlgebra
