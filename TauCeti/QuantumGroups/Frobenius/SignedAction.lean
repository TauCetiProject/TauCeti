/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre.SignedAction
public import TauCeti.QuantumGroups.Frobenius.Contraction
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower

/-!
# The Frobenius contraction as an action of the Chevalley generators up to signs

Let `k` be a field with a parameter `ζ`, and `D` a Cartan datum. If `ζᵢ = ζ^(dᵢ)` is a sign `σᵢ` for
every `i`, then on a type-1 module the commutator of `Eᵢ` and `Fᵢ` is
`σᵢ^(⟨μ, hᵢ⟩ - 1) ⟨μ, hᵢ⟩` on the weight `μ`. So `Eᵢ` and `Fᵢ` satisfy the relations between the
Chevalley generators `eᵢ` and `fⱼ` up to signs, in the sense of `TauCeti.IsSignedChevalleyAction`.

If `ζ²` has order `L ≥ 1`, then `ζᵢ* = ζ^(dᵢ ℓᵢ²)` is a sign for every `i`. The operators `Eᵢ^(ℓᵢ)`
and `Fᵢ^(ℓᵢ)` on the contraction of a type-1 module satisfy these relations for the modified datum
`D*`, with the signs `ζᵢ*`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_laurentParameter_pow_modifiedDatum_symmetrizer_eq`:
  the signs `ζᵢ*`.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.isSignedChevalleyAction`: type-1
  modules at a parameter for which every `ζᵢ` is a sign.
* `TauCeti.QuantizedEnvelopingAlgebra.isSignedChevalleyAction_contraction`: the contraction.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35, for the modified datum and the quantum Frobenius map.
* M. Gros, M. Kaneda, *Un scindage du morphisme de Frobenius quantique*, arXiv:1302.2437v2, §6, for
  the contraction.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {k : Type*} [Field k]

/-- The right side of the relation between `Eᵢ` and `Fᵢ` if the parameter is a sign. -/
private theorem sum_range_two_smul {M : Type*} [AddCommGroup M] [Module k M] {u : kˣ} {σ : ℤˣ}
    (hu : (u : k) = ((σ : ℤ) : k)) (c : ℤ) (f : ℕ → M) :
    ∑ t ∈ range 2, laurentEval (R := ℤ) u (signedLaurentQuantumBinomial c t) • f t =
      f 0 + σ ^ (c - 1) • c • f 1 := by
  obtain rfl : u = Units.map (Int.castRingHom k) σ := Units.ext hu
  have h2 : Units.map (Int.castRingHom k : ℤ →* k) σ ^ 2 = 1 := by
    rw [← map_pow, Int.units_sq, map_one]
  have h3 : σ ^ (1 - c) = σ ^ (c - 1) := by
    rw [← neg_sub, zpow_neg, Int.units_inv_eq_self]
  rw [sum_range_succ, sum_range_one, signedLaurentQuantumBinomial_zero_right, map_one, one_smul,
    signedLaurentQuantumBinomial_one_right, laurentEval_laurentQuantumInteger_of_sq_eq_one h2,
    mul_smul, Int.cast_smul_eq_zsmul, ← map_zpow, h3, Units.coe_map, Units.smul_def]
  exact congrArg _ (Int.cast_smul_eq_zsmul k _ _)

variable [Algebra ℤ[T;T⁻¹] k]

/-- If `ζ²` has order `L ≥ 1`, then every `ζᵢ* = ζ^(dᵢ ℓᵢ²)` is a sign. -/
theorem exists_laurentParameter_pow_modifiedDatum_symmetrizer_eq {L : ℕ} (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) :
    ∃ σ : ι → ℤˣ, ∀ i,
      laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = ((σ i : ℤ) : k) := by
  have h (i : ι) : ∃ σ : ℤˣ,
      laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = ((σ : ℤ) : k) := by
    have h := D.frobeniusTarget_sq_eq_one (ζ := laurentParameter k) (L := L)
      (by rw [pow_mul, hζ.pow_eq_one]) i
    rw [D.frobeniusTarget_def, mul_comm, ← D.modifiedDatum_symmetrizer L hL, sq,
      mul_self_eq_one_iff] at h
    exact h.elim (fun h => ⟨1, by simpa using h⟩) fun h => ⟨-1, by simpa using h⟩
  choose σ hσ using h
  exact ⟨σ, hσ⟩

variable [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module k M]
  [Module (IntegralFormBaseChange D k) M] [IsScalarTower k (IntegralFormBaseChange D k) M]
  [DecidableEq X] {G : InternalGrading k M X}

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
    simp only [Algebra.lsmul_coe, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply]
    rw [h.dividedE_smul_dividedF_smul hx, min_self, sum_range_two_smul (by simpa using hσ i),
      Nat.cast_one, add_sub_cancel_right, Nat.sub_zero, Nat.sub_self, specializedDividedE_zero,
      specializedDividedF_zero, one_smul, one_smul, add_sub_cancel_left]

/-- **The contraction of a type-1 module.** Let `ζ²` have order `L ≥ 1`, and let `σᵢ` be the sign
`ζᵢ* = ζ^(dᵢ ℓᵢ²)`. The operators `Eᵢ^(ℓᵢ)` and `Fᵢ^(ℓᵢ)` satisfy the relations between the
Chevalley generators `eᵢ` and `fⱼ` of the modified datum up to the signs `σᵢ`. -/
theorem isSignedChevalleyAction_contraction {L : ℕ} (hL : 0 < L)
    (h : SatisfiesWeightLaws D M G.piece) (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    {σ : ι → ℤˣ}
    (hσ : ∀ i, laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = ((σ i : ℤ) : k)) :
    IsSignedChevalleyAction (D.modifiedDatum L hL).root
      (fun i => ((D.modifiedDatum L hL).pairing.flip
        ((D.modifiedDatum L hL).coroot i)).toAddMonoidHom) σ
      (contractionGrading D L G) (fun i => contractionE L h i 1) fun i => contractionF L h i 1 where
  isHomogeneous_e i := LinearMap.isHomogeneous_def.2 fun ν x hx => by
    simpa [D.modifiedDatum_root] using contractionE_mem_piece h i 1 hx
  isHomogeneous_f i := LinearMap.isHomogeneous_def.2 fun ν x hx => by
    simpa [D.modifiedDatum_root, sub_eq_add_neg] using contractionF_mem_piece h i 1 hx
  e_f_of_ne hij x := LinearMap.congr_fun (commute_contractionE_contractionF h hij 1 1).eq x
  e_f_self {ν x} hx i := by
    rw [contractionE_contractionF_apply h hL hζ hx, min_self,
      sum_range_two_smul (by simpa using hσ i), Nat.cast_one, add_sub_cancel_right, Nat.sub_zero,
      Nat.sub_self, contractionE_zero, contractionF_zero, one_apply_eq_self,
      one_apply_eq_self, add_sub_cancel_left, LinearMap.toAddMonoidHom_coe,
      LinearMap.flip_apply]

end TauCeti.QuantizedEnvelopingAlgebra
