/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Nonempty

/-!
# The modulus of the triangles of the theta chain

The triangle `z` of the theta chain is twisted by the ideal `triangleModulus z ξ`: the twist
modulus `𝔪_c(ξ')` with `(ξ', c) = (ξ, 1)` for `z = false` and `(1, b)` for `z = true`
(`triangleModulus_eq_twistModulus`). It is nonzero, so it is the finite part of a modulus with
empty infinite part (`triangleModulusM`), whose places are the auxiliary prime places and the
places of `ξ'`. No two of these places are conjugate, so this modulus is conjugation-free
(`isConjFree_triangleModulusM`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.triangleModulusM`: the modulus of the triangle.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_support_triangleModulusM_iff`: its places.
* `TauCeti.OneSidedBound.AdmissibleData.isConjFree_triangleModulusM`: it is conjugation-free.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Ideal TauCeti.GlobalNumberFields
open scoped NNReal Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

/-- The triangle modulus is the twist modulus `𝔪_c(ξ')`, with `(ξ', c) = (ξ, 1)` in the grid `false`
and `(1, b)` in the grid `true`. -/
theorem triangleModulus_eq_twistModulus {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.triangleModulus z ξ = D.twistModulus (bif z then 1 else ξ) (bif z then D.b else 1) := by
  cases z <;> simp

/-- The triangle modulus is nonzero: it contains the norm of the modulus of the twist times a power
of `p₀ p₁`. -/
theorem triangleModulus_ne_bot {m : ℕ} (z : Bool) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.triangleModulus z ξ ≠ ⊥ := by
  intro h
  have hmem := D.modulusNorm_mul_auxiliaryLevel_pow_mem_twistModulus (bif z then 1 else ξ)
    (bif z then D.b else 1)
  rw [← triangleModulus_eq_twistModulus, h, Submodule.mem_bot, Nat.cast_eq_zero] at hmem
  exact (Nat.mul_pos (MFoldTwist.modulusNorm_pos _)
    (pow_pos (Nat.mul_pos D.prime_p₀.pos D.prime_p₁.pos) _)).ne' hmem

/-- The triangle modulus as a modulus with empty infinite part. -/
def triangleModulusM {m : ℕ} (z : Bool) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : Modulus E where
  finitePart := D.triangleModulus z ξ
  finitePart_ne_bot := D.triangleModulus_ne_bot z ξ
  infinitePart := ∅

/-- The finite part of the triangle modulus is `triangleModulus z ξ`. -/
@[simp]
theorem triangleModulusM_finitePart {m : ℕ} (z : Bool) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    (D.triangleModulusM z ξ).finitePart = D.triangleModulus z ξ :=
  (rfl)

/-- The places of the triangle modulus are the auxiliary prime places and the places of the twist
`ξ'`, with `ξ' = ξ` in the grid `false` and `ξ' = 1` in the grid `true`. -/
theorem mem_support_triangleModulusM_iff {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ (D.triangleModulusM z ξ).support ↔
      w ∈ D.auxiliaryPrimePlaces ∨ w ∈ (bif z then 1 else ξ).modulus := by
  classical
  rw [← Finset.mem_union]
  have hc : (bif z then D.b else 1) ≠ 0 := by cases z <;> simp [D.b_pos.ne']
  rw [Modulus.mem_support_iff, Ideal.dvd_iff_le]
  change D.triangleModulus z ξ ≤ _ ↔ _
  rw [triangleModulus_eq_twistModulus]
  exact D.twistModulus_le_asIdeal_iff _ hc w

/-- The triangle modulus has a place: every auxiliary prime place divides it. -/
theorem support_triangleModulusM_nonempty {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : (D.triangleModulusM z ξ).support.Nonempty := by
  obtain ⟨w, hw⟩ := D.auxiliaryPrimePlaces_nonempty
  exact ⟨w, (D.mem_support_triangleModulusM_iff z ξ w).mpr (.inl hw)⟩

/-- The triangle modulus is conjugation-free: the auxiliary prime places and the places of a twist
contain no conjugate pair (`disjoint_union_complexConj_auxiliaryPrimePlaces`). -/
theorem isConjFree_triangleModulusM {m : ℕ} (z : Bool) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    (D.triangleModulusM z ξ).IsConjFree := by
  classical
  rw [Modulus.isConjFree_def]
  intro w hw hcw
  rw [mem_support_triangleModulusM_iff, ← Finset.mem_union, ← Finset.mem_coe,
    Finset.coe_union] at hw hcw
  refine Set.disjoint_left.mp
    (D.disjoint_union_complexConj_auxiliaryPrimePlaces (bif z then 1 else ξ)) hcw ?_
  rw [HeightOneSpectrum.conjPlace_eq_smul]
  exact Set.smul_mem_smul_set hw

end TauCeti.OneSidedBound.AdmissibleData
