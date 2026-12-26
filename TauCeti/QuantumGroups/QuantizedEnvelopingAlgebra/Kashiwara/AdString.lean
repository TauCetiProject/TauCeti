/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Basic

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding

/-!
# Kashiwara's generators and the raising and lowering strings

The automorphism `Φ = kashiwaraEquiv D q` of the quantized enveloping algebra takes `Eᵢ`, `Fᵢ`,
`K_y` to `Kᵢ⁻¹ Eᵢ`, `Fᵢ Kᵢ`, `K_y`. It multiplies a homogeneous element of the positive half by a
power of `q` and a torus element that depend only on the degree
(`kashiwaraEquiv_positiveHalf_of_mem_halfGradedPiece`). The raising string
`xᵣ = adStringE D q i j r` has degree `αⱼ + r αᵢ`, so

`Φ(xᵣ) = qᵢ^(r(aᵢⱼ + r - 1)) K_(-(dⱼhⱼ + r dᵢhᵢ)) xᵣ`.

For the lowering string `yᵣ` the torus element is on the right and the exponent has the opposite
sign. There is no hypothesis on `q`, on `i` and `j`, or on `r`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_adStringE`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_adStringF`: the strings.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

omit [DecidableEq ι] in
/-- The exponent `c(αⱼ + r αᵢ) = -dᵢ r(aᵢⱼ + r - 1)`, as a power of `qᵢ`. -/
private theorem zpow_kashiwaraExponent_string (i j : ι) (r : ℕ) :
    q ^ D.kashiwaraExponent (Finsupp.single j 1 + Finsupp.single i r) =
      (q ^ D.symmetrizer i) ^ (-(r * (D.cartan i j + r - 1))) := by
  rw [D.kashiwaraExponent_single_add, D.kashiwaraExponent_single, D.degreeTorus_single, map_nsmul,
    D.pairing_root_simpleTorus, ← zpow_natCast, ← zpow_mul]
  congr 1
  rw [nsmul_eq_mul, D.symmetrizer_mul_cartan j i]
  ring

/-- **The raising strings in Kashiwara's generators**: the automorphism `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`,
`Fᵢ ↦ Fᵢ Kᵢ`, `K_y ↦ K_y` multiplies the string `xᵣ` of `Eᵢ` and `Eⱼ` by
`qᵢ^(r(aᵢⱼ + r - 1)) K_(-(dⱼhⱼ + r dᵢhᵢ))` on the left. -/
theorem kashiwaraEquiv_adStringE (i j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringE D q i j r) =
      (q ^ D.symmetrizer i) ^ (r * (D.cartan i j + r - 1)) •
        (k D q (-(D.simpleTorus j + r • D.simpleTorus i)) * adStringE D q i j r) := by
  obtain ⟨x, hx, h⟩ : adStringE D q i j r ∈ (halfGradedPiece _ (cartanBraiding_symm D q)
      (Finsupp.single j 1 + Finsupp.single i r)).map (positiveHalf D q).toLinearMap := by
    rw [← range_positiveHalf_inf_gradedPiece]
    refine ⟨⟨qCommString (q ^ D.symmetrizer i) (D.cartan i j) (halfGenerator _ _ i)
      (halfGenerator _ _ j) r, by simp [adStringE_def]⟩, ?_⟩
    rw [map_add]
    simpa using adStringE_mem_gradedPiece (D := D) (q := q) i j r
  rw [AlgHom.toLinearMap_apply] at h
  rw [← h, kashiwaraEquiv_positiveHalf_of_mem_halfGradedPiece D hx, zpow_neg,
    zpow_kashiwaraExponent_string, zpow_neg, inv_inv, D.degreeTorus_add, D.degreeTorus_single,
    D.degreeTorus_single, one_smul]

/-- **The lowering strings in Kashiwara's generators**: the automorphism `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`,
`Fᵢ ↦ Fᵢ Kᵢ`, `K_y ↦ K_y` multiplies the string `yᵣ` of `Fᵢ` and `Fⱼ` by
`qᵢ^(-r(aᵢⱼ + r - 1)) K_(dⱼhⱼ + r dᵢhᵢ)` on the right. -/
theorem kashiwaraEquiv_adStringF (i j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringF D q i j r) =
      (q ^ D.symmetrizer i) ^ (-(r * (D.cartan i j + r - 1))) •
        (adStringF D q i j r * k D q (D.simpleTorus j + r • D.simpleTorus i)) := by
  obtain ⟨x, hx, h⟩ : adStringF D q i j r ∈ (halfGradedPiece _ (cartanBraiding_symm D q)
      (Finsupp.single j 1 + Finsupp.single i r)).map (negativeHalf D q).toLinearMap := by
    rw [← range_negativeHalf_inf_gradedPiece]
    refine ⟨⟨qCommString (q ^ D.symmetrizer i) (D.cartan i j) (halfGenerator _ _ i)
      (halfGenerator _ _ j) r, by simp [adStringF_def]⟩, ?_⟩
    rw [map_add]
    simpa using adStringF_mem_gradedPiece (D := D) (q := q) i j r
  rw [AlgHom.toLinearMap_apply] at h
  rw [← h, kashiwaraEquiv_negativeHalf_of_mem_halfGradedPiece D hx,
    zpow_kashiwaraExponent_string, D.degreeTorus_add, D.degreeTorus_single, D.degreeTorus_single,
    one_smul]

end TauCeti.QuantizedEnvelopingAlgebra
