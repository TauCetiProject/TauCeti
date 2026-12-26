/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.SimpleRootFactorization
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.AdString

/-!
# Saito's braid automorphisms

Saito's braid automorphisms `Tᵢ^S` of the quantized enveloping algebra are given, in Kashiwara's
generators `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ`, by the formulas which define Lusztig's `Tᵢ` in the
generators `Eᵢ` and `Fᵢ`. So we define `Tᵢ^S` as the conjugate of `Tᵢ` by the automorphism
`kashiwaraEquiv`, which carries `Eᵢ, Fᵢ, K_y` to `eᵢ, fᵢ, K_y`.

The main result compares the two on the same elements: `Tᵢ^S(x) = Tᵢ(Kᵢ x Kᵢ⁻¹)`. So on the elements
of weight `β` the automorphisms differ by the factor `q^⟨β, dᵢ hᵢ⟩`. Every `qᵢ` is assumed generic;
there is no finiteness assumption on the Cartan datum.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator`: the automorphism `Tᵢ^S`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_def`: `Tᵢ^S` as a bundled conjugate.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedE_self`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedF_self`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedE_of_ne`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedF_of_ne`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_k`: Saito's formulas.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_eq_conjK_trans`: `Tᵢ^S = Tᵢ ∘ Ad(Kᵢ)` as
  automorphisms.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_eq_braidOperator_conj`:
  `Tᵢ^S(x) = Tᵢ(Kᵢ x Kᵢ⁻¹)`.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_symm_apply`:
  `(Tᵢ^S)⁻¹(x) = Kᵢ⁻¹ Tᵢ⁻¹(x) Kᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_apply_of_mem_gradedPiece`: the comparison
  on weight spaces.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_kashiwaraEquiv_negativeHalf`: if
  `Tᵢ(x⁻) = y⁻`, then `Tᵢ^S(Φ(x⁻)) = Φ(y⁻)`, where `Φ = kashiwaraEquiv D q` and
  `x⁻ = negativeHalf D q x`.
* `saitoBraidOperator_kashiwaraEmbedding_eq_kashiwaraEmbedding_iff`, in the same namespace: for
  Kashiwara's embedding `κ : f → U`, `Tᵢ^S(κ(x)) = κ(y)` if and only if `Tᵢ(x⁻) = y⁻`, where now
  `x⁻ = negativeHalfInv D hq x`.
* `saitoBraidOperator_kashiwaraEmbedding_mem_range_kashiwaraEmbedding_iff`,
  `saitoBraidOperator_symm_kashiwaraEmbedding_mem_range_kashiwaraEmbedding_iff`, in the same
  namespace: `Tᵢ^S` (respectively its inverse) sends `κ(x)` into the image of `κ` if and only if the
  right (respectively left) skew derivative of `x` vanishes.
* `TauCeti.QuantizedEnvelopingAlgebra.prod_map_saitoBraidOperator_eq_iff`: two words in the `Tᵢ^S`
  agree if and only if the same words in the `Tᵢ` agree.

## References

* Y. Saito, *PBW basis of quantized universal enveloping algebras*, Publ. RIMS 30 (1994), 209–232,
  Proposition 1.3.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
-/

public section

open Finset MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **Saito's braid automorphism** `Tᵢ^S` of the quantized enveloping algebra, for every `qᵢ`
generic: the conjugate of Lusztig's `Tᵢ` by the automorphism `Eᵢ ↦ eᵢ`, `Fᵢ ↦ fᵢ`, `K_y ↦ K_y`. -/
noncomputable def saitoBraidOperator (i : ι) :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  (kashiwaraEquiv D q).autCongr (braidOperator hgen i)

/-- `Tᵢ^S` is the image of Lusztig's `Tᵢ` under conjugation by `kashiwaraEquiv`, as an isomorphism
of the group of automorphisms. -/
theorem saitoBraidOperator_def (i : ι) :
    saitoBraidOperator hgen i = (kashiwaraEquiv D q).autCongr (braidOperator hgen i) :=
  (rfl)

/-- Saito's `Tᵢ^S` corresponds to Lusztig's `Tᵢ` under `Eᵢ ↦ eᵢ`, `Fᵢ ↦ fᵢ`, `K_y ↦ K_y`. -/
@[simp]
theorem saitoBraidOperator_kashiwaraEquiv (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    saitoBraidOperator hgen i (kashiwaraEquiv D q x) =
      kashiwaraEquiv D q (braidOperator hgen i x) := by
  simp [saitoBraidOperator_def]

@[simp]
theorem saitoBraidOperator_symm_kashiwaraEquiv (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    (saitoBraidOperator hgen i).symm (kashiwaraEquiv D q x) =
      kashiwaraEquiv D q ((braidOperator hgen i).symm x) := by
  rw [AlgEquiv.symm_apply_eq, saitoBraidOperator_kashiwaraEquiv, AlgEquiv.apply_symm_apply]

/-- Let `Φ = kashiwaraEquiv D q`, and let `x⁻ = negativeHalf D q x` for `x` in the half algebra of
the bicharacter `q^(αᵢ, αⱼ)`. If `Tᵢ(x⁻) = y⁻`, then `Tᵢ^S(Φ(x⁻)) = Φ(y⁻)`. -/
theorem saitoBraidOperator_kashiwaraEquiv_negativeHalf {i : ι}
    {x y : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (h : braidOperator hgen i (negativeHalf D q x) = negativeHalf D q y) :
    saitoBraidOperator hgen i (kashiwaraEquiv D q (negativeHalf D q x)) =
      kashiwaraEquiv D q (negativeHalf D q y) := by
  rw [saitoBraidOperator_kashiwaraEquiv, h]

/-! ### Kashiwara's embedding -/

section KashiwaraEmbedding

variable (hq : q ≠ 0) {i : ι} {x y : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)}

/-- **Saito's and Lusztig's braid operators give the same elements of `f`.** Let `f` be the half
algebra of the bicharacter `q^(-(αᵢ, αⱼ))`, let `κ : f → U` be Kashiwara's embedding `θᵢ ↦ Fᵢ Kᵢ`,
and let `x⁻ = negativeHalfInv D hq x` be the image of `x` under `θᵢ ↦ Fᵢ`. Then
`Tᵢ^S(κ(x)) = κ(y)` if and only if `Tᵢ(x⁻) = y⁻`. -/
theorem saitoBraidOperator_kashiwaraEmbedding_eq_kashiwaraEmbedding_iff :
    saitoBraidOperator hgen i (kashiwaraEmbedding D hq x) = kashiwaraEmbedding D hq y ↔
      braidOperator hgen i (negativeHalfInv D hq x) = negativeHalfInv D hq y := by
  rw [← kashiwaraEquiv_negativeHalfInv, ← kashiwaraEquiv_negativeHalfInv,
    saitoBraidOperator_kashiwaraEquiv, EmbeddingLike.apply_eq_iff_eq]

/-- For `x` in the half algebra `f` of the bicharacter `q^(-(αᵢ, αⱼ))`, `Tᵢ^S` sends `κ(x)` into the
image of Kashiwara's embedding `κ` if and only if the right skew derivative of `x` vanishes. -/
theorem saitoBraidOperator_kashiwaraEmbedding_mem_range_kashiwaraEmbedding_iff :
    saitoBraidOperator hgen i (kashiwaraEmbedding D hq x) ∈ (kashiwaraEmbedding D hq).range ↔
      halfRemoveRight _ (cartanBraiding_symm D q⁻¹) i x = 0 := by
  obtain ⟨x, rfl⟩ := (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq)).surjective x
  rw [kashiwaraEmbedding_apply, AlgEquiv.symm_apply_apply, saitoBraidOperator_kashiwaraEquiv,
    kashiwaraEquiv_mem_range_kashiwaraEmbedding_iff,
    braidOperator_negativeHalf_mem_range_negativeHalf_iff, halfRemoveRight_halfEquivInv_eq_zero_iff]

/-- For `x` in the half algebra `f` of the bicharacter `q^(-(αᵢ, αⱼ))`, `(Tᵢ^S)⁻¹` sends `κ(x)` into
the image of Kashiwara's embedding `κ` if and only if the left skew derivative of `x` vanishes. -/
theorem saitoBraidOperator_symm_kashiwaraEmbedding_mem_range_kashiwaraEmbedding_iff :
    (saitoBraidOperator hgen i).symm (kashiwaraEmbedding D hq x) ∈
        (kashiwaraEmbedding D hq).range ↔
      halfRemove _ (cartanBraiding_symm D q⁻¹) i x = 0 := by
  obtain ⟨x, rfl⟩ := (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq)).surjective x
  rw [kashiwaraEmbedding_apply, AlgEquiv.symm_apply_apply, saitoBraidOperator_symm_kashiwaraEquiv,
    kashiwaraEquiv_mem_range_kashiwaraEmbedding_iff,
    braidOperator_symm_negativeHalf_mem_range_negativeHalf_iff, halfRemove_halfEquivInv_eq_zero_iff]

end KashiwaraEmbedding

/-! ### Values on the generators -/

/-- `Tᵢ^S(eᵢ) = -fᵢ Kᵢ`. -/
@[simp]
theorem saitoBraidOperator_normalizedE_self (i : ι) :
    saitoBraidOperator hgen i (normalizedE D q i) = -(normalizedF D q i * simpleK D q i) := by
  rw [← kashiwaraEquiv_e, saitoBraidOperator_kashiwaraEquiv]
  simp

/-- `Tᵢ^S(fᵢ) = -Kᵢ⁻¹ eᵢ`. -/
@[simp]
theorem saitoBraidOperator_normalizedF_self (i : ι) :
    saitoBraidOperator hgen i (normalizedF D q i) = -(simpleKInv D q i * normalizedE D q i) := by
  rw [← kashiwaraEquiv_f, saitoBraidOperator_kashiwaraEquiv]
  simp

/-- `Tᵢ^S(K_y) = K_(sᵢ y)`. -/
@[simp]
theorem saitoBraidOperator_k (i : ι) (y : Y) :
    saitoBraidOperator hgen i (k D q y) = k D q (D.coreflection i y) := by
  rw [← kashiwaraEquiv_k, saitoBraidOperator_kashiwaraEquiv]
  simp

/-- `(Tᵢ^S)⁻¹(eᵢ) = -Kᵢ⁻¹ fᵢ`. -/
@[simp]
theorem saitoBraidOperator_symm_normalizedE_self (i : ι) :
    (saitoBraidOperator hgen i).symm (normalizedE D q i) =
      -(simpleKInv D q i * normalizedF D q i) := by
  rw [← kashiwaraEquiv_e, saitoBraidOperator_symm_kashiwaraEquiv]
  simp

/-- `(Tᵢ^S)⁻¹(fᵢ) = -eᵢ Kᵢ`. -/
@[simp]
theorem saitoBraidOperator_symm_normalizedF_self (i : ι) :
    (saitoBraidOperator hgen i).symm (normalizedF D q i) =
      -(normalizedE D q i * simpleK D q i) := by
  rw [← kashiwaraEquiv_f, saitoBraidOperator_symm_kashiwaraEquiv]
  simp

/-- `(Tᵢ^S)⁻¹(K_y) = K_(sᵢ y)`. -/
@[simp]
theorem saitoBraidOperator_symm_k (i : ι) (y : Y) :
    (saitoBraidOperator hgen i).symm (k D q y) = k D q (D.coreflection i y) := by
  rw [← kashiwaraEquiv_k, saitoBraidOperator_symm_kashiwaraEquiv]
  simp

/-- `Tᵢ^S(Kⱼ) = Kⱼ Kᵢ^(-aᵢⱼ)`, written additively in the torus. -/
theorem saitoBraidOperator_simpleK (i j : ι) :
    saitoBraidOperator hgen i (simpleK D q j) =
      k D q (D.simpleTorus j - D.cartan i j • D.simpleTorus i) := by
  rw [simpleK_def, saitoBraidOperator_k, D.coreflection_simpleTorus]

/-- `Tᵢ^S(eⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^(-r) eᵢ^(n-r) eⱼ eᵢ^(r)` for `j ≠ i`, `n = -aᵢⱼ`. -/
theorem saitoBraidOperator_normalizedE_of_ne {i j : ι} (hij : i ≠ j) :
    saitoBraidOperator hgen i (normalizedE D q j) =
      ∑ r ∈ range ((-D.cartan i j).toNat + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ (-(r : ℤ))) •
          (quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i)
            ((-D.cartan i j).toNat - r) * normalizedE D q j *
              quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) r) := by
  rw [← kashiwaraEquiv_e, saitoBraidOperator_kashiwaraEquiv, braidOperator_e_of_ne hgen hij,
    adStringE_def, map_qCommString, kashiwaraEquiv_e, kashiwaraEquiv_e, qCommString_def,
    D.natCast_toNat_neg_cartan hij]
  refine sum_congr rfl fun r _ ↦ ?_
  congr 3
  ring

/-- `Tᵢ^S(fⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^r fᵢ^(r) fⱼ fᵢ^(n-r)` for `j ≠ i`, `n = -aᵢⱼ`. -/
theorem saitoBraidOperator_normalizedF_of_ne {i j : ι} (hij : i ≠ j) :
    saitoBraidOperator hgen i (normalizedF D q j) =
      ∑ r ∈ range ((-D.cartan i j).toNat + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ r) •
          (quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) r * normalizedF D q j *
            quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i)
              ((-D.cartan i j).toNat - r)) := by
  have h : braidOperator hgen i (f D q j) =
      reverse D q ((braidOperator hgen i).symm (f D q j)) := by
    rw [braidOperator_symm_apply, reverse_reverse, reverse_f]
  rw [← kashiwaraEquiv_f, saitoBraidOperator_kashiwaraEquiv, h, braidOperator_symm_f_of_ne hgen hij]
  simp only [reverse_apply, map_sum, map_smul, map_mul, map_quantumDividedPower, reverseOpEquiv_f,
    unop_mul, unop_quantumDividedPower, unop_op, kashiwaraEquiv_f, mul_assoc]

/-! ### Comparison with Lusztig's braid operators -/

/-- `Tᵢ^S(eⱼ) = qᵢ^(aᵢⱼ) Tᵢ(eⱼ)`. -/
private theorem saitoBraidOperator_normalizedE_eq_smul (i j : ι) :
    saitoBraidOperator hgen i (normalizedE D q j) =
      (q ^ D.symmetrizer i) ^ D.cartan i j • braidOperator hgen i (normalizedE D q j) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [saitoBraidOperator_normalizedE_self, ← map_smul, ← zpow_pairing_simpleTorus,
      ← k_mul_normalizedE_mul_k_neg, normalizedE_def]
    simp [normalizedF_def, simpleK_def, simpleKInv_def, mul_assoc]
  have hT : braidOperator hgen i (normalizedE D q j) =
      k D q (-(D.simpleTorus j + (-D.cartan i j).toNat • D.simpleTorus i)) *
        adStringE D q i j (-D.cartan i j).toNat := by
    rw [normalizedE_def, map_mul, simpleKInv_def, braidOperator_k, map_neg,
      D.coreflection_simpleTorus_of_ne hij, braidOperator_e_of_ne hgen hij]
  rw [hT, ← kashiwaraEquiv_e, saitoBraidOperator_kashiwaraEquiv, braidOperator_e_of_ne hgen hij,
    kashiwaraEquiv_adStringE, D.natCast_toNat_neg_cartan hij]
  congr 2
  ring

/-- `Tᵢ^S(fⱼ) = qᵢ^(-aᵢⱼ) Tᵢ(fⱼ)`. -/
private theorem saitoBraidOperator_normalizedF_eq_smul (i j : ι) :
    saitoBraidOperator hgen i (normalizedF D q j) =
      (q ^ D.symmetrizer i) ^ (-D.cartan i j) • braidOperator hgen i (normalizedF D q j) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [saitoBraidOperator_normalizedF_self, ← map_smul, ← zpow_neg_pairing_simpleTorus,
      ← k_mul_normalizedF_mul_k_neg, normalizedF_def]
    simp [normalizedE_def, simpleK_def, simpleKInv_def, mul_assoc]
  have hT : braidOperator hgen i (normalizedF D q j) =
      (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat • (adStringF D q i j (-D.cartan i j).toNat *
        k D q (D.simpleTorus j + (-D.cartan i j).toNat • D.simpleTorus i)) := by
    rw [normalizedF_def, map_mul, simpleK_def, braidOperator_k,
      D.coreflection_simpleTorus_of_ne hij, braidOperator_f_of_ne hgen hij, smul_mul_assoc]
  rw [hT, ← kashiwaraEquiv_f, saitoBraidOperator_kashiwaraEquiv, braidOperator_f_of_ne hgen hij,
    map_smul, kashiwaraEquiv_adStringF, D.natCast_toNat_neg_cartan hij, smul_comm]
  congr 3
  ring

/-- **Saito's and Lusztig's braid automorphisms**: `Tᵢ^S = Tᵢ ∘ Ad(Kᵢ)`, where `Ad(Kᵢ)` is the
conjugation `x ↦ Kᵢ x Kᵢ⁻¹`, for every `qᵢ` generic. -/
theorem saitoBraidOperator_eq_conjK_trans (i : ι) :
    saitoBraidOperator hgen i = (conjK D q (D.simpleTorus i)).trans (braidOperator hgen i) := by
  refine AlgEquiv.coe_toAlgHom_injective
    (hom_ext_normalized D q (fun j ↦ ?_) (fun j ↦ ?_) fun y ↦ ?_)
  · simpa [k_mul_normalizedE_mul_k_neg, zpow_pairing_simpleTorus] using
      saitoBraidOperator_normalizedE_eq_smul hgen i j
  · simpa [k_mul_normalizedF_mul_k_neg, zpow_pairing_simpleTorus] using
      saitoBraidOperator_normalizedF_eq_smul hgen i j
  · simp

/-- `Tᵢ^S(x) = Tᵢ(Kᵢ x Kᵢ⁻¹)`, for every `qᵢ` generic. -/
theorem saitoBraidOperator_eq_braidOperator_conj (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    saitoBraidOperator hgen i x =
      braidOperator hgen i (simpleK D q i * x * simpleKInv D q i) := by
  rw [saitoBraidOperator_eq_conjK_trans, AlgEquiv.trans_apply, conjK_apply, simpleK_def,
    simpleKInv_def]

/-- On the elements of weight `β`, Saito's braid automorphism is `q^⟨β, dᵢ hᵢ⟩` times
Lusztig's. -/
theorem saitoBraidOperator_apply_of_mem_gradedPiece (i : ι) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    saitoBraidOperator hgen i x =
      q ^ D.pairing (Finsupp.linearCombination ℤ D.root c) (D.simpleTorus i) •
        braidOperator hgen i x := by
  rw [saitoBraidOperator_eq_braidOperator_conj, simpleK_def, simpleKInv_def,
    k_mul_mul_k_neg_of_mem_gradedPiece _ hx, map_smul]

/-- `(Tᵢ^S)⁻¹(x) = Kᵢ⁻¹ Tᵢ⁻¹(x) Kᵢ`. -/
theorem saitoBraidOperator_symm_apply (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    (saitoBraidOperator hgen i).symm x =
      simpleKInv D q i * (braidOperator hgen i).symm x * simpleK D q i := by
  rw [saitoBraidOperator_eq_conjK_trans, AlgEquiv.symm_trans_apply, conjK_symm, conjK_apply,
    neg_neg, simpleK_def, simpleKInv_def]

/-- Two words in Saito's braid automorphisms agree if and only if the same words in Lusztig's
braid operators agree. -/
theorem prod_map_saitoBraidOperator_eq_iff (ω ω' : List ι) :
    (ω.map (saitoBraidOperator hgen)).prod = (ω'.map (saitoBraidOperator hgen)).prod ↔
      (ω.map (braidOperator hgen)).prod = (ω'.map (braidOperator hgen)).prod := by
  have h (ω : List ι) : (ω.map (saitoBraidOperator hgen)).prod =
      (kashiwaraEquiv D q).autCongr (ω.map (braidOperator hgen)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ ↦ saitoBraidOperator_def hgen i)
  rw [h, h, EmbeddingLike.apply_eq_iff_eq]

end TauCeti.QuantizedEnvelopingAlgebra
