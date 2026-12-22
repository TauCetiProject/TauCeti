/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading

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

* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedE_self`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedF_self`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedE_of_ne`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_normalizedF_of_ne`,
  `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_k`: Saito's formulas.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_eq_braidOperator_conj`:
  `Tᵢ^S(x) = Tᵢ(Kᵢ x Kᵢ⁻¹)`.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_symm_apply`:
  `(Tᵢ^S)⁻¹(x) = Kᵢ⁻¹ Tᵢ⁻¹(x) Kᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_apply_of_mem_gradedPiece`: the comparison
  on weight spaces.
* `TauCeti.QuantizedEnvelopingAlgebra.saitoBraidOperator_kashiwaraEquiv_negativeHalf`: the two
  automorphisms give the same elements of the half algebra.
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
  ((kashiwaraEquiv D q).symm.trans (braidOperator hgen i)).trans (kashiwaraEquiv D q)

/-- Saito's `Tᵢ^S` corresponds to Lusztig's `Tᵢ` under `Eᵢ ↦ eᵢ`, `Fᵢ ↦ fᵢ`, `K_y ↦ K_y`. -/
@[simp]
theorem saitoBraidOperator_kashiwaraEquiv (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    saitoBraidOperator hgen i (kashiwaraEquiv D q x) =
      kashiwaraEquiv D q (braidOperator hgen i x) := by
  simp [saitoBraidOperator]

@[simp]
theorem saitoBraidOperator_symm_kashiwaraEquiv (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    (saitoBraidOperator hgen i).symm (kashiwaraEquiv D q x) =
      kashiwaraEquiv D q ((braidOperator hgen i).symm x) := by
  rw [AlgEquiv.symm_apply_eq, saitoBraidOperator_kashiwaraEquiv, AlgEquiv.apply_symm_apply]

/-- **Saito's and Lusztig's braid automorphisms give the same elements of the half algebra**: if
`Tᵢ(x⁻) = y⁻`, then `Tᵢ^S(κ(x)) = κ(y)`, where `κ` is the embedding `θᵢ ↦ fᵢ`. -/
theorem saitoBraidOperator_kashiwaraEquiv_negativeHalf {i : ι}
    {x y : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (h : braidOperator hgen i (negativeHalf D q x) = negativeHalf D q y) :
    saitoBraidOperator hgen i (kashiwaraEquiv D q (negativeHalf D q x)) =
      kashiwaraEquiv D q (negativeHalf D q y) := by
  rw [saitoBraidOperator_kashiwaraEquiv, h]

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
  simp only [reverse_apply, quantumDividedPower_def, map_sum, map_smul, map_mul, map_pow,
    reverseOpEquiv_f, unop_mul, unop_pow, unop_op, kashiwaraEquiv_f,
    mul_smul_comm, smul_mul_assoc, mul_assoc]
  exact sum_congr rfl fun r _ ↦ by rw [smul_comm (quantumFactorial _ r)⁻¹]

/-! ### Comparison with Lusztig's braid operators -/

omit [DecidableEq ι] in
private theorem zpow_pairing_toral (i j : ι) (r : ℕ) :
    q ^ D.pairing (D.root i) (D.simpleTorus j + r • D.simpleTorus i) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) := by
  rw [map_add, map_nsmul, D.pairing_root_simpleTorus, D.pairing_root_simpleTorus_self,
    ← zpow_natCast, ← zpow_mul]
  congr 1; simp only [nsmul_eq_mul]; ring

private theorem smul_mul_sub_smul_mul {A : Type*} [Ring A] [Algebra K A] {c m m' n : K}
    {u x y z : A} (h : x - m • y = n • z) :
    c • m' • (u * x) - m • c • m' • (u * y) = n • (c * m') • (u * z) := by
  rw [smul_comm n, ← mul_smul_comm n, ← h, mul_sub, mul_smul_comm]
  module

private theorem smul_mul_sub_smul_mul' {A : Type*} [Ring A] [Algebra K A] {c m m' n : K}
    {u x y z : A} (h : x - m • y = n • z) :
    c • m' • (x * u) - m • c • m' • (y * u) = n • (c * m') • (z * u) := by
  rw [smul_comm n, ← smul_mul_assoc n, ← h, sub_mul, smul_mul_assoc]
  module

/-- The automorphism `Eᵢ ↦ eᵢ`, `Fᵢ ↦ fᵢ` multiplies the raising string of `Eᵢ` and `Eⱼ` by a
scalar and a torus element. -/
private theorem kashiwaraEquiv_adStringE {i : ι}
    (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringE D q i j r) =
      (q ^ D.symmetrizer i) ^ (r * (D.cartan i j + r - 1)) •
        (k D q (-(D.simpleTorus j + r • D.simpleTorus i)) * adStringE D q i j r) := by
  have hp : q ^ D.symmetrizer i ≠ 0 := hi.ne_zero
  induction r with
  | zero => simp [normalizedE_def, simpleKInv_def]
  | succ r ih =>
    have hr := quantumFactorial_ne_zero hi (r + 1)
    have h := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j) hr
    rw [← adStringE_def, ← adStringE_def] at h
    have h₁ : normalizedE D q i *
        (k D q (-(D.simpleTorus j + r • D.simpleTorus i)) * adStringE D q i j r) =
          (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) •
            (k D q (-(D.simpleTorus j + (r + 1) • D.simpleTorus i)) *
              (e D q i * adStringE D q i j r)) := by
      rw [normalizedE_def, mul_assoc, ← mul_assoc (e D q i), e_mul_k, map_neg, neg_neg,
        zpow_pairing_toral, smul_mul_assoc, mul_smul_comm, mul_assoc,
        ← mul_assoc (simpleKInv D q i), simpleKInv_def, k_mul_k]
      congr 4
      module
    have h₂ : k D q (-(D.simpleTorus j + r • D.simpleTorus i)) * adStringE D q i j r *
        normalizedE D q i = (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) •
          (k D q (-(D.simpleTorus j + (r + 1) • D.simpleTorus i)) *
            (adStringE D q i j r * e D q i)) := by
      have h₃ : adStringE D q i j r * simpleKInv D q i =
          (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) •
            (simpleKInv D q i * adStringE D q i j r) := by
        rw [simpleKInv_mul_adStringE, smul_smul, ← zpow_add₀ hp, add_neg_cancel, zpow_zero,
          one_smul]
      rw [normalizedE_def, mul_assoc, ← mul_assoc (adStringE D q i j r), h₃, smul_mul_assoc,
        mul_smul_comm, mul_assoc, ← mul_assoc (k D q _) (simpleKInv D q i), simpleKInv_def, k_mul_k]
      congr 4
      module
    refine smul_right_injective _ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr) ?_
    dsimp only
    have hc : ((r + 1 : ℕ) : ℤ) * (D.cartan i j + (r + 1 : ℕ) - 1) =
        r * (D.cartan i j + r - 1) + (D.cartan i j + 2 * r) := by push_cast; ring
    rw [← map_smul, ← h, map_sub, map_smul, map_mul, map_mul, kashiwaraEquiv_e, ih, mul_smul_comm,
      smul_mul_assoc, h₁, h₂, hc, zpow_add₀ hp (r * (D.cartan i j + r - 1))]
    exact smul_mul_sub_smul_mul h

/-- The automorphism `Eᵢ ↦ eᵢ`, `Fᵢ ↦ fᵢ` multiplies the lowering string of `Fᵢ` and `Fⱼ` by a
scalar and a torus element. -/
private theorem kashiwaraEquiv_adStringF {i : ι}
    (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringF D q i j r) =
      (q ^ D.symmetrizer i) ^ (-(r * (D.cartan i j + r - 1))) •
        (adStringF D q i j r * k D q (D.simpleTorus j + r • D.simpleTorus i)) := by
  have hp : q ^ D.symmetrizer i ≠ 0 := hi.ne_zero
  induction r with
  | zero => simp [normalizedF_def, simpleK_def]
  | succ r ih =>
    have hr := quantumFactorial_ne_zero hi (r + 1)
    have h := mul_qCommString_sub (a := D.cartan i j) (f D q i) (f D q j) hr
    rw [← adStringF_def, ← adStringF_def] at h
    have h₁ : normalizedF D q i *
        (adStringF D q i j r * k D q (D.simpleTorus j + r • D.simpleTorus i)) =
          (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * r)) •
            (f D q i * adStringF D q i j r *
              k D q (D.simpleTorus j + (r + 1) • D.simpleTorus i)) := by
      rw [normalizedF_def, mul_assoc, ← mul_assoc (simpleK D q i), simpleK_mul_adStringF,
        smul_mul_assoc, mul_smul_comm, mul_assoc (adStringF D q i j r), simpleK_def, k_mul_k,
        ← mul_assoc]
      congr 3
      module
    have h₂ : adStringF D q i j r * k D q (D.simpleTorus j + r • D.simpleTorus i) *
        normalizedF D q i = (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * r)) •
          (adStringF D q i j r * f D q i *
            k D q (D.simpleTorus j + (r + 1) • D.simpleTorus i)) := by
      rw [normalizedF_def, mul_assoc, ← mul_assoc (k D q _), k_mul_f, zpow_neg, zpow_pairing_toral,
        ← zpow_neg, smul_mul_assoc, mul_smul_comm, mul_assoc (f D q i), simpleK_def, k_mul_k,
        ← mul_assoc]
      congr 3
      module
    refine smul_right_injective _ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr) ?_
    dsimp only
    have hc : -(((r + 1 : ℕ) : ℤ) * (D.cartan i j + (r + 1 : ℕ) - 1)) =
        -(r * (D.cartan i j + r - 1)) + -(D.cartan i j + 2 * r) := by push_cast; ring
    rw [← map_smul, ← h, map_sub, map_smul, map_mul, map_mul, kashiwaraEquiv_f, ih, mul_smul_comm,
      smul_mul_assoc, h₁, h₂, hc, zpow_add₀ hp (-(r * (D.cartan i j + r - 1)))]
    exact smul_mul_sub_smul_mul' h

/-- **Saito's and Lusztig's braid automorphisms**: `Tᵢ^S(x) = Tᵢ(Kᵢ x Kᵢ⁻¹)`, for every `qᵢ`
generic. -/
theorem saitoBraidOperator_eq_braidOperator_conj (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    saitoBraidOperator hgen i x =
      braidOperator hgen i (simpleK D q i * x * simpleKInv D q i) := by
  have hn {j : ι} (hij : i ≠ j) : ((-D.cartan i j).toNat : ℤ) = -D.cartan i j :=
    D.natCast_toNat_neg_cartan hij
  have hT {j : ι} (hij : i ≠ j) : D.coreflection i (D.simpleTorus j) =
      D.simpleTorus j + (-D.cartan i j).toNat • D.simpleTorus i := by
    rw [D.coreflection_simpleTorus, ← natCast_zsmul, hn hij, neg_smul, sub_eq_add_neg]
  have hc {j : ι} (hij : i ≠ j) : ((-D.cartan i j).toNat : ℤ) *
      (D.cartan i j + (-D.cartan i j).toNat - 1) = D.cartan i j := by rw [hn hij]; ring
  induction x using normalized_induction D q with
  | algebraMap' c => simp [← Algebra.commutes c (simpleK D q i), mul_assoc]
  | e j =>
    rcases eq_or_ne i j with rfl | hij
    · rw [saitoBraidOperator_normalizedE_self, normalizedE_def, simpleK_mul_simpleKInv_assoc]
      simp [normalizedF_def, simpleK_def, simpleKInv_def, D.coreflection_simpleTorus_self,
        mul_assoc]
    · have hS : saitoBraidOperator hgen i (normalizedE D q j) =
          (q ^ D.symmetrizer i) ^ D.cartan i j •
            (k D q (-(D.simpleTorus j + (-D.cartan i j).toNat • D.simpleTorus i)) *
              adStringE D q i j (-D.cartan i j).toNat) := by
        rw [← kashiwaraEquiv_e, saitoBraidOperator_kashiwaraEquiv, braidOperator_e_of_ne hgen hij,
          kashiwaraEquiv_adStringE (hgen i), hc hij]
      rw [hS, simpleK_def, simpleKInv_def, k_mul_normalizedE_mul_k_neg, zpow_pairing_simpleTorus,
        map_smul, normalizedE_def, map_mul, simpleKInv_def, braidOperator_k, map_neg, hT hij,
        braidOperator_e_of_ne hgen hij]
  | f j =>
    rcases eq_or_ne i j with rfl | hij
    · rw [saitoBraidOperator_normalizedF_self, normalizedF_def, ← mul_assoc,
        mul_assoc _ (simpleK D q i), simpleK_mul_simpleKInv, mul_one]
      simp [normalizedE_def, simpleK_def, simpleKInv_def, D.coreflection_simpleTorus_self]
    · have hS : saitoBraidOperator hgen i (normalizedF D q j) =
          (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat •
            (q ^ D.symmetrizer i) ^ (-D.cartan i j) •
              (adStringF D q i j (-D.cartan i j).toNat *
                k D q (D.simpleTorus j + (-D.cartan i j).toNat • D.simpleTorus i)) := by
        rw [← kashiwaraEquiv_f, saitoBraidOperator_kashiwaraEquiv, braidOperator_f_of_ne hgen hij,
          map_smul, kashiwaraEquiv_adStringF (hgen i), hc hij]
      have hs : q ^ (-D.pairing (D.root j) (D.simpleTorus i)) =
          (q ^ D.symmetrizer i) ^ (-D.cartan i j) := by
        rw [zpow_neg, zpow_pairing_simpleTorus, ← zpow_neg]
      rw [hS, simpleK_def, simpleKInv_def, k_mul_normalizedF_mul_k_neg, hs, map_smul,
        normalizedF_def, map_mul, simpleK_def, braidOperator_k, hT hij,
        braidOperator_f_of_ne hgen hij, smul_mul_assoc, smul_comm]
  | k y => simp [simpleK_def, simpleKInv_def]
  | add a b ha hb => rw [map_add, ha, hb, ← map_add, mul_add, add_mul]
  | mul a b ha hb =>
    rw [map_mul, ha, hb, ← map_mul]
    congr 1
    simp only [mul_assoc, simpleKInv_mul_simpleK_assoc]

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
  rw [AlgEquiv.symm_apply_eq, saitoBraidOperator_eq_braidOperator_conj]
  simp [mul_assoc]

/-- Two words in Saito's braid automorphisms agree if and only if the same words in Lusztig's
braid operators agree. -/
theorem prod_map_saitoBraidOperator_eq_iff (ω ω' : List ι) :
    (ω.map (saitoBraidOperator hgen)).prod = (ω'.map (saitoBraidOperator hgen)).prod ↔
      (ω.map (braidOperator hgen)).prod = (ω'.map (braidOperator hgen)).prod := by
  have h (ω : List ι) : (ω.map (saitoBraidOperator hgen)).prod =
      (kashiwaraEquiv D q).autCongr (ω.map (braidOperator hgen)).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [h, h, EmbeddingLike.apply_eq_iff_eq]

end TauCeti.QuantizedEnvelopingAlgebra
