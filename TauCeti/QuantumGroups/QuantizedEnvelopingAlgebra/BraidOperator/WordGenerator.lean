/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.ChevalleyInvolution
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Relation

/-!
# Words in the braid operators that send one raising generator to another

Let `T` be a word in Lusztig's braid operators on `U = QuantizedEnvelopingAlgebra D q`, for generic
`qₖ`, and suppose that `T Eᵢ = E_y`. Then `T Fᵢ = F_y` and `dᵢ = d_y`.

Let `Kᵢ = K_(θᵢ)` with `θᵢ = dᵢhᵢ`, and let `T Kᵢ = K_v`. The word commutes with the Chevalley
involution up to a scalar, so `T Fᵢ = a F_y` with `a ≠ 0`. The commutator of `E_y` and `a F_y` is a
nonzero multiple of `K_(θ_y) - K_(-θ_y)`, and it is the image of `[Eᵢ, Fᵢ]`, a multiple of
`K_v - K_(-v)`. So `v = ±θ_y`. As `K_v` acts on `E_y` with the scalar `q^(2dᵢ)` by which `Kᵢ` acts
on `Eᵢ`, the sign is `+` and `dᵢ = d_y`, and then `a = 1`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.list_prod_map_braidOperator_f_eq_of_e_eq`: `T Fᵢ = F_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.symmetrizer_eq_of_list_prod_map_braidOperator_e_eq`:
  `dᵢ = d_y`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 37 and 39.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {w : List ι} {i y : ι}

/-- If `a (K_y - K_y⁻¹) = b (K_v - K_(-v))` with `a ≠ 0`, then `v = d_y h_y` and `a = b`, or
`-v = d_y h_y`. -/
private theorem eq_or_neg_eq_of_smul_sub_eq {v : Y} {a b : K} (ha : a ≠ 0)
    (h : a • (simpleK D q y - simpleKInv D q y) = b • (k D q v - k D q (-v))) :
    (v = D.simpleTorus y ∧ a = b) ∨ -v = D.simpleTorus y := by
  classical
  have hne : -D.simpleTorus y ≠ D.simpleTorus y := fun h => by
    have := D.zsmul_simpleTorus_injective y (a₁ := -1) (a₂ := 1) (by simpa using h)
    omega
  rw [simpleK_def, simpleKInv_def] at h
  -- Compare the coefficients of `K_y`.
  have h1 := DFunLike.congr_fun ((linearIndependent_k D q).finsuppLinearCombination_injective
    (a₁ := .single (D.simpleTorus y) a - .single (-D.simpleTorus y) a)
    (a₂ := .single v b - .single (-v) b)
    (by simpa only [map_sub, Finsupp.linearCombination_single, smul_sub] using h))
    (D.simpleTorus y)
  by_cases hv : -v = D.simpleTorus y
  · exact .inr hv
  by_cases hv' : v = D.simpleTorus y
  · exact .inl ⟨hv', by simpa [Finsupp.single_apply, hne, hv, hv'] using h1⟩
  · exact absurd (by simpa [Finsupp.single_apply, hne, hv, hv'] using h1) ha

private theorem f_eq_and_symmetrizer_eq
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) :
    (w.map (braidOperator hgen)).prod (f D q i) = f D q y ∧ D.symmetrizer i = D.symmetrizer y := by
  have hq := (hgen i).of_pow
  have hk := list_prod_map_k (braidOperator_generator hgen) w
  set v := (w.map D.coreflection).prod (D.simpleTorus i) with hv
  have hp : D.pairing (D.root y) v = 2 * D.symmetrizer i := by
    have h := congrArg (w.map (braidOperator hgen)).prod
      (k_mul_e_mul_k_neg D q (D.simpleTorus i) i)
    simp only [map_mul, map_smul, map_neg, he, hk, ← hv] at h
    rw [← hq.zpow_injective ((k_mul_e_mul_k_neg_eq_smul_iff D hq.ne_zero _ _ _).mp h),
      D.pairing_root_simpleTorus_self]
  obtain ⟨a, ha, hω⟩ :=
    exists_list_prod_map_braidOperator_chevalleyInvolution hgen w (Finsupp.single i 1)
  have hf : (w.map (braidOperator hgen)).prod (f D q i) = a • f D q y := by
    simpa only [chevalleyInvolution_e, he] using hω _ (e_mem_gradedPiece i)
  have hy := D.pairing_root_simpleTorus_self y
  have hpos := D.symmetrizer_pos i
  -- The image of the commutator `[Eᵢ, Fᵢ]`.
  have hcomm : e D q y * a • f D q y - a • f D q y * e D q y =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • (k D q v - k D q (-v)) := by
    simpa only [map_sub, map_mul, map_smul, map_neg, simpleK_def, simpleKInv_def, he, hf, hk,
      ← hv] using congrArg (w.map (braidOperator hgen)).prod (e_mul_f_sub_f_mul_e_self D q i)
  have hc : (a * (q ^ D.symmetrizer y - (q ^ D.symmetrizer y)⁻¹)⁻¹) •
        (simpleK D q y - simpleKInv D q y) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • (k D q v - k D q (-v)) := by
    rw [← hcomm, mul_smul, ← e_mul_f_sub_f_mul_e_self]
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  rcases eq_or_neg_eq_of_smul_sub_eq (mul_ne_zero ha (inv_ne_zero (hgen y).sub_inv_ne_zero)) hc with
    ⟨h, hab⟩ | h
  · have hd : D.symmetrizer i = D.symmetrizer y := by rw [h] at hp; omega
    rw [hd, mul_eq_right₀ (inv_ne_zero (hgen y).sub_inv_ne_zero)] at hab
    exact ⟨by rw [hf, hab, one_smul], hd⟩
  · rw [← h, map_neg] at hy
    omega

/-- **A word in the braid operators that sends `Eᵢ` to `E_y` sends `Fᵢ` to `F_y`**, for every `qₖ`
generic. -/
theorem list_prod_map_braidOperator_f_eq_of_e_eq
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) :
    (w.map (braidOperator hgen)).prod (f D q i) = f D q y :=
  (f_eq_and_symmetrizer_eq hgen he).1

/-- If a word in the braid operators sends `Eᵢ` to `E_y`, then `dᵢ = d_y`, for every `qₖ`
generic. -/
theorem symmetrizer_eq_of_list_prod_map_braidOperator_e_eq
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) :
    D.symmetrizer i = D.symmetrizer y :=
  (f_eq_and_symmetrizer_eq hgen he).2

end TauCeti.QuantizedEnvelopingAlgebra
