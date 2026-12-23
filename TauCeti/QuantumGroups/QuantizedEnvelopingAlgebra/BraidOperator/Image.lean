/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Sum

/-!
# The generator values of Lusztig's braid operators

For a node `i` of a symmetrizable Cartan datum `D`, this file defines the values of Lusztig's braid
operator `Tᵢ` on the generators of `QuantizedEnvelopingAlgebra D q`: `Tᵢ(Eᵢ) = -FᵢKᵢ`,
`Tᵢ(Fᵢ) = -Kᵢ⁻¹Eᵢ`, `Tᵢ(K_y) = K_(sᵢ y)` and, for `j ≠ i` with `n = -aᵢⱼ`,

    Tᵢ(Eⱼ) = ∑_(r=0)^n (-1)^r qᵢ^(-r) Eᵢ^(n-r) Eⱼ Eᵢ^(r)
    Tᵢ(Fⱼ) = ∑_(r=0)^n (-1)^r qᵢ^r Fᵢ^(r) Fⱼ Fᵢ^(n-r)

(divided powers in `qᵢ = q^(dᵢ)`), and proves that they satisfy the torus relations, the toral
conjugation relations, both commutator relations, and the quantum Serre relations for the pairs
`(i, j)`. The quantum Serre relations for the pairs `(j, i)` and `(j, l)` with `j, l ≠ i` are
proved, when all quantum factorials are nonzero, in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Serre`, and the automorphism `Tᵢ`
is `TauCeti.QuantizedEnvelopingAlgebra.braidOperator`.
These are the operators fixed among the variants of Lusztig1993 §37.1.3 by the values on `Eᵢ`,
`Fᵢ` and the coefficient `qᵢ^(-r)` on the term with `Eᵢ^(r)` on the right
(`braidImage_e_of_cartan_eq_neg_one`). The relations need `[1 - aᵢⱼ]ᵢ! ≠ 0`, that is, the
quantum factorials up to the Serre length are nonzero.

## Main definitions and results

* `braidImageFree`, `braidImage`: the generator values in the free algebra and in `U`.
* `braidImage_e_of_ne`, `braidImage_f_of_ne`: for `j ≠ i`, `Tᵢ(Eⱼ)` and `Tᵢ(Fⱼ)` are the top
  raising and lowering strings `xₙ` and `(-qᵢ)ⁿ yₙ` (`adStringE`, `adStringF`).
* `braidImage_e_mem_gradedPiece`: `Tᵢ(Eⱼ)` has degree `sᵢαⱼ`.
* `braidImage_k_mul_k`, `braidImage_conjugate_e`, `braidImage_conjugate_f`,
  `braidImage_commutator_self`, `braidImage_commutator_ne`, `serreSum_braidImage_e_eq_zero`,
  `serreSum_braidImage_f_eq_zero`: the relations.
* `braidImage_f_eq_smul_chevalleyInvolution`: each `Tᵢ(Fₗ)` is a multiple of the Chevalley image of
  `Tᵢ(Eₗ)`.
* `braidTuple`: the braid images as a generator tuple for the algebra without Serre relations.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §37.1.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-- The values of Lusztig's braid operator `Tᵢ` on the generators, in the free algebra:
`Tᵢ(Eᵢ) = -FᵢKᵢ`, `Tᵢ(Fᵢ) = -Kᵢ⁻¹Eᵢ`, `Tᵢ(K_y) = K_(sᵢ y)` and, for `j ≠ i` with `n = -aᵢⱼ`,
`Tᵢ(Eⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^(-r) Eᵢ^(n-r) Eⱼ Eᵢ^(r)` and
`Tᵢ(Fⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^r Fᵢ^(r) Fⱼ Fᵢ^(n-r)`, in `qᵢ`-divided powers. -/
noncomputable def braidImageFree (i : ι) : Generator ι Y → FreeAlgebra K (Generator ι Y)
  | .e j => if j = i then -(FreeAlgebra.ι K (.f i) * FreeAlgebra.ι K (.k (D.simpleTorus i))) else
      ∑ r ∈ range ((-D.cartan i j).toNat + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ (-(r : ℤ))) •
          (quantumDividedPower (q ^ D.symmetrizer i) (FreeAlgebra.ι K (.e i))
              ((-D.cartan i j).toNat - r) * FreeAlgebra.ι K (.e j) *
            quantumDividedPower (q ^ D.symmetrizer i) (FreeAlgebra.ι K (.e i)) r)
  | .f j => if j = i then -(FreeAlgebra.ι K (.k (-D.simpleTorus i)) * FreeAlgebra.ι K (.e i)) else
      ∑ r ∈ range ((-D.cartan i j).toNat + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ (r : ℤ)) •
          (quantumDividedPower (q ^ D.symmetrizer i) (FreeAlgebra.ι K (.f i)) r *
            FreeAlgebra.ι K (.f j) *
            quantumDividedPower (q ^ D.symmetrizer i) (FreeAlgebra.ι K (.f i))
              ((-D.cartan i j).toNat - r))
  | .k y => FreeAlgebra.ι K (.k (D.coreflection i y))

/-- The values of Lusztig's braid operator `Tᵢ` on the generators, in
`QuantizedEnvelopingAlgebra D q`: the images of `braidImageFree D q i`. -/
noncomputable def braidImage (i : ι) (g : Generator ι Y) : QuantizedEnvelopingAlgebra D q :=
  mkAlgHom D q (braidImageFree D q i g)

theorem braidImage_def (i : ι) (g : Generator ι Y) :
    braidImage D q i g = mkAlgHom D q (braidImageFree D q i g) := (rfl)

@[simp] theorem braidImage_e_self (i : ι) :
    braidImage D q i (.e i) = -(f D q i * simpleK D q i) := by
  simp [braidImage_def, braidImageFree, simpleK_def]

@[simp] theorem braidImage_f_self (i : ι) :
    braidImage D q i (.f i) = -(simpleKInv D q i * e D q i) := by
  simp [braidImage_def, braidImageFree, simpleKInv_def]

@[simp] theorem braidImage_k (i : ι) (y : Y) :
    braidImage D q i (.k y) = k D q (D.coreflection i y) := by
  simp [braidImage_def, braidImageFree]

/-- For `j ≠ i`, `Tᵢ(Eⱼ)` is the top raising string `xₙ`, `n = -aᵢⱼ`. -/
theorem braidImage_e_of_ne {i j : ι} (hij : i ≠ j) :
    braidImage D q i (.e j) = adStringE D q i j (-D.cartan i j).toNat := by
  rw [braidImage_def, braidImageFree, ite_eq_right (Ne.symm hij), adStringE_def, qCommString_def]
  simp only [map_sum, map_smul, map_mul, map_quantumDividedPower, mkAlgHom_ι, generator_e]
  refine sum_congr rfl fun r _ => ?_
  rw [D.natCast_toNat_neg_cartan hij]
  congr 3; ring

/-- For `j ≠ i`, `Tᵢ(Fⱼ)` is `(-qᵢ)^n` times the top lowering string `yₙ`, `n = -aᵢⱼ`. -/
theorem braidImage_f_of_ne {i j : ι} (hij : i ≠ j) :
    braidImage D q i (.f j) =
      (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat • adStringF D q i j (-D.cartan i j).toNat := by
  rw [braidImage_def, braidImageFree, ite_eq_right (Ne.symm hij), adStringF_def, qCommString_def,
    smul_sum, ← sum_range_reflect]
  simp only [map_sum, map_smul, map_mul, map_quantumDividedPower, mkAlgHom_ι, generator_f]
  refine sum_congr rfl fun r hr => ?_
  have hr : r ≤ (-D.cartan i j).toNat := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hr, smul_smul]
  set n := (-D.cartan i j).toNat
  have hn : (n : ℤ) = -D.cartan i j := D.natCast_toNat_neg_cartan hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
  rw [show n - r = d by omega]
  rcases eq_or_ne (q ^ D.symmetrizer i) 0 with hq | hq
  · rw [hq]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp [hd]
      · rw [quantumDividedPower_zero_left_of_ne_zero _ hd0.ne']; simp
    · rw [quantumDividedPower_zero_left_of_ne_zero _ hr0.ne']; simp
  congr 1
  rw [show (r : ℤ) * (D.cartan i j + n - 1) = -r by rw [hn]; ring, hd, zpow_neg,
    zpow_natCast, zpow_natCast, neg_pow (q ^ D.symmetrizer i), pow_add, pow_add]
  have h1 : (-1 : K) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination -h1

/-! ### The torus relations -/

/-- `Tᵢ` respects the relation `K_0 = 1`. -/
theorem braidImage_k_zero (i : ι) : braidImage D q i (.k 0) = 1 := by simp

/-- `Tᵢ` respects the relation `K_y K_z = K_(y + z)`. -/
theorem braidImage_k_mul_k (i : ι) (y z : Y) :
    braidImage D q i (.k y) * braidImage D q i (.k z) = braidImage D q i (.k (y + z)) := by
  simp

/-! ### Weights and the toral conjugation relations -/

variable {D q}

/-- `Tᵢ(Eⱼ)` has degree `sᵢαⱼ = αⱼ - aᵢⱼ αᵢ`. -/
theorem braidImage_e_mem_gradedPiece (i j : ι) :
    braidImage D q i (.e j) ∈
      gradedPiece D q (Finsupp.single j 1 - D.cartan i j • Finsupp.single i 1) := by
  rcases eq_or_ne j i with rfl | hji
  · rw [braidImage_e_self, D.cartan_apply_self]
    have h := neg_mem (SetLike.mul_mem_graded (f_mem_gradedPiece (D := D) (q := q) j)
      (simpleK_mem_gradedPiece j))
    convert h using 2
    rw [add_zero, two_smul]; abel
  · rw [braidImage_e_of_ne D q hji.symm]
    convert adStringE_mem_gradedPiece (D := D) (q := q) i j _ using 2
    rw [sub_eq_add_neg, ← neg_smul, ← natCast_zsmul, D.natCast_toNat_neg_cartan hji.symm]

/-- `Tᵢ(Fⱼ)` has degree `-sᵢαⱼ`. -/
theorem braidImage_f_mem_gradedPiece (i j : ι) :
    braidImage D q i (.f j) ∈
      gradedPiece D q (-(Finsupp.single j 1 - D.cartan i j • Finsupp.single i 1)) := by
  rcases eq_or_ne j i with rfl | hji
  · rw [braidImage_f_self, D.cartan_apply_self]
    have h := neg_mem (SetLike.mul_mem_graded (simpleKInv_mem_gradedPiece (D := D) (q := q) j)
      (e_mem_gradedPiece j))
    convert h using 2
    rw [zero_add, two_smul]; abel
  · rw [braidImage_f_of_ne D q hji.symm]
    refine Submodule.smul_mem _ _ ?_
    convert adStringF_mem_gradedPiece (D := D) (q := q) i j _ using 3
    rw [sub_eq_add_neg, ← neg_smul, ← natCast_zsmul, D.natCast_toNat_neg_cartan hji.symm]

omit [DecidableEq ι] in
private theorem pairing_linearCombination_braid (i j : ι) (y : Y) :
    D.pairing (Finsupp.linearCombination ℤ D.root
      (Finsupp.single j 1 - D.cartan i j • Finsupp.single i 1)) (D.coreflection i y) =
      D.pairing (D.root j) y := by
  rw [map_sub, map_zsmul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul, ← D.reflection_root, D.pairing_reflection_coreflection]

/-- `Tᵢ` respects the relation `K_y Eⱼ K_(-y) = q^⟨αⱼ, y⟩ Eⱼ`. -/
theorem braidImage_conjugate_e (i : ι) (y : Y) (j : ι) :
    braidImage D q i (.k y) * braidImage D q i (.e j) * braidImage D q i (.k (-y)) =
      q ^ D.pairing (D.root j) y • braidImage D q i (.e j) := by
  rw [braidImage_k, braidImage_k, map_neg,
    k_mul_mul_k_neg_of_mem_gradedPiece _ (braidImage_e_mem_gradedPiece i j),
    pairing_linearCombination_braid]

/-- `Tᵢ` respects the relation `K_y Fⱼ K_(-y) = q^(-⟨αⱼ, y⟩) Fⱼ`. -/
theorem braidImage_conjugate_f (i : ι) (y : Y) (j : ι) :
    braidImage D q i (.k y) * braidImage D q i (.f j) * braidImage D q i (.k (-y)) =
      q ^ (-D.pairing (D.root j) y) • braidImage D q i (.f j) := by
  rw [braidImage_k, braidImage_k, map_neg,
    k_mul_mul_k_neg_of_mem_gradedPiece _ (braidImage_f_mem_gradedPiece i j), map_neg, map_neg,
    LinearMap.neg_apply, pairing_linearCombination_braid]

/-! ### The commutator relations -/

/-- `[Tᵢ(Eᵢ), Tᵢ(Fᵢ)] = (Tᵢ(Kᵢ) - Tᵢ(Kᵢ⁻¹)) / (qᵢ - qᵢ⁻¹)`. -/
private theorem braidImage_commutator_self_self (i : ι) :
    braidImage D q i (.e i) * braidImage D q i (.f i) -
        braidImage D q i (.f i) * braidImage D q i (.e i) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (braidImage D q i (.k (D.simpleTorus i)) - braidImage D q i (.k (-D.simpleTorus i))) := by
  have hKEF : simpleKInv D q i * (e D q i * (f D q i * simpleK D q i)) =
      e D q i * f D q i := by
    rcases eq_or_ne (q ^ D.symmetrizer i) 0 with hq | hq
    · obtain rfl := (pow_eq_zero_iff'.mp hq).1; simp
    have hexp : (q ^ D.symmetrizer i) ^ (-2 : ℤ) * (q ^ D.symmetrizer i) ^ (2 : ℤ) = 1 := by
      rw [← zpow_add₀ hq]; simp
    have hKE := simpleKInv_mul_e D q i i
    have hFK := f_mul_simpleK D q i i
    rw [D.cartan_apply_self] at hKE hFK
    rw [← mul_assoc, hKE, hFK]
    simp only [smul_mul_smul_comm, mul_assoc, simpleKInv_mul_simpleK_assoc]
    linear_combination (norm := module) hexp • (e D q i * f D q i)
  have hEF := e_mul_f_sub_f_mul_e_self D q i
  rw [braidImage_e_self, braidImage_f_self, braidImage_k, braidImage_k, map_neg,
    D.coreflection_simpleTorus_self, neg_neg, ← simpleK_def, ← simpleKInv_def]
  simp only [neg_mul_neg, mul_assoc, simpleK_mul_simpleKInv_assoc, hKEF]
  linear_combination (norm := module) -hEF

private theorem braidImage_commutator_self_of_ne {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    braidImage D q i (.e j) * braidImage D q i (.f j) -
        braidImage D q i (.f j) * braidImage D q i (.e j) =
      (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹ •
        (braidImage D q i (.k (D.simpleTorus j)) - braidImage D q i (.k (-D.simpleTorus j))) := by
  have hn := D.natCast_toNat_neg_cartan hij
  rw [D.serreLength_eq_toNat_add_one hij] at hfac
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hfac
  have hT : D.coreflection i (D.simpleTorus j) =
      D.simpleTorus j + ((-D.cartan i j).toNat : ℤ) • D.simpleTorus i := by
    rw [D.coreflection_simpleTorus, hn, neg_smul, sub_eq_add_neg]
  rw [braidImage_e_of_ne D q hij, braidImage_f_of_ne D q hij, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, adStringE_mul_adStringF_sub hij hn hfac, smul_smul, braidImage_k, braidImage_k,
    map_neg, hT]
  congr 1
  have h1 : (-1 : K) ^ (-D.cartan i j).toNat * (-1) ^ (-D.cartan i j).toNat = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat *
      ((q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hq)
  rw [neg_pow, zpow_neg, zpow_natCast]
  linear_combination (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹ *
    ((q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat *
      ((q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat)⁻¹) * h1 +
    (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹ * h2

/-- `Tᵢ` respects the relation `[Eⱼ, Fⱼ] = (Kⱼ - Kⱼ⁻¹) / (qⱼ - qⱼ⁻¹)`. -/
theorem braidImage_commutator_self (i j : ι)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    braidImage D q i (.e j) * braidImage D q i (.f j) -
        braidImage D q i (.f j) * braidImage D q i (.e j) =
      (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹ •
        (braidImage D q i (.k (D.simpleTorus j)) - braidImage D q i (.k (-D.simpleTorus j))) := by
  rcases eq_or_ne i j with rfl | hij
  · exact braidImage_commutator_self_self i
  · exact braidImage_commutator_self_of_ne hij hfac

/-- The top raising string `xₙ`, `n = -aᵢⱼ`, `qᵢ`-commutes with `Eᵢ`: this is the quantum Serre
relation. -/
private theorem e_mul_adStringE_top {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    e D q i * adStringE D q i j (-D.cartan i j).toNat =
      (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) •
        (adStringE D q i j (-D.cartan i j).toNat * e D q i) := by
  have h := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j)
    (D.serreLength_eq_toNat_add_one hij ▸ hfac)
  rw [← adStringE_def, ← adStringE_def, ← D.serreLength_eq_toNat_add_one hij,
    adStringE_serreLength_eq_zero hij hfac, smul_zero, sub_eq_zero] at h
  rw [h, D.natCast_toNat_neg_cartan hij]; congr 2; ring

private theorem f_mul_adStringF_top {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    f D q i * adStringF D q i j (-D.cartan i j).toNat =
      (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) •
        (adStringF D q i j (-D.cartan i j).toNat * f D q i) := by
  simpa using congrArg (chevalleyInvolution D q) (e_mul_adStringE_top hij hfac)

private theorem commute_fK_adStringF_top {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    Commute (f D q i * simpleK D q i) (adStringF D q i j (-D.cartan i j).toNat) := by
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac
  have hexp : (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * ((-D.cartan i j).toNat : ℤ))) *
      (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) = 1 := by
    rw [← zpow_add₀ hq, D.natCast_toNat_neg_cartan hij]; ring_nf; simp
  have e1 := congrArg (f D q i * ·) (simpleK_mul_adStringF (D := D) (q := q) i j
    (-D.cartan i j).toNat)
  have e2 := congrArg (· * simpleK D q i) (f_mul_adStringF_top hij hfac)
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc] at e1 e2
  rw [Commute, SemiconjBy, mul_assoc]
  linear_combination (norm := module) e1 +
    (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * ((-D.cartan i j).toNat : ℤ))) • e2 +
    hexp • (adStringF D q i j (-D.cartan i j).toNat * (f D q i * simpleK D q i))

private theorem commute_adStringE_top_kInvE {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    Commute (adStringE D q i j (-D.cartan i j).toNat) (simpleKInv D q i * e D q i) := by
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac
  have hexp : (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * ((-D.cartan i j).toNat : ℤ))) *
      (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) = 1 := by
    rw [← zpow_add₀ hq, D.natCast_toNat_neg_cartan hij]; ring_nf; simp
  have e1 := congrArg (simpleKInv D q i * ·) (e_mul_adStringE_top hij hfac)
  have e2 := congrArg (· * e D q i) (simpleKInv_mul_adStringE (D := D) (q := q) i j
    (-D.cartan i j).toNat)
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc] at e1 e2
  refine Commute.symm ?_
  rw [Commute, SemiconjBy, mul_assoc]
  linear_combination (norm := module) e1 +
    (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) • e2 +
    hexp • (adStringE D q i j (-D.cartan i j).toNat * (simpleKInv D q i * e D q i))

/-- `Tᵢ` respects the relation `[Eⱼ, Fₗ] = 0` for `j ≠ l`. -/
theorem braidImage_commutator_ne (i : ι) {j l : ι} (hjl : j ≠ l)
    (hj : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (hl : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i l) ≠ 0) :
    braidImage D q i (.e j) * braidImage D q i (.f l) -
      braidImage D q i (.f l) * braidImage D q i (.e j) = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [braidImage_e_self, braidImage_f_of_ne D q hjl, mul_smul_comm, smul_mul_assoc, neg_mul,
      mul_neg, (commute_fK_adStringF_top hjl hl).eq, sub_self]
  rcases eq_or_ne i l with rfl | hil
  · rw [braidImage_e_of_ne D q hij, braidImage_f_self, neg_mul, mul_neg,
      (commute_adStringE_top_kInvE hij hj).eq, sub_self]
  · rw [braidImage_e_of_ne D q hij, braidImage_f_of_ne D q hil, mul_smul_comm, smul_mul_assoc,
      (commute_adStringE_adStringF hij hil hjl _ _ ?_ ?_).eq, sub_self]
    · exact quantumFactorial_ne_zero_of_le (by rw [D.serreLength_eq_toNat_add_one hij]; omega) hj
    · exact quantumFactorial_ne_zero_of_le (by rw [D.serreLength_eq_toNat_add_one hil]; omega) hl

/-! ### The quantum Serre relations at the node `i` -/

/-- `Tᵢ` respects the quantum Serre relation for the pair `(i, j)` among the `Eₗ`. -/
theorem serreSum_braidImage_e_eq_zero {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (fun l => braidImage D q i (.e l)) i j = 0 := by
  have hm := D.serreLength_eq_toNat_add_one hij
  have h := sum_fK_adStringE_eq_zero (D := D) (q := q) hij (D.natCast_toNat_neg_cartan hij)
    (by rwa [← hm])
  rw [serreSum_congr D q (y := fun l => (if l = i then (-1 : K) else 1) •
      (if l = i then f D q i * simpleK D q i else adStringE D q i j (-D.cartan i j).toNat))
    (by simp) (by simp [Ne.symm hij, braidImage_e_of_ne D q hij]), serreSum_smul, serreSum_def]
  simp only [↓reduceIte, Ne.symm hij, hm]
  rw [h, smul_zero]

/-- Each `Tᵢ(Fₗ)` is a nonzero multiple of the Chevalley image of `Tᵢ(Eₗ)`. -/
theorem braidImage_f_eq_smul_chevalleyInvolution {i : ι} (hq : q ^ D.symmetrizer i ≠ 0) (l : ι) :
    braidImage D q i (.f l) =
      (if l = i then (q ^ D.symmetrizer i) ^ (-2 : ℤ) else
        (-q ^ D.symmetrizer i) ^ (-D.cartan i l).toNat) •
        chevalleyInvolution D q (braidImage D q i (.e l)) := by
  rcases eq_or_ne l i with rfl | hli
  · simp only [braidImage_f_self, braidImage_e_self, ↓reduceIte, map_neg, map_mul,
      chevalleyInvolution_f, simpleK_def, chevalleyInvolution_k, smul_neg, ← simpleKInv_def]
    rw [e_mul_simpleKInv, D.cartan_apply_self, smul_smul, ← zpow_add₀ hq]
    norm_num
  · simp [hli, braidImage_e_of_ne D q hli.symm, braidImage_f_of_ne D q hli.symm]

/-- `Tᵢ` respects the quantum Serre relation for the pair `(i, j)` among the `Fₗ`. -/
theorem serreSum_braidImage_f_eq_zero {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (fun l => braidImage D q i (.f l)) i j = 0 := by
  simp_rw [braidImage_f_eq_smul_chevalleyInvolution
    (ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac)]
  rw [serreSum_smul, ← map_serreSum, serreSum_braidImage_e_eq_zero hij hfac, map_zero, smul_zero]

/-! ### The braid images as a tuple of the algebra without Serre relations -/

variable (D q) in
/-- The braid images `Tᵢ(Eⱼ)`, `Tᵢ(Fⱼ)`, `Tᵢ(K_y)` satisfy the torus and mixed relations, so they
define an algebra map from the algebra without Serre relations. -/
noncomputable def braidTuple (i : ι)
    (hfac : ∀ j, quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    WithoutSerre.GeneratorTuple D q (QuantizedEnvelopingAlgebra D q) where
  e j := braidImage D q i (.e j)
  f j := braidImage D q i (.f j)
  k y := braidImage D q i (.k y)
  k_zero := braidImage_k_zero D q i
  k_mul_k := braidImage_k_mul_k D q i
  conjugate_e := braidImage_conjugate_e i
  conjugate_f := braidImage_conjugate_f i
  commutator_self j := braidImage_commutator_self i j (hfac j)
  commutator_ne hjl := braidImage_commutator_ne i hjl (hfac _) (hfac _)

@[simp] theorem braidTuple_e (i : ι)
    (hfac : ∀ j, quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) (j : ι) :
    (braidTuple D q i hfac).e j = braidImage D q i (.e j) := (rfl)
@[simp] theorem braidTuple_f (i : ι)
    (hfac : ∀ j, quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) (j : ι) :
    (braidTuple D q i hfac).f j = braidImage D q i (.f j) := (rfl)
@[simp] theorem braidTuple_k (i : ι)
    (hfac : ∀ j, quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) (y : Y) :
    (braidTuple D q i hfac).k y = braidImage D q i (.k y) := (rfl)

/-! ### Examples -/

/-- `Tᵢ(K_(dⱼhⱼ)) = K_(dⱼhⱼ - aᵢⱼ dᵢhᵢ)`, that is, `Tᵢ(Kⱼ) = Kⱼ Kᵢ^(-aᵢⱼ)`. -/
theorem braidImage_k_simpleTorus (i j : ι) :
    braidImage D q i (.k (D.simpleTorus j)) =
      k D q (D.simpleTorus j - D.cartan i j • D.simpleTorus i) := by
  rw [braidImage_k, D.coreflection_simpleTorus]

/-- When `aᵢⱼ = 0`, `Tᵢ(Eⱼ) = Eⱼ`. -/
theorem braidImage_e_of_cartan_eq_zero {i j : ι} (h : D.cartan i j = 0) :
    braidImage D q i (.e j) = e D q j := by
  have hij : i ≠ j := by rintro rfl; simp at h
  simp [braidImage_e_of_ne D q hij, h]

/-- When `aᵢⱼ = 0`, `Tᵢ(Fⱼ) = Fⱼ`. -/
theorem braidImage_f_of_cartan_eq_zero {i j : ι} (h : D.cartan i j = 0) :
    braidImage D q i (.f j) = f D q j := by
  have hij : i ≠ j := by rintro rfl; simp at h
  simp [braidImage_f_of_ne D q hij, h]

/-- The convention witness for `aᵢⱼ = -1` (type `A₂`): `Tᵢ(Eⱼ) = EᵢEⱼ - qᵢ⁻¹EⱼEᵢ`. -/
theorem braidImage_e_of_cartan_eq_neg_one {i j : ι} (h : D.cartan i j = -1)
    (hq : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) :
    braidImage D q i (.e j) =
      e D q i * e D q j - (q ^ D.symmetrizer i)⁻¹ • (e D q j * e D q i) := by
  have hij : i ≠ j := by rintro rfl; simp at h
  rw [braidImage_e_of_ne D q hij, h, adStringE_def, qCommString_def]
  simp [sum_range_succ, quantumDividedPower_one hq, sub_eq_add_neg, h]

end TauCeti.QuantizedEnvelopingAlgebra
