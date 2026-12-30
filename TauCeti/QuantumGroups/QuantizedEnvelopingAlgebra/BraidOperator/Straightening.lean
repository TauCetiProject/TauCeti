/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RootVector
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RankTwo
import TauCeti.QuantumGroups.QuantumInteger.Straightening
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Straightening consecutive root vectors

Two consecutive distinct letters `i j` contribute root vectors whose reversed product is
`qᵢ^aᵢⱼ` times the ordered product. In a block `i j i` of type `A₂`, moving the third vector
past the first contributes a multiple of the middle vector. With Lusztig's braid operators
the multiple is `-qᵢ` on the positive side and `1` on the negative side.

The divided-power formulas give ordered monomials with Laurent polynomial coefficients,
as needed for integral PBW bases. They apply after any common braid prefix, without
requiring the whole word to be reduced.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Chapters 40–42.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

open Finset

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {ω : List ι} {k l r : Fin ω.length}

private theorem prefix_succ (hkl : l.val = k.val + 1) (x : QuantizedEnvelopingAlgebra D q) :
    ((ω.take l).map (braidOperator hgen)).prod x =
      ((ω.take k).map (braidOperator hgen)).prod (braidOperator hgen ω[k] x) := by
  rw [hkl, List.take_succ_eq_append_getElem k.isLt, Fin.getElem_fin]
  simp [AlgEquiv.mul_apply]

/-- Straightening adjacent positive root vectors for distinct letters. -/
theorem rootVectorE_mul_rootVectorE_of_succ (hkl : l.val = k.val + 1) (hne : ω[k] ≠ ω[l]) :
    rootVectorE hgen ω l * rootVectorE hgen ω k =
      (q ^ D.symmetrizer ω[k]) ^ D.cartan ω[k] ω[l] •
        (rootVectorE hgen ω k * rootVectorE hgen ω l) := by
  simp only [rootVectorE_def, prefix_succ hgen hkl, ← map_mul, ← map_smul]
  apply congrArg ((ω.take k).map (braidOperator hgen)).prod
  apply (braidOperator hgen ω[k]).symm.injective
  simp only [map_mul, map_smul, AlgEquiv.symm_apply_apply, braidOperator_symm_e_self,
    mul_neg, neg_mul, smul_neg]
  rw [← mul_assoc, e_mul_simpleKInv, smul_mul_assoc, mul_assoc,
    (commute_e_f D q hne.symm).eq, mul_assoc]

/-- Straightening adjacent negative root vectors for distinct letters. -/
theorem rootVectorF_mul_rootVectorF_of_succ (hkl : l.val = k.val + 1) (hne : ω[k] ≠ ω[l]) :
    rootVectorF hgen ω l * rootVectorF hgen ω k =
      (q ^ D.symmetrizer ω[k]) ^ D.cartan ω[k] ω[l] •
        (rootVectorF hgen ω k * rootVectorF hgen ω l) := by
  simp only [rootVectorF_def, prefix_succ hgen hkl, ← map_mul, ← map_smul]
  apply congrArg ((ω.take k).map (braidOperator hgen)).prod
  apply (braidOperator hgen ω[k]).symm.injective
  simp only [map_mul, map_smul, AlgEquiv.symm_apply_apply, braidOperator_symm_f_self,
    mul_neg, neg_mul, smul_neg]
  rw [← mul_assoc, (commute_e_f D q hne).symm.eq, mul_assoc, f_mul_simpleK,
    mul_smul_comm, mul_assoc]

/-- Straightening divided powers of adjacent positive root vectors. The parameters of
the two divided powers may be chosen independently. -/
theorem quantumDividedPower_rootVectorE_mul_quantumDividedPower_rootVectorE_of_succ
    (hkl : l.val = k.val + 1) (hne : ω[k] ≠ ω[l]) (u v : K) (m n : ℕ) :
    quantumDividedPower u (rootVectorE hgen ω l) m *
        quantumDividedPower v (rootVectorE hgen ω k) n =
      ((q ^ D.symmetrizer ω[k]) ^ D.cartan ω[k] ω[l]) ^ (m * n) •
        (quantumDividedPower v (rootVectorE hgen ω k) n *
          quantumDividedPower u (rootVectorE hgen ω l) m) := by
  rw [mul_quantumDividedPower_of_mul_eq_smul_mul v
    (quantumDividedPower_mul_of_mul_eq_smul_mul u
      (rootVectorE_mul_rootVectorE_of_succ hgen hkl hne) m), pow_mul]

/-- Straightening divided powers of adjacent negative root vectors. The parameters of
the two divided powers may be chosen independently. -/
theorem quantumDividedPower_rootVectorF_mul_quantumDividedPower_rootVectorF_of_succ
    (hkl : l.val = k.val + 1) (hne : ω[k] ≠ ω[l]) (u v : K) (m n : ℕ) :
    quantumDividedPower u (rootVectorF hgen ω l) m *
        quantumDividedPower v (rootVectorF hgen ω k) n =
      ((q ^ D.symmetrizer ω[k]) ^ D.cartan ω[k] ω[l]) ^ (m * n) •
        (quantumDividedPower v (rootVectorF hgen ω k) n *
          quantumDividedPower u (rootVectorF hgen ω l) m) := by
  rw [mul_quantumDividedPower_of_mul_eq_smul_mul v
    (quantumDividedPower_mul_of_mul_eq_smul_mul u
      (rootVectorF_mul_rootVectorF_of_succ hgen hkl hne) m), pow_mul]

section TypeATwo

variable (hkl : l.val = k.val + 1) (hlr : r.val = l.val + 1) (hr : ω[r] = ω[k])
  (hij : D.cartan ω[k] ω[l] = -1) (hji : D.cartan ω[l] ω[k] = -1)

include hkl hlr hr hij hji

/-- The outer positive root vectors of an `i j i` block of type `A₂` straighten with
correction term `-qᵢ E_{β_l}`. -/
theorem rootVectorE_mul_rootVectorE_of_typeATwo :
    rootVectorE hgen ω r * rootVectorE hgen ω k =
      q ^ D.symmetrizer ω[k] • (rootVectorE hgen ω k * rootVectorE hgen ω r) +
        (-q ^ D.symmetrizer ω[k]) • rootVectorE hgen ω l := by
  have h := (prod_map_alternatingWord_of_cartan_eq_neg_one hgen hij hji).1
  rw [prod_map_alternatingWord_two, AlgEquiv.mul_apply] at h
  simp only [rootVectorE_def, prefix_succ hgen hlr, prefix_succ hgen hkl, hr, h,
    ← map_mul, ← map_smul, ← map_add]
  apply congrArg ((ω.take k).map (braidOperator hgen)).prod
  rw [map_smul, braidOperator_e, braidImage_e_of_cartan_eq_neg_one hij (hgen _).sub_inv_ne_zero,
    neg_smul, smul_sub, smul_inv_smul₀ (hgen _).ne_zero, ← sub_eq_add_neg, sub_sub_cancel]

/-- The outer negative root vectors of an `i j i` block of type `A₂` straighten with
correction term `F_{β_l}`. -/
theorem rootVectorF_mul_rootVectorF_of_typeATwo :
    rootVectorF hgen ω r * rootVectorF hgen ω k =
      q ^ D.symmetrizer ω[k] • (rootVectorF hgen ω k * rootVectorF hgen ω r) +
        rootVectorF hgen ω l := by
  have h := (prod_map_alternatingWord_of_cartan_eq_neg_one hgen hij hji).2
  rw [prod_map_alternatingWord_two, AlgEquiv.mul_apply] at h
  simp only [rootVectorF_def, prefix_succ hgen hlr, prefix_succ hgen hkl, hr, h,
    ← map_mul, ← map_smul, ← map_add]
  apply congrArg ((ω.take k).map (braidOperator hgen)).prod
  have hne := D.ne_of_cartan_ne_two (i := ω[k]) (j := ω[l]) (by omega)
  rw [braidOperator_f_of_ne hgen hne, ← chevalleyInvolution_adStringE,
    ← braidOperator_e_of_ne hgen hne, braidOperator_e,
    braidImage_e_of_cartan_eq_neg_one hij (hgen _).sub_inv_ne_zero]
  simp only [hij, neg_neg, Int.toNat_one, pow_one, map_sub, map_mul, map_smul,
    chevalleyInvolution_e, neg_smul, smul_sub, smul_inv_smul₀ (hgen _).ne_zero]
  abel

/-- Straightening the divided powers of the outer positive root vectors of a type `A₂`
block. Each summand is ordered by position in the word. -/
theorem quantumDividedPower_rootVectorE_mul_quantumDividedPower_rootVectorE_of_typeATwo
    (m n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorE hgen ω r) m *
        quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorE hgen ω k) n =
      ∑ t ∈ range (min m n + 1),
        ((q ^ D.symmetrizer ω[k]) ^ ((m - t) * (n - t)) * (-q ^ D.symmetrizer ω[k]) ^ t) •
          (quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorE hgen ω k) (n - t) *
            quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorE hgen ω l) t *
            quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorE hgen ω r) (m - t)) := by
  have hne := D.ne_of_cartan_ne_two (i := ω[k]) (j := ω[l]) (by omega)
  have ha := rootVectorE_mul_rootVectorE_of_succ hgen hkl hne
  have hb := rootVectorE_mul_rootVectorE_of_succ hgen hlr (hr.symm ▸ hne.symm)
  rw [hij, zpow_neg_one] at ha
  rw [hr, hji, zpow_neg_one, ← D.symmetrizer_eq_of_cartan_eq (hij.trans hji.symm)
    (by omega)] at hb
  have h := rootVectorE_mul_rootVectorE_of_typeATwo hgen hkl hlr hr hij hji
  exact quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_smul h ha hb
    (quantumFactorial_ne_zero (hgen _) _)

/-- Straightening divided powers of the outer negative root vectors of a type `A₂` block. -/
theorem quantumDividedPower_rootVectorF_mul_quantumDividedPower_rootVectorF_of_typeATwo
    (m n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorF hgen ω r) m *
        quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorF hgen ω k) n =
      ∑ t ∈ range (min m n + 1),
        (q ^ D.symmetrizer ω[k]) ^ ((m - t) * (n - t)) •
          (quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorF hgen ω k) (n - t) *
            quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorF hgen ω l) t *
            quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorF hgen ω r) (m - t)) := by
  have hne := D.ne_of_cartan_ne_two (i := ω[k]) (j := ω[l]) (by omega)
  have ha := rootVectorF_mul_rootVectorF_of_succ hgen hkl hne
  have hb := rootVectorF_mul_rootVectorF_of_succ hgen hlr (hr.symm ▸ hne.symm)
  rw [hij, zpow_neg_one] at ha
  rw [hr, hji, zpow_neg_one, ← D.symmetrizer_eq_of_cartan_eq (hij.trans hji.symm)
    (by omega)] at hb
  have h := rootVectorF_mul_rootVectorF_of_typeATwo hgen hkl hlr hr hij hji
  simpa only [one_pow, mul_one] using
    quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul_add_smul
      (c := 1) (m := m) (n := n) (by rw [one_smul]; exact h) ha hb
      (quantumFactorial_ne_zero (hgen _) _)

end TypeATwo

end TauCeti.QuantizedEnvelopingAlgebra
