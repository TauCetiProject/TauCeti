/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RootVector
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RankTwo
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Relation
import TauCeti.QuantumGroups.QuantumInteger.Straightening
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Straightening root vectors

On every interval of pairwise distinct letters the root vectors q-commute, with exponent the
negative pairing of their degrees. There is no bound on the length of this interval.
For consecutive distinct letters `i j` the reversed product is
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
  exact quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul u v
    (rootVectorE_mul_rootVectorE_of_succ hgen hkl hne) m n

/-- Straightening divided powers of adjacent negative root vectors. The parameters of
the two divided powers may be chosen independently. -/
theorem quantumDividedPower_rootVectorF_mul_quantumDividedPower_rootVectorF_of_succ
    (hkl : l.val = k.val + 1) (hne : ω[k] ≠ ω[l]) (u v : K) (m n : ℕ) :
    quantumDividedPower u (rootVectorF hgen ω l) m *
        quantumDividedPower v (rootVectorF hgen ω k) n =
      ((q ^ D.symmetrizer ω[k]) ^ D.cartan ω[k] ω[l]) ^ (m * n) •
        (quantumDividedPower v (rootVectorF hgen ω k) n *
          quantumDividedPower u (rootVectorF hgen ω l) m) := by
  exact quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul u v
    (rootVectorF_mul_rootVectorF_of_succ hgen hkl hne) m n

section Nodup

-- Peel the braid word from the right. The new letter introduces only strings in two
-- generators, both of which still have distinct letters after the shorter prefix.
private theorem commute_of_nodup {i j : ι} {w : List ι} (hw : (i :: (w ++ [j])).Nodup) :
    Commute (f D q i) ((w.map (braidOperator hgen)).prod (e D q j)) ∧
    Commute (e D q i) ((w.map (braidOperator hgen)).prod (f D q j)) := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
    have hij : i ≠ j := by simpa using hw
    simpa using And.intro (commute_e_f D q hij.symm).symm (commute_e_f D q hij)
  | append_singleton w a ih =>
    have haj : a ≠ j := fun h => hw.of_cons.disjoint (List.mem_append_right w
      (List.mem_singleton_self a)) (List.mem_singleton.mpr h)
    obtain ⟨haE, haF⟩ := ih (j := a) (hw.sublist
      ((List.sublist_append_left (w ++ [a]) [j]).cons_cons i))
    obtain ⟨hjE, hjF⟩ := ih (j := j) (hw.sublist
      (((List.sublist_append_left w [a]).append_right [j]).cons_cons i))
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      AlgEquiv.mul_apply, braidOperator_e_of_ne hgen haj, braidOperator_f_of_ne hgen haj,
      adStringE_def, adStringF_def, map_smul, map_qCommString]
    exact ⟨haE.qCommString_right hjE _ _ _, (haF.qCommString_right hjF _ _ _).smul_right _⟩

variable (hkl : k.val < l.val) (hd : ((ω.take (l.val + 1)).drop k.val).Nodup)

include hkl hd

-- Transport the two commutations through the prefix ending at k. Its last braid
-- operator turns the opposite generator into a torus multiple of the first vector.
private theorem commute_of_nodup_interval :
    Commute (((ω.take k).map (braidOperator hgen)).prod (simpleKInv D q ω[k]) *
      rootVectorE hgen ω k) (rootVectorE hgen ω l) ∧
    Commute (rootVectorF hgen ω k * ((ω.take k).map (braidOperator hgen)).prod
      (simpleK D q ω[k])) (rootVectorF hgen ω l) := by
  let w := (ω.take l).drop (k.val + 1)
  have hk : k.val < (ω.take l).length := by simp; omega
  have hw : (ω[k] :: (w ++ [ω[l]])).Nodup := by
    rw [List.take_succ_eq_append_getElem l.isLt, List.drop_append_of_le_length hk.le,
      List.drop_eq_getElem_cons hk, List.getElem_take, List.cons_append] at hd
    exact hd
  have heq : ω.take l = (ω.take k) ++ ω[k] :: w := by
    simpa only [List.take_take, min_eq_left hkl.le, List.drop_eq_getElem_cons hk,
      List.getElem_take, Fin.getElem_fin] using (List.take_append_drop k.val (ω.take l)).symm
  obtain ⟨he, hf⟩ := commute_of_nodup hgen hw
  let P := ((ω.take k).map (braidOperator hgen)).prod
  simpa only [P, rootVectorE_def, rootVectorF_def, heq, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, AlgEquiv.mul_apply, braidOperator_f_self,
    braidOperator_e_self, map_neg, map_mul, neg_neg] using
    And.intro ((he.map (braidOperator hgen ω[k])).neg_left.map P)
      ((hf.map (braidOperator hgen ω[k])).neg_left.map P)

/-- The positive root vectors at the ends of an interval of distinct letters
q-commute with exponent `-(β_k, β_l)`. -/
theorem rootVectorE_mul_rootVectorE_of_nodup :
    rootVectorE hgen ω l * rootVectorE hgen ω k =
      q ^ (-D.pairing ((D.rootSeq ω)[l]'(by simp))
        (((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k]))) •
        (rootVectorE hgen ω k * rootVectorE hgen ω l) := by
  have h := (commute_of_nodup_interval hgen hkl hd).1.eq
  rw [simpleKInv_def, list_prod_map_k (braidOperator_generator hgen), map_neg] at h
  let y := ((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k])
  have ht := k_mul_of_mem_gradedPiece (-y) (rootVectorE_mem_gradedPiece_rootSeqDegree hgen ω l)
  rw [D.linearCombination_root_rootSeqDegree, map_neg] at ht
  apply (isUnit_k D q (-y)).mul_left_cancel
  rw [← mul_assoc, ht, smul_mul_assoc, mul_assoc, ← h]
  simp only [y, Fin.getElem_fin, mul_assoc, mul_smul_comm]

/-- Divided powers of the positive root vectors on an interval of distinct letters
straighten without lower terms. -/
theorem quantumDividedPower_rootVectorE_mul_quantumDividedPower_rootVectorE_of_nodup
    (u v : K) (m n : ℕ) :
    quantumDividedPower u (rootVectorE hgen ω l) m *
        quantumDividedPower v (rootVectorE hgen ω k) n =
      (q ^ (-D.pairing ((D.rootSeq ω)[l]'(by simp))
        (((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k])))) ^ (m * n) •
        (quantumDividedPower v (rootVectorE hgen ω k) n *
          quantumDividedPower u (rootVectorE hgen ω l) m) :=
  quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul u v
    (rootVectorE_mul_rootVectorE_of_nodup hgen hkl hd) m n

/-- The negative root vectors at the ends of an interval of distinct letters
q-commute with exponent `-(β_k, β_l)`. -/
theorem rootVectorF_mul_rootVectorF_of_nodup :
    rootVectorF hgen ω l * rootVectorF hgen ω k =
      q ^ (-D.pairing ((D.rootSeq ω)[l]'(by simp))
        (((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k]))) •
        (rootVectorF hgen ω k * rootVectorF hgen ω l) := by
  have h := (commute_of_nodup_interval hgen hkl hd).2.eq
  rw [simpleK_def, list_prod_map_k (braidOperator_generator hgen)] at h
  let y := ((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k])
  have ht := k_mul_rootVectorF_mul_k_neg hgen ω l y
  rw [← mul_smul_comm, ← ht, ← mul_assoc, ← mul_assoc, h]
  simp only [y, mul_assoc, k_mul_k_neg, mul_one]

/-- Divided powers of the negative root vectors on an interval of distinct letters
straighten without lower terms. -/
theorem quantumDividedPower_rootVectorF_mul_quantumDividedPower_rootVectorF_of_nodup
    (u v : K) (m n : ℕ) :
    quantumDividedPower u (rootVectorF hgen ω l) m *
        quantumDividedPower v (rootVectorF hgen ω k) n =
      (q ^ (-D.pairing ((D.rootSeq ω)[l]'(by simp))
        (((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k])))) ^ (m * n) •
        (quantumDividedPower v (rootVectorF hgen ω k) n *
          quantumDividedPower u (rootVectorF hgen ω l) m) :=
  quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul u v
    (rootVectorF_mul_rootVectorF_of_nodup hgen hkl hd) m n

end Nodup

section TypeATwo

variable (hkl : l.val = k.val + 1) (hlr : r.val = l.val + 1) (hr : ω[r] = ω[k])
  (hij : D.cartan ω[k] ω[l] = -1) (hji : D.cartan ω[l] ω[k] = -1)

include hkl hlr hr hij hji

/-- The outer positive root vectors of an `i j i` block of type `A₂` straighten with
correction term `-qᵢ E_{β_{l+1}}`. -/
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
correction term `F_{β_{l+1}}`. -/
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
