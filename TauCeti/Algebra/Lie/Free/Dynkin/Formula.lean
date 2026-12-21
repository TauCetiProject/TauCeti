/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Free.BCH
public import TauCeti.Algebra.Lie.Free.Dynkin.Basic
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Dynkin's formula for the universal BCH element

The BCH element of class at most `c` is the Lie polynomial obtained by expanding
the finite logarithm of `exp X * exp Y` into words, retaining word lengths at
most `c`, and replacing each word by its right-normed bracket divided by its
length. This gives Dynkin's formula at every cutoff, including cutoff zero.

In the free Lie algebra on two generators over `ℚ`,
`TauCeti.FreeLieAlgebra.coe_bchTerm_eq_sum_rightNormedBracket` gives the homogeneous term
of degree `n` by retaining exactly the words of length `n`. By
`TauCeti.FreeLieAlgebra.decompose_eq_bchTerm`, this term is the degree-`n` projection of
any representative of the BCH element at cutoff `n`.

The proof uses the Dynkin–Specht–Wever identity in
`TauCeti.Algebra.Lie.Free.Dynkin.Basic` to normalize bracketing on the Lie image.
For the classical formula, see E. B. Dynkin, *Calculation of the coefficients in the
Campbell–Hausdorff formula* (1947), and N. Bourbaki, *Lie Groups and Lie Algebras,
Chapters 1–3*, Springer (1989), Chapter II, §6.
-/

public section

namespace TauCeti.FreeLieAlgebra

open _root_.FreeLieAlgebra (of)
open _root_.UniversalEnvelopingAlgebra (ι)
open TauCeti.UniversalEnvelopingAlgebra
open Finset

-- The canonical inclusion takes Lie brackets to associative commutators.
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "F" => _root_.FreeLieAlgebra ℚ (Fin 2)
local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ F
local notation "J" => HopfIdeal.toIdeal (HopfIdeal.augmentation ℚ U)
local notation "π[" c "]" => Ideal.Quotient.mkₐ ℚ (J ^ (c + 1))
local notation "X" => ι ℚ (of ℚ (0 : Fin 2))
local notation "Y" => ι ℚ (of ℚ (1 : Fin 2))

private abbrev Block (c : ℕ) := {p : Fin (c + 1) × Fin (c + 1) // p ≠ (0, 0)}

private def blockWord (r s : ℕ) : List (Fin 2) :=
  List.replicate r 0 ++ List.replicate s 1

private noncomputable def blockCoeff (r s : ℕ) : ℚ :=
  ((r.factorial : ℚ) * s.factorial)⁻¹

private noncomputable def blockTerm {c : ℕ} (p : Fin (c + 1) × Fin (c + 1)) : U :=
  blockCoeff p.1 p.2 • (X ^ (p.1 : ℕ) * Y ^ (p.2 : ℕ))

private noncomputable def expProductSubOne (c : ℕ) : U :=
  ∑ p : Block c, blockTerm p.val

private theorem expProductSubOne_eq (c : ℕ) :
    expProductSubOne c = (∑ p : Fin (c + 1) × Fin (c + 1), blockTerm p) - 1 := by
  classical
  have hz : blockTerm ((0, 0) : Fin (c + 1) × Fin (c + 1)) = 1 := by
    simp [blockTerm, blockCoeff]
  rw [← hz, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  exact (Finset.sum_subtype _ (by simp) _).symm

private theorem mk_expProductSubOne (c : ℕ) :
    π[c] (expProductSubOne c) = IsNilpotent.exp (π[c] X) * IsNilpotent.exp (π[c] Y) - 1 := by
  have hι (x : F) : (π[c] (ι ℚ x)) ^ (c + 1) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.mk_pow_eq_zero_of_mem
      (HopfIdeal.mem_toIdeal.mpr (ι_mem_augmentation ℚ F x)) (c + 1)
  rw [expProductSubOne_eq, map_sub, map_one,
    IsNilpotent.exp_eq_sum (hι (of ℚ 0)), IsNilpotent.exp_eq_sum (hι (of ℚ 1)),
    Finset.sum_mul_sum, map_sum, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro s _
  simp only [blockTerm, blockCoeff, map_smul, map_mul, map_pow, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_inv_rev]

private theorem expProductSubOne_mem (c : ℕ) : expProductSubOne c ∈ J := by
  classical
  rw [expProductSubOne]
  apply Submodule.sum_mem
  intro p _
  rw [HopfIdeal.augmentation_toIdeal, RingHom.mem_ker]
  obtain hp | hp : p.val.1.val ≠ 0 ∨ p.val.2.val ≠ 0 := by
    by_contra! h
    exact p.property (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp [blockTerm, hp, counit_ι']
  · simp [blockTerm, hp, counit_ι']

private noncomputable def logExpansion (c : ℕ) : U :=
  ∑ j ∈ Icc 1 c, ((-1 : ℚ) ^ (j + 1) / j) • expProductSubOne c ^ j

private theorem mk_logExpansion (c : ℕ) :
    π[c] (logExpansion c) = lowerCentralQuotientι ℚ F c (bchElement c) := by
  have hp := Ideal.Quotient.mk_pow_eq_zero_of_mem (expProductSubOne_mem c) (c + 1)
  rw [← Ideal.Quotient.mkₐ_eq_mk ℚ, mk_expProductSubOne] at hp
  rw [lowerCentralQuotientι_bchElement, ← Ideal.Quotient.mkₐ_eq_mk ℚ,
    IsNilpotent.log_eq_sum hp, Nat.range_succ_eq_Icc_zero,
    sum_Icc_zero_eq_sum_Icc_one (by simp), logExpansion]
  simp only [map_sum, map_smul, map_pow, mk_expProductSubOne]

private theorem mk_truncatedDynkinBracketing_logExpansion (c : ℕ) :
    π[c] (truncatedDynkinBracketing (Fin 2) c (logExpansion c)) =
      lowerCentralQuotientι ℚ F c (bchElement c) := by
  obtain ⟨b, hb⟩ := LieSubmodule.Quotient.surjective_mk' (LieModule.lowerCentralSeries ℚ F F c)
    (bchElement c)
  have he : π[c] (logExpansion c) = π[c] (ι ℚ b) := by
    rw [mk_logExpansion, ← hb, LieSubmodule.Quotient.mk'_apply, lowerCentralQuotientι_mk,
      Ideal.Quotient.mkₐ_eq_mk]
  rw [truncatedDynkinBracketing_eq_of_mk_eq (Fin 2) c (by simpa only
    [Ideal.Quotient.mkₐ_eq_mk] using he)]
  exact (mk_truncatedDynkinBracketing_ι (Fin 2) c b).trans (he.symm.trans (mk_logExpansion c))

private def sequenceWord {c j : ℕ} (p : Fin j → Block c) : List (Fin 2) :=
  (List.ofFn fun i => blockWord (p i).val.1 (p i).val.2).flatten

private theorem prod_blockTerm {c j : ℕ} (p : Fin j → Block c) :
    (List.ofFn fun i => blockTerm (p i).val).prod =
      (∏ i, blockCoeff (p i).val.1 (p i).val.2) •
        ((sequenceWord p).map (ι ℚ ∘ of ℚ)).prod := by
  let f (i : Fin j) := blockCoeff (p i).val.1 (p i).val.2
  let g (i : Fin j) : U := X ^ ((p i).val.1 : ℕ) * Y ^ ((p i).val.2 : ℕ)
  have he (i : Fin j) : blockTerm (p i).val = algebraMap ℚ U (f i) * g i := by
    rw [blockTerm, Algebra.smul_def]
  have hw : ((sequenceWord p).map (ι ℚ ∘ of ℚ)).prod = (List.ofFn g).prod := by
    simp only [sequenceWord, blockWord, List.map_flatten, List.map_ofFn, Function.comp_def,
      List.prod_flatten, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      g]
  simp only [he, hw, Algebra.smul_def, ← List.prod_ofFn, List.ofFn_eq_map]
  rw [List.prod_map_mul_of_pairwise_commute (List.pairwise_of_forall fun i j =>
    (Algebra.commutes (f j) (g i)).symm)]
  congr 1
  simpa only [List.map_map, Function.comp_def, f] using
    (map_list_prod (algebraMap ℚ U) ((List.finRange j).map f)).symm

private theorem truncatedDynkinBracketing_word (c : ℕ) (w : List (Fin 2)) :
    truncatedDynkinBracketing (Fin 2) c (w.map (ι ℚ ∘ of ℚ)).prod =
      if w.length ≤ c then (w.length : ℚ)⁻¹ •
        ι ℚ (rightNormedBracket (of ℚ) (w.getLastD 0) w.dropLast) else 0 := by
  cases w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s =>
    rw [List.getLastD_concat, List.dropLast_concat, ← List.concat_eq_append,
      List.map_concat, List.prod_concat, List.length_concat, Function.comp_apply]
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      truncatedDynkinBracketing_list_prod_mul_ι_of (R := ℚ) (Fin 2) c s w

/-- Dynkin's formula for the universal BCH element at cutoff `c`.
Each sequence of `j` nonempty blocks spells the word `X^r₁ Y^s₁ ⋯ X^rⱼ Y^sⱼ`.
A word of length `d ≤ c` contributes its right-normed bracket with weight
`(-1)^(j + 1) / (j * d * ∏ i, (rᵢ! * sᵢ!))`. -/
theorem bchElement_eq_sum_rightNormedBracket (c : ℕ) :
    bchElement c = LieSubmodule.Quotient.mk
      (∑ j ∈ Icc 1 c, ((-1 : ℚ) ^ (j + 1) / j) •
        ∑ p : Fin j → {q : Fin (c + 1) × Fin (c + 1) // q ≠ (0, 0)},
          let w := (List.ofFn fun i => List.replicate (p i).val.1 (0 : Fin 2) ++
            List.replicate (p i).val.2 (1 : Fin 2)).flatten
          if w.length ≤ c then
            ((∏ i, (((p i).val.1.val.factorial : ℚ) * (p i).val.2.val.factorial)⁻¹) *
              (w.length : ℚ)⁻¹) • rightNormedBracket (of ℚ) (w.getLastD 0) w.dropLast else 0) := by
  apply lowerCentralQuotientι_injective ℚ (Fin 2) (ι_injective ℚ F) c
  rw [← mk_truncatedDynkinBracketing_logExpansion, lowerCentralQuotientι_mk,
    ← Ideal.Quotient.mkₐ_eq_mk ℚ]
  congr 1
  simp only [logExpansion, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [expProductSubOne, sum_pow_eq_sum_prod_ofFn, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [prod_blockTerm, map_smul, truncatedDynkinBracketing_word, smul_ite_zero, smul_smul]
  unfold sequenceWord blockWord blockCoeff
  simp only [apply_ite (ι ℚ), map_smul, map_zero]

private theorem ite_smul_rightNormedBracket_mem_homogeneousSubmodule
    {S : Type*} {d : S} (c : ℕ) (a : ℚ) (w : List S) :
    (if w.length ≤ c then
      (a * (w.length : ℚ)⁻¹) • rightNormedBracket (of ℚ) (w.getLastD d) w.dropLast else 0) ∈
        homogeneousSubmodule ℚ S w.length := by
  refine ite_mem.mpr ⟨fun _ => ?_, fun _ => zero_mem _⟩
  cases w with
  | nil => simp
  | cons i w =>
    apply Submodule.smul_mem
    simpa only [List.map_const', List.sum_replicate_nat, Nat.mul_one, List.length_cons,
      List.length_dropLast_cons] using
      rightNormedBracket_mem_of_bracket_mem (of ℚ) (homogeneousSubmodule ℚ S)
        (fun hx hy => by simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hx hy)
        (wt := fun _ => 1) (of_mem_homogeneousSubmodule_one ℚ)
        ((i :: w).getLastD d) (i :: w).dropLast

/-- Dynkin's formula for the degree-`n` term of the formal Baker–Campbell–Hausdorff series.
For `1 ≤ j ≤ n`, each sequence of `j` nonempty blocks `X^rᵢ Y^sᵢ` of total length `n` contributes
the right-normed bracket of the word with weight `(-1)^(j + 1) / (j * n * ∏ i, (rᵢ! * sᵢ!))`.
The sum is empty at `n = 0`. -/
theorem coe_bchTerm_eq_sum_rightNormedBracket (n : ℕ) :
    (bchTerm n : F) =
      ∑ j ∈ Icc 1 n, ((-1 : ℚ) ^ (j + 1) / j) •
        ∑ p : Fin j → {q : Fin (n + 1) × Fin (n + 1) // q ≠ (0, 0)},
          let +zeta w := (List.ofFn fun i => List.replicate (p i).val.1 (0 : Fin 2) ++
            List.replicate (p i).val.2 (1 : Fin 2)).flatten
          if w.length = n then
            ((∏ i, (((p i).val.1.val.factorial : ℚ) * (p i).val.2.val.factorial)⁻¹) *
              (w.length : ℚ)⁻¹) • rightNormedBracket (of ℚ) (w.getLastD 0) w.dropLast else 0 := by
  rw [← decompose_eq_bchTerm (bchElement_eq_sum_rightNormedBracket n).symm le_rfl,
    ← homogeneousProj_apply]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    coe_homogeneousProj_apply_of_mem _ (ite_smul_rightNormedBracket_mem_homogeneousSubmodule n _ _),
    ← ite_and, and_iff_left_of_imp Eq.le]

end TauCeti.FreeLieAlgebra
