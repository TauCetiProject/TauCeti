/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator

/-!
# Lusztig's braid operators and the Chevalley involution

Let `ω` be the Chevalley involution of `U = QuantizedEnvelopingAlgebra D q`, which exchanges `Eₗ`
and `Fₗ` and inverts `K_y`. Lusztig's braid operator `Tᵢ` commutes with `ω` up to a scalar on every
graded piece: if `u` has degree `β` in the root lattice, then
`Tᵢ (ω u) = (-qᵢ)^(-⟨β, hᵢ⟩) ω (Tᵢ u)`.

So a statement about the images of the `Eₗ` under a word in the braid operators gives the same
statement about the images of the `Fₗ`.

## Main results

* `braidOperator_chevalleyInvolution`, `braidOperator_symm_chevalleyInvolution`: the formula for
  `Tᵢ` and for `Tᵢ⁻¹`, with the same scalar.
* `list_prod_map_braidOperator_mem_gradedPiece`: a word in the braid operators sends a graded piece
  into a graded piece.
* `exists_list_prod_map_braidOperator_chevalleyInvolution`: a word in the braid operators commutes
  with `ω` up to a nonzero scalar on every graded piece.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {c : ι →₀ ℤ} {u : QuantizedEnvelopingAlgebra D q}

/-- `Tᵢ(Fₗ) = (-qᵢ)^(-aᵢₗ) ω(Tᵢ(Eₗ))`. -/
private theorem braidOperator_f_eq_zpow_smul (i l : ι) :
    braidOperator hgen i (f D q l) = (-q ^ D.symmetrizer i) ^ (-D.cartan i l) •
      chevalleyInvolution D q (braidOperator hgen i (e D q l)) := by
  rw [braidOperator_f, braidOperator_e, braidImage_f_eq_smul_chevalleyInvolution (hgen i).ne_zero]
  congr 1
  split_ifs with h
  · subst h
    rw [D.cartan_apply_self, Even.neg_zpow (by decide)]
  · rw [← zpow_natCast, Int.toNat_of_nonneg (by have := D.cartan_nonpos (Ne.symm h); omega)]

/-- **`Tᵢ` and the Chevalley involution**: `Tᵢ (ω u) = (-qᵢ)^(-⟨β, hᵢ⟩) ω (Tᵢ u)` for `u` of degree
`β`. -/
theorem braidOperator_chevalleyInvolution (i : ι) (hu : u ∈ gradedPiece D q c) :
    braidOperator hgen i (chevalleyInvolution D q u) =
      (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) c) •
        chevalleyInvolution D q (braidOperator hgen i u) := by
  have ht : -q ^ D.symmetrizer i ≠ 0 := neg_ne_zero.mpr (hgen i).ne_zero
  induction hu using gradedPiece_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, smul_add]
  | smul r x _ hx => simp only [map_smul, hx]; rw [smul_comm]
  | word l hl =>
    rw [← hl]
    clear hl
    induction l with
    | nil => simp
    | cons g l ih =>
      have hg : braidOperator hgen i (chevalleyInvolution D q (generator D q g)) =
          (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) (generatorDegree g)) •
            chevalleyInvolution D q (braidOperator hgen i (generator D q g)) := by
        rcases g with j | j | y
        · rw [generator_e, chevalleyInvolution_e, braidOperator_f_eq_zpow_smul]
          simp
        · rw [generator_f, chevalleyInvolution_f, braidOperator_f_eq_zpow_smul, map_smul,
            chevalleyInvolution_chevalleyInvolution, smul_smul, ← zpow_add₀ ht]
          simp
        · rw [generator_k, chevalleyInvolution_k, braidOperator_k, braidOperator_k,
            chevalleyInvolution_k, map_neg]
          simp
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, map_mul, map_mul, map_mul,
        map_mul, hg, ih, smul_mul_smul_comm, ← zpow_add₀ ht, map_add, neg_add]

/-- `Tᵢ⁻¹ (ω u) = (-qᵢ)^(-⟨β, hᵢ⟩) ω (Tᵢ⁻¹ u)` for `u` of degree `β`. -/
theorem braidOperator_symm_chevalleyInvolution (i : ι) (hu : u ∈ gradedPiece D q c) :
    (braidOperator hgen i).symm (chevalleyInvolution D q u) =
      (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) c) •
        chevalleyInvolution D q ((braidOperator hgen i).symm u) := by
  have ht : -q ^ D.symmetrizer i ≠ 0 := neg_ne_zero.mpr (hgen i).ne_zero
  have h := braidOperator_chevalleyInvolution hgen i (braidOperator_symm_mem_gradedPiece hgen i hu)
  have hc : Finsupp.linearCombination ℤ (D.cartan i) (D.rootLatticeReflection i c) =
      -Finsupp.linearCombination ℤ (D.cartan i) c := by
    rw [D.rootLatticeReflection_apply, map_sub, map_smul, Finsupp.linearCombination_single,
      one_smul, D.cartan_apply_self, smul_eq_mul]
    ring
  rw [AlgEquiv.symm_apply_eq, map_smul, h, AlgEquiv.apply_symm_apply, hc, smul_smul,
    ← zpow_add₀ ht]
  simp

/-- A word in the braid operators sends a graded piece into the graded piece of the reflected
degree. -/
theorem list_prod_map_braidOperator_mem_gradedPiece (w : List ι) (hu : u ∈ gradedPiece D q c) :
    (w.map (braidOperator hgen)).prod u ∈
      gradedPiece D q ((w.map D.rootLatticeReflection).prod c) := by
  induction w with
  | nil => simpa using hu
  | cons i w ih => exact braidOperator_mem_gradedPiece hgen i ih

/-- A word in the braid operators commutes with the Chevalley involution up to a nonzero scalar on
every graded piece. -/
theorem exists_list_prod_map_braidOperator_chevalleyInvolution (w : List ι)
    (hu : u ∈ gradedPiece D q c) :
    ∃ a : K, a ≠ 0 ∧ (w.map (braidOperator hgen)).prod (chevalleyInvolution D q u) =
      a • chevalleyInvolution D q ((w.map (braidOperator hgen)).prod u) := by
  induction w with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons i w ih =>
    obtain ⟨a, ha, h⟩ := ih
    have hi := braidOperator_chevalleyInvolution hgen i
      (list_prod_map_braidOperator_mem_gradedPiece hgen w hu)
    refine ⟨a * (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i)
      ((w.map D.rootLatticeReflection).prod c)),
      mul_ne_zero ha (zpow_ne_zero _ (neg_ne_zero.mpr (hgen i).ne_zero)), ?_⟩
    rw [List.map_cons, List.prod_cons, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, map_smul, hi,
      smul_smul]

end TauCeti.QuantizedEnvelopingAlgebra
