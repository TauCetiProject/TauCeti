/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Frame.Basic
public import TauCeti.Algebra.Jordan.Peirce
public import TauCeti.Algebra.Jordan.Quadratic
public import TauCeti.Algebra.Jordan.Spectral.Basic
public import TauCeti.Algebra.Jordan.TraceForm
import Mathlib.Tactic.Module
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Algebra.Jordan.Primitive
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Peirce decomposition of a complete system of idempotents

Given a complete system `c : ι → J` of nonzero pairwise orthogonal idempotents in a unital
commutative Jordan algebra over a commutative ring `R` with `2` invertible, the left multiplication
operators `L_(c i)` commute and sum to the identity, and `J` decomposes as an internal direct sum
over unordered pairs `s : Sym2 ι` of the Peirce blocks `TauCeti.Jordan.peirceBlock R c s`:

* `peirceBlock R c s(i, i) = peirceSpace R (c i) 1`,
* `peirceBlock R c s(i, j) = peirceSpace R (c i) ⅟2 ⊓ peirceSpace R (c j) ⅟2` for `i ≠ j`.

The projection onto `s(i, i)` is `peirceOne R (c i)` and the projection onto `s(i, j)` for `i ≠ j`
is `peirceHalf R (c i) ∘ₗ peirceHalf R (c j) = 4 • (L_(c i) ∘ₗ L_(c j))`.

The block projections determine an element (`ext_peirceBlockProj`). Scaling each block scales
its projection by the same scalar (`peirceBlockProj_apply_of_forall_mem`). This gives the
composition law `quadratic_sum_smul_comp` for two combinations of the same complete system.

We establish the complete Faraut-Koranyi multiplication table for these blocks, the action of
`L_x` and `2 L_x² - L_(x²)` for `x = ∑ i, a i • c i`, orthogonality of distinct blocks for every
associative bilinear form, and the identification of the Peirce spaces of any partial sum
`∑ i ∈ S, c i`.

For a Jordan frame of a finite-dimensional formally real algebra over a real closed field, the
product of two elements of an off-diagonal block is a combination of the two frame members, with
coefficients given by the trace form (`TauCeti.Jordan.mul_eq_smul_add_smul_of_mem_peirceBlock`).

The block decomposition and block multiplication rules are adapted from Bryan Ehrlich's
`euclidean-jordan` (`EuclideanJordan/Block.lean`, `FramePeirce.lean`, `FramePeirceMul.lean`).

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Theorem IV.2.1.
-/

public section

noncomputable section

namespace TauCeti.Jordan

/-! ## Peirce blocks of a complete system -/

section Blocks

variable {ι R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]

section Defs

variable [Invertible (2 : R)]

private def peirceBlockRaw (R : Type*) [CommRing R] [Invertible (2 : R)]
    {ι J : Type*} [NonAssocCommRing J] [Module R J] [SMulCommClass R J J] [DecidableEq ι]
    (c : ι → J) (i j : ι) : Submodule R J :=
  if i = j then peirceSpace R (c i) 1
  else peirceSpace R (c i) ⅟(2 : R) ⊓ peirceSpace R (c j) ⅟(2 : R)

private theorem peirceBlockRaw_comm [DecidableEq ι] (c : ι → J) (i j : ι) :
    peirceBlockRaw R c i j = peirceBlockRaw R c j i := by
  unfold peirceBlockRaw
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h, inf_comm]

variable (R) in
/-- The Peirce block `J_s` indexed by an unordered pair `s : Sym2 ι`. -/
def peirceBlock [DecidableEq ι] (c : ι → J) : Sym2 ι → Submodule R J :=
  Sym2.lift ⟨peirceBlockRaw R c, peirceBlockRaw_comm c⟩

private theorem peirceBlock_mk [DecidableEq ι] (c : ι → J) (i j : ι) :
    peirceBlock R c s(i, j) = peirceBlockRaw R c i j := by rfl

@[simp]
theorem peirceBlock_diag [DecidableEq ι] (c : ι → J) (i : ι) :
    peirceBlock R c s(i, i) = peirceSpace R (c i) 1 := by
  simp [peirceBlock_mk, peirceBlockRaw]

theorem peirceBlock_offDiag [DecidableEq ι] (c : ι → J) {i j : ι} (hij : i ≠ j) :
    peirceBlock R c s(i, j) = peirceSpace R (c i) ⅟(2 : R) ⊓ peirceSpace R (c j) ⅟(2 : R) := by
  simp [peirceBlock_mk, peirceBlockRaw, hij]

theorem mem_peirceBlock_diag [DecidableEq ι] {c : ι → J} {i : ι} {x : J} :
    x ∈ peirceBlock R c s(i, i) ↔ c i * x = x := by
  rw [peirceBlock_diag]
  simp

theorem mem_peirceBlock_offDiag [DecidableEq ι] {c : ι → J} {i j : ι} (hij : i ≠ j) {x : J} :
    x ∈ peirceBlock R c s(i, j) ↔ c i * x = ⅟(2 : R) • x ∧ c j * x = ⅟(2 : R) • x := by
  simp [peirceBlock_offDiag c hij]

end Defs

variable (R) in
/-- The Peirce block projection onto `J_ij`: `peirceOne R (c i)` on the diagonal and
`4 • (L_(c i) ∘ₗ L_(c j))` off the diagonal. -/
def peirceBlockProj [DecidableEq ι] (c : ι → J) (i j : ι) : Module.End R J :=
  if i = j then peirceOne R (c i)
  else (4 : R) • (LinearMap.mulLeft R (c i) ∘ₗ LinearMap.mulLeft R (c j))

@[simp]
theorem peirceBlockProj_diag [DecidableEq ι] (c : ι → J) (i : ι) :
    peirceBlockProj R c i i = peirceOne R (c i) := by
  simp [peirceBlockProj]

theorem peirceBlockProj_offDiag [DecidableEq ι] (c : ι → J) {i j : ι} (hij : i ≠ j) :
    peirceBlockProj R c i j =
      (4 : R) • (LinearMap.mulLeft R (c i) ∘ₗ LinearMap.mulLeft R (c j)) := by
  simp [peirceBlockProj, hij]

section Complete

variable [Fintype ι] [Invertible (2 : R)] [IsCommJordan J] {c : ι → J}

/-- For a complete system `c`, the multiplication operators `L_(c i)` pairwise commute. -/
theorem commute_mulLeft_of_isCompleteSystem (hc : IsCompleteSystem c) (i j : ι) :
    Commute (LinearMap.mulLeft R (c i)) (LinearMap.mulLeft R (c j)) := by
  by_cases h : i = j
  · subst h; exact Commute.refl _
  · exact commute_mulLeft_of_orthogonal (hc.isIdempotentElem i) (hc.orthogonal h)

/-- For a complete system `c`, the block projection `peirceBlockProj R c i j` is symmetric in
`i` and `j`. -/
theorem peirceBlockProj_comm [DecidableEq ι] (hc : IsCompleteSystem c) (i j : ι) :
    peirceBlockProj R c i j = peirceBlockProj R c j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [peirceBlockProj_offDiag c hij, peirceBlockProj_offDiag c (Ne.symm hij)]
    congr 1
    exact (commute_mulLeft_of_isCompleteSystem (R := R) hc i j).eq

omit [IsCommJordan J] in
private theorem mem_peirceSpace_one_add_of_mem_peirceBlock_offDiag [DecidableEq ι]
    (hc : IsCompleteSystem c) {i j : ι} (hij : i ≠ j) {x : J}
    (hx : x ∈ peirceBlock R c s(i, j)) :
    (c i + c j) * (c i + c j) = c i + c j ∧ x ∈ peirceSpace R (c i + c j) 1 := by
  obtain ⟨hi, hj⟩ := (mem_peirceBlock_offDiag hij).mp hx
  refine ⟨by simpa [Finset.sum_pair hij] using (hc.isIdempotentElem_sum {i, j}).eq,
    mem_peirceSpace.mpr ?_⟩
  rw [add_mul, hi, hj, ← add_smul, invOf_two_add_invOf_two]

/-- Every element annihilated by both `c i` and `c j` annihilates `peirceBlock R c s(i, j)`. -/
theorem mul_eq_zero_of_mem_peirceBlock_of_mul_eq_zero [DecidableEq ι] (hc : IsCompleteSystem c)
    {i j : ι} {x y : J} (hx : x ∈ peirceBlock R c s(i, j))
    (hi : c i * y = 0) (hj : c j * y = 0) : x * y = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [peirceBlock_diag] at hx
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
      (hc.isIdempotentElem i).eq hx (mem_peirceSpace.mpr (by simpa using hi))
  · obtain ⟨hq, hqx⟩ := mem_peirceSpace_one_add_of_mem_peirceBlock_offDiag hc hij hx
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R) hq hqx
      (mem_peirceSpace.mpr (by rw [add_mul, hi, hj, add_zero, zero_smul]))

/-- Every member of `c` outside `{i, j}` annihilates `peirceBlock R c s(i, j)`. -/
theorem mul_eq_zero_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    c k * x = 0 := by
  rw [mul_comm]
  exact mul_eq_zero_of_mem_peirceBlock_of_mul_eq_zero hc hx
    (hc.orthogonal hki.symm) (hc.orthogonal hkj.symm)

/-- Unified eigenvalue formula: on `peirceBlock R c s(i, j)`, left multiplication by `c k` acts by
the scalar `(if k = i then ⅟2 else 0) + (if k = j then ⅟2 else 0)`. -/
theorem mul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    {i j : ι} (k : ι) {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    c k * x = ((if k = i then ⅟(2 : R) else 0) + (if k = j then ⅟(2 : R) else 0)) • x := by
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij
      simp [invOf_two_add_invOf_two, (mem_peirceBlock_diag (R := R)).mp hx]
    · simp [hij, ((mem_peirceBlock_offDiag hij).mp hx).left]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki, ((mem_peirceBlock_offDiag (Ne.symm hki)).mp hx).right]
    · simp [hki, hkj, mul_eq_zero_of_mem_peirceBlock hc hki hkj hx]

/-- On `peirceBlock R c s(i, j)`, left multiplication by `x = ∑ k, a k • c k` acts as
multiplication by `(a i + a j) * ⅟2`. -/
theorem sum_smul_mul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    (a : ι → R) {i j : ι} {y : J} (hy : y ∈ peirceBlock R c s(i, j)) :
    (∑ k, a k • c k) * y = ((a i + a j) * ⅟(2 : R)) • y := by
  rw [Finset.sum_mul]
  have hterm (k : ι) : (a k • c k) * y =
      ((if k = i then a k * ⅟(2 : R) else 0) + (if k = j then a k * ⅟(2 : R) else 0)) • y := by
    rw [mul_comm (a k • c k) y, mul_smul_comm, mul_comm y (c k), mul_of_mem_peirceBlock hc k hy,
      smul_smul, mul_add]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_mul]

/-- On `peirceBlock R c s(i, j)`, the quadratic representation of `∑ k, a k • c k`
acts as multiplication by `a i * a j`. -/
theorem quadratic_sum_smul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    (a : ι → R) {i j : ι} {y : J} (hy : y ∈ peirceBlock R c s(i, j)) :
    quadratic R (∑ k, a k • c k) y = (a i * a j) • y := by
  rw [quadratic_apply]
  set x := ∑ k, a k • c k
  have hsq : x * x = ∑ k, (a k * a k) • c k := by
    have : IsScalarTower R J J := IsScalarTower.of_commMagma R J
    exact hc.sum_smul_mul_sum_smul a a
  have hxy : x * y = ((a i + a j) * ⅟(2 : R)) • y := sum_smul_mul_of_mem_peirceBlock hc a hy
  have hxxy : x * (x * y) = (((a i + a j) * ⅟(2 : R)) * ((a i + a j) * ⅟(2 : R))) • y := by
    rw [hxy, mul_smul_comm, hxy, smul_smul]
  have hsqy : (x * x) * y = ((a i * a i + a j * a j) * ⅟(2 : R)) • y := by
    rw [hsq]
    exact sum_smul_mul_of_mem_peirceBlock hc (fun k ↦ a k * a k) hy
  rw [hxxy, hsqy, smul_smul, ← sub_smul]
  congr 1
  have ht : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  calc (2 : R) * ((a i + a j) * ⅟(2 : R) * ((a i + a j) * ⅟(2 : R))) -
        (a i * a i + a j * a j) * ⅟(2 : R)
      = ((2 * ⅟(2 : R)) * (a i + a j) ^ 2 - (a i * a i + a j * a j)) * ⅟(2 : R) := by ring
    _ = ((a i + a j) ^ 2 - (a i * a i + a j * a j)) * ⅟(2 : R) := by rw [ht, one_mul]
    _ = (a i * a j) * (2 * ⅟(2 : R)) := by ring
    _ = a i * a j := by rw [ht, mul_one]

/-! ## Internal direct sum decomposition -/

/-- The block projection `peirceBlockProj R c i j` acts as the identity on
`peirceBlock R c s(i, j)`. -/
theorem peirceBlockProj_apply_of_mem [DecidableEq ι] (hc : IsCompleteSystem c) {i j : ι} {x : J}
    (hx : x ∈ peirceBlock R c s(i, j)) : peirceBlockProj R c i j x = x := by
  by_cases hij : i = j
  · subst hij
    rw [peirceBlock_diag] at hx
    rw [peirceBlockProj_diag]
    exact peirceOne_of_mem_peirceSpace_one hx
  · rw [peirceBlockProj_offDiag c hij]
    rw [← peirceHalf_comp_peirceHalf_eq_four_smul (R := R) (hc.isIdempotentElem i)
      (hc.isIdempotentElem j) (hc.orthogonal hij)]
    obtain ⟨hi, hj⟩ := (mem_peirceBlock_offDiag hij).mp hx
    rw [LinearMap.comp_apply, peirceHalf_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr hj),
      peirceHalf_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr hi)]

/-- The block projection `peirceBlockProj R c a b` annihilates every other block
`s(i, j) ≠ s(a, b)`. -/
theorem peirceBlockProj_apply_of_ne [DecidableEq ι] (hc : IsCompleteSystem c)
    {a b i j : ι} (hne : s(i, j) ≠ s(a, b)) {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    peirceBlockProj R c a b x = 0 := by
  by_cases hab : a = b
  · subst hab
    rw [peirceBlockProj_diag]
    have h := mul_of_mem_peirceBlock hc a hx
    by_cases hai : a = i
    · subst hai
      have haj : a ≠ j := fun h' ↦ hne (by subst h'; rfl)
      simp only [ite_true, haj, ite_false, add_zero] at h
      exact peirceOne_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr h)
    · by_cases haj : a = j
      · subst haj
        simp only [hai, ite_true, ite_false, zero_add] at h
        exact peirceOne_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr h)
      · simp only [hai, haj, ite_false, add_zero, zero_smul] at h
        exact peirceOne_of_mem_peirceSpace_zero (mem_peirceSpace.mpr (by simpa using h))
  · rw [peirceBlockProj_offDiag c hab, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
    have hnot : (a ≠ i ∧ a ≠ j) ∨ (b ≠ i ∧ b ≠ j) := by
      by_contra h
      push Not at h
      by_cases hai : a = i
      · by_cases hbi : b = i
        · exact hab (hai.trans hbi.symm)
        · exact hne (by subst hai; rw [h.right hbi])
      · have haj : a = j := h.left hai
        by_cases hbi : b = i
        · exact hne (by subst haj; subst hbi; exact Sym2.eq_swap)
        · exact hab (haj.trans (h.right hbi).symm)
    rcases hnot with ⟨hai, haj⟩ | ⟨hbi, hbj⟩
    · have hcomm : c a * (c b * x) = c b * (c a * x) :=
        LinearMap.congr_fun (commute_mulLeft_of_isCompleteSystem (R := R) hc a b) x
      rw [hcomm]
      simp [mul_eq_zero_of_mem_peirceBlock hc hai haj hx]
    · simp [mul_eq_zero_of_mem_peirceBlock hc hbi hbj hx]

/-- The block projection `peirceBlockProj R c i j` takes values in `peirceBlock R c s(i, j)`. -/
theorem peirceBlockProj_mem [DecidableEq ι] (hc : IsCompleteSystem c) (i j : ι) (x : J) :
    peirceBlockProj R c i j x ∈ peirceBlock R c s(i, j) := by
  by_cases hij : i = j
  · subst hij
    rw [peirceBlockProj_diag, peirceBlock_diag]
    exact peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x
  · rw [peirceBlockProj_offDiag c hij,
      ← peirceHalf_comp_peirceHalf_eq_four_smul (R := R) (hc.isIdempotentElem i)
        (hc.isIdempotentElem j) (hc.orthogonal hij),
      peirceBlock_offDiag c hij]
    refine ⟨peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq _, ?_⟩
    rw [LinearMap.comp_apply, peirceHalf_peirceHalf_comm_of_orthogonal (R := R)
      (hc.isIdempotentElem i) (hc.orthogonal (Ne.symm hij)) x]
    exact peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem j).eq _

/-- Each block projection `peirceBlockProj R c i j` is a linear projection onto
`peirceBlock R c s(i, j)`. -/
theorem isProj_peirceBlockProj [DecidableEq ι] (hc : IsCompleteSystem c) (i j : ι) :
    LinearMap.IsProj (peirceBlock R c s(i, j)) (peirceBlockProj R c i j) :=
  ⟨peirceBlockProj_mem hc i j, fun _ hx ↦ peirceBlockProj_apply_of_mem hc hx⟩

/-- The Peirce blocks of a complete system span `J`. -/
theorem iSup_peirceBlock_eq_top [DecidableEq ι] (hc : IsCompleteSystem c) :
    ⨆ s, peirceBlock R c s = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have h24 : ⅟(2 : R) * 4 = 2 := by
    calc ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * 2 := by ring
      _ = 2 := by rw [invOf_mul_self, one_mul]
  have hmem (i : ι) : c i * x ∈ ⨆ s, peirceBlock R c s := by
    have hsum : c i * (c i * x) + ∑ j ∈ Finset.univ.erase i, c j * (c i * x) = c i * x := by
      have h := LinearMap.congr_fun (hc.sum_mulLeft_eq_id (R := R)) (c i * x)
      simp only [LinearMap.sum_apply, LinearMap.mulLeft_apply, LinearMap.id_apply] at h
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have herase : ⅟(2 : R) • ∑ j ∈ Finset.univ.erase i, peirceBlockProj R c j i x =
        (2 : R) • ∑ j ∈ Finset.univ.erase i, c j * (c i * x) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [peirceBlockProj_offDiag c (Finset.ne_of_mem_erase hj), LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, smul_smul, h24]
    have hdec : c i * x = peirceOne R (c i) x +
        ⅟(2 : R) • ∑ j ∈ Finset.univ.erase i, peirceBlockProj R c j i x := by
      rw [peirceOne_apply, herase]
      calc c i * x = (2 : R) • (c i * x) - c i * x := by module
        _ = (2 : R) • (c i * (c i * x) + ∑ j ∈ Finset.univ.erase i, c j * (c i * x)) -
              c i * x := by rw [hsum]
        _ = (2 : R) • (c i * (c i * x)) - c i * x +
              (2 : R) • ∑ j ∈ Finset.univ.erase i, c j * (c i * x) := by module
    rw [hdec]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_))
    · rw [← peirceBlockProj_diag]
      exact Submodule.mem_iSup_of_mem s(i, i) (peirceBlockProj_mem hc i i x)
    · exact Submodule.mem_iSup_of_mem s(j, i) (peirceBlockProj_mem hc j i x)
  have hx : ∑ i, c i * x = x := by
    simpa using LinearMap.congr_fun (hc.sum_mulLeft_eq_id (R := R)) x
  rw [← hx]
  exact Submodule.sum_mem _ fun i _ ↦ hmem i

/-- The Peirce blocks of a complete system are independent. -/
theorem iSupIndep_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c) :
    iSupIndep (peirceBlock R c) := by
  intro s
  induction s using Sym2.ind with
  | _ a b =>
    have hker : ⨆ t ≠ s(a, b), peirceBlock R c t ≤ LinearMap.ker (peirceBlockProj R c a b) := by
      refine iSup_le fun t ↦ ?_
      induction t using Sym2.ind with
      | _ i j =>
        exact iSup_le fun ht y hy ↦ LinearMap.mem_ker.mpr (peirceBlockProj_apply_of_ne hc ht hy)
    rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [← peirceBlockProj_apply_of_mem hc hx]
    exact hker hx'

/-- **Multi-idempotent Peirce decomposition.** For a complete system `c`, `J` is the internal direct
sum of the Peirce blocks `peirceBlock R c s` over `s : Sym2 ι`. -/
theorem isInternal_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c) :
    DirectSum.IsInternal (peirceBlock R c) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_peirceBlock hc) (iSup_peirceBlock_eq_top hc)

/-- In any `DirectSum.Decomposition` of the Peirce blocks of a complete system `c`, the
`s(i, j)`-component of `x` equals `peirceBlockProj R c i j x`. -/
@[simp]
theorem coe_decompose_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    [DirectSum.Decomposition (peirceBlock R c)] (i j : ι) (x : J) :
    (DirectSum.decompose (peirceBlock R c) x s(i, j) : J) = peirceBlockProj R c i j x := by
  induction x using DirectSum.Decomposition.inductionOn (peirceBlock R c) with
  | zero => simp
  | @homogeneous t y =>
    by_cases h : t = s(i, j)
    · subst h
      rw [DirectSum.decompose_of_mem_same _ y.property,
        peirceBlockProj_apply_of_mem hc y.property]
    · rw [DirectSum.decompose_of_mem_ne _ y.property h]
      induction t using Sym2.ind with
      | _ a b => exact (peirceBlockProj_apply_of_ne hc h y.property).symm
  | add x y hx hy => simp [hx, hy]

/-- The homogeneous component endomorphism of `peirceBlock R c` at `s(i, j)` is
`peirceBlockProj R c i j`. -/
theorem homogeneousComponent_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    [DirectSum.Decomposition (peirceBlock R c)] (i j : ι) :
    homogeneousComponent (peirceBlock R c) s(i, j) = peirceBlockProj R c i j := by
  ext x
  simp [coe_decompose_peirceBlock hc]

/-- An element is determined by its components in the Peirce blocks of a complete system. -/
theorem ext_peirceBlockProj [DecidableEq ι] (hc : IsCompleteSystem c) {x y : J}
    (h : ∀ i j, peirceBlockProj R c i j x = peirceBlockProj R c i j y) : x = y := by
  let _ := (isInternal_peirceBlock (R := R) hc).chooseDecomposition
  refine homogeneousComponent_ext (peirceBlock R c) fun s ↦ ?_
  induction s using Sym2.ind with
  | _ i j => simpa only [homogeneousComponent_peirceBlock hc] using h i j

/-- A map that acts by a scalar on each Peirce block scales the corresponding projection
by that scalar. -/
theorem peirceBlockProj_apply_of_forall_mem [DecidableEq ι] (hc : IsCompleteSystem c)
    {f : Module.End R J} {μ : ι → ι → R}
    (hf : ∀ i j, ∀ y ∈ peirceBlock R c s(i, j), f y = μ i j • y) (i j : ι) (y : J) :
    peirceBlockProj R c i j (f y) = μ i j • peirceBlockProj R c i j y := by
  let _ := (isInternal_peirceBlock (R := R) hc).chooseDecomposition
  have hmem (s : Sym2 ι) (x : J) (hx : x ∈ peirceBlock R c s) : f x ∈ peirceBlock R c s := by
    induction s using Sym2.ind with
    | _ k l => exact hf k l x hx ▸ Submodule.smul_mem _ _ hx
  rw [← coe_decompose_peirceBlock hc, ← DirectSum.map_decompose_restrict _ _ f hmem,
    coe_decompose_peirceBlock hc, hf i j _ (peirceBlockProj_mem hc i j y)]

/-- Multiplication by `∑ k, a k • c k` scales the component in `J_ij` by `(a i + a j) / 2`. -/
theorem peirceBlockProj_sum_smul_mul [DecidableEq ι] (hc : IsCompleteSystem c) (a : ι → R)
    (i j : ι) (y : J) :
    peirceBlockProj R c i j ((∑ k, a k • c k) * y) =
      ((a i + a j) * ⅟(2 : R)) • peirceBlockProj R c i j y :=
  peirceBlockProj_apply_of_forall_mem hc (f := LinearMap.mulLeft R (∑ k, a k • c k))
    (μ := fun i j ↦ (a i + a j) * ⅟(2 : R))
    (fun _ _ _ hy ↦ sum_smul_mul_of_mem_peirceBlock hc a hy) i j y

/-- The quadratic representation of `∑ k, a k • c k` scales the component in `J_ij` by
`a i * a j`. -/
theorem peirceBlockProj_quadratic_sum_smul [DecidableEq ι] (hc : IsCompleteSystem c)
    (a : ι → R) (i j : ι) (y : J) :
    peirceBlockProj R c i j (quadratic R (∑ k, a k • c k) y) =
      (a i * a j) • peirceBlockProj R c i j y :=
  peirceBlockProj_apply_of_forall_mem hc (μ := fun i j ↦ a i * a j)
    (fun _ _ _ hy ↦ quadratic_sum_smul_of_mem_peirceBlock hc a hy) i j y

/-- An element all of whose off-diagonal components vanish is the sum of its components in the
spaces `J_1(c i)`. -/
theorem sum_peirceOne_eq_self [DecidableEq ι] (hc : IsCompleteSystem c) {b : J}
    (h : ∀ i j, i ≠ j → peirceBlockProj R c i j b = 0) : ∑ i, peirceOne R (c i) b = b := by
  classical
  let _ := (isInternal_peirceBlock (R := R) hc).chooseDecomposition
  have hsupp : (DirectSum.decompose (peirceBlock R c) b).support ⊆
      Finset.univ.image (Sym2.diag : ι → Sym2 ι) := fun s hs ↦ by
    rw [DirectSum.mem_support_decompose_iff] at hs
    induction s using Sym2.ind with
    | _ i j =>
      rw [coe_decompose_peirceBlock hc] at hs
      obtain rfl : i = j := by_contra fun hij ↦ hs (h i j hij)
      exact Finset.mem_image_of_mem Sym2.diag (Finset.mem_univ i)
  have hsum := DirectSum.sum_decompose_of_support_subset _ b hsupp
  rw [Finset.sum_image Sym2.diag_injective.injOn] at hsum
  simpa only [Sym2.diag, coe_decompose_peirceBlock hc, peirceBlockProj_diag] using hsum

/-- Composing the quadratic representations of two combinations of the same complete system
multiplies their coefficients pointwise. -/
theorem quadratic_sum_smul_comp (hc : IsCompleteSystem c) (a b : ι → R) :
    quadratic R (∑ k, a k • c k) ∘ₗ quadratic R (∑ k, b k • c k) =
      quadratic R (∑ k, (a k * b k) • c k) := by
  classical
  refine LinearMap.ext fun y ↦ ext_peirceBlockProj (R := R) hc fun i j ↦ ?_
  simp only [LinearMap.comp_apply, peirceBlockProj_quadratic_sum_smul hc, smul_smul]
  rw [mul_mul_mul_comm]

/-! ## Faraut-Koranyi block multiplication table -/

/-- `J_ii * J_ii ⊆ J_ii`. -/
theorem mul_mem_peirceBlock_diag_diag [DecidableEq ι] (hc : IsCompleteSystem c) {i : ι}
    {x y : J} (hx : x ∈ peirceBlock R c s(i, i)) (hy : y ∈ peirceBlock R c s(i, i)) :
    x * y ∈ peirceBlock R c s(i, i) := by
  rw [peirceBlock_diag] at hx hy ⊢
  exact mul_mem_peirceSpace_of_mem_one (hc.isIdempotentElem i).eq hx hy

/-- `J_ii * J_ij ⊆ J_ij` for `i ≠ j`. -/
theorem mul_mem_peirceBlock_diag_offDiag [DecidableEq ι] (hc : IsCompleteSystem c) {i j : ι}
    (hij : i ≠ j) {x y : J} (hx : x ∈ peirceBlock R c s(i, i))
    (hy : y ∈ peirceBlock R c s(i, j)) : x * y ∈ peirceBlock R c s(i, j) := by
  have hxj : x ∈ peirceSpace R (c j) 0 :=
    mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hij.symm hij.symm hx)
  rw [peirceBlock_diag] at hx
  rw [peirceBlock_offDiag c hij] at hy ⊢
  exact ⟨mul_mem_peirceSpace_of_mem_one (hc.isIdempotentElem i).eq hx hy.left,
    mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem j).eq hxj hy.right⟩

/-- `J_ij * J_jk ⊆ J_ik` for distinct `i, j, k`. -/
theorem mul_mem_peirceBlock_offDiag_offDiag [DecidableEq ι] (hc : IsCompleteSystem c) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {x y : J}
    (hx : x ∈ peirceBlock R c s(i, j)) (hy : y ∈ peirceBlock R c s(j, k)) :
    x * y ∈ peirceBlock R c s(i, k) := by
  have hyi : y ∈ peirceSpace R (c i) 0 :=
    mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hij hik hy)
  have hxk : x ∈ peirceSpace R (c k) 0 :=
    mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hik.symm hjk.symm hx)
  rw [peirceBlock_offDiag c hij] at hx
  rw [peirceBlock_offDiag c hjk] at hy
  rw [peirceBlock_offDiag c hik]
  refine ⟨?_, mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem k).eq hxk hy.right⟩
  rw [mul_comm]
  exact mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem i).eq hyi hx.left

/-- `J_ij * J_ij ⊆ J_ii ⊔ J_jj` for `i ≠ j`. -/
theorem mul_mem_peirceBlock_self_sup [DecidableEq ι] (hc : IsCompleteSystem c) {i j : ι}
    (hij : i ≠ j) {x y : J} (hx : x ∈ peirceBlock R c s(i, j))
    (hy : y ∈ peirceBlock R c s(i, j)) :
    x * y ∈ peirceBlock R c s(i, i) ⊔ peirceBlock R c s(j, j) := by
  have hsum : x * y = c i * (x * y) + c j * (x * y) := by
    have h1 : ∑ k, c k * (x * y) = x * y := by
      simpa using LinearMap.congr_fun (hc.sum_mulLeft_eq_id (R := R)) (x * y)
    have h2 : ∑ k ∈ ({i, j} : Finset ι), c k * (x * y) = ∑ k, c k * (x * y) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hki : k ≠ i := fun h ↦ hk (by simp [h])
      have hkj : k ≠ j := fun h ↦ hk (by simp [h])
      have hx0 : x ∈ peirceSpace R (c k) 0 :=
        mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hki hkj hx)
      have hy0 : y ∈ peirceSpace R (c k) 0 :=
        mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hki hkj hy)
      simpa using mem_peirceSpace.mp
        (mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem k).eq hx0 hy0)
    rw [Finset.sum_pair hij] at h2
    exact (h2.trans h1).symm
  have hmem (a : ι) (hxa : x ∈ peirceSpace R (c a) ⅟(2 : R))
      (hya : y ∈ peirceSpace R (c a) ⅟(2 : R)) : c a * (x * y) ∈ peirceBlock R c s(a, a) := by
    have h : c a * (x * y) =
        peirceOne R (c a) (x * y) + ⅟(2 : R) • peirceHalf R (c a) (x * y) :=
      LinearMap.congr_fun
        (mulLeft_eq_peirceOne_add_invOf_two_smul_peirceHalf (R := R) (c a)) (x * y)
    rw [peirceHalf_mul_eq_zero_of_mem_peirceSpace_invOf_two (hc.isIdempotentElem a).eq hxa hya,
      smul_zero, add_zero] at h
    rw [h, peirceBlock_diag]
    exact peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem a).eq (x * y)
  rw [peirceBlock_offDiag c hij] at hx hy
  rw [hsum]
  exact Submodule.add_mem_sup (hmem i hx.left hy.left) (hmem j hx.right hy.right)

/-- `J_ij * J_kl = 0` when `{i, j}` and `{k, l}` are disjoint. -/
theorem mul_eq_zero_of_mem_peirceBlock_disjoint [DecidableEq ι] (hc : IsCompleteSystem c)
    {i j k l : ι} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    {x y : J} (hx : x ∈ peirceBlock R c s(i, j)) (hy : y ∈ peirceBlock R c s(k, l)) :
    x * y = 0 :=
  mul_eq_zero_of_mem_peirceBlock_of_mul_eq_zero hc hx
    (mul_eq_zero_of_mem_peirceBlock hc hik hil hy)
    (mul_eq_zero_of_mem_peirceBlock hc hjk hjl hy)

/-! ## Orthogonality for associative bilinear forms -/

/-- Distinct Peirce blocks of a complete system are orthogonal for every associative bilinear
form `B : J →ₗ[R] J →ₗ[R] M`. -/
theorem associativeForm_eq_zero_of_mem_peirceBlock_ne [DecidableEq ι] (hc : IsCompleteSystem c)
    {M : Type*} [AddCommGroup M] [Module R M] (B : J →ₗ[R] J →ₗ[R] M)
    (hB : ∀ a b d, B (a * b) d = B b (a * d))
    {s t : Sym2 ι} (hst : s ≠ t) {x y : J}
    (hx : x ∈ peirceBlock R c s) (hy : y ∈ peirceBlock R c t) : B x y = 0 := by
  have hproj (i j : ι) (u v : J) :
      B (peirceBlockProj R c i j u) v = B u (peirceBlockProj R c j i v) := by
    by_cases hij : i = j
    · subst hij
      simp only [peirceBlockProj_diag, peirceOne_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, hB]
    · simp only [peirceBlockProj_offDiag c hij, peirceBlockProj_offDiag c (Ne.symm hij),
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_smul, hB]
  induction s using Sym2.ind with
  | _ i j =>
    induction t using Sym2.ind with
    | _ k l =>
      have hne : s(k, l) ≠ s(j, i) := by
        rw [Sym2.eq_swap (a := j)]
        exact hst.symm
      rw [← peirceBlockProj_apply_of_mem hc hx, hproj,
        peirceBlockProj_apply_of_ne hc hne hy, map_zero]

/-! ## Peirce spaces of a partial sum of a complete system -/

section Subsum

/-- On `peirceBlock R c s(i, j)`, left multiplication by the partial sum `∑ k ∈ S, c k` acts by
`(if i ∈ S then ⅟2 else 0) + (if j ∈ S then ⅟2 else 0)`. -/
theorem sum_mul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    (S : Finset ι) {i j : ι} {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    (∑ k ∈ S, c k) * x =
      ((if i ∈ S then ⅟(2 : R) else 0) + (if j ∈ S then ⅟(2 : R) else 0)) • x := by
  rw [Finset.sum_mul]
  have hterm (k : ι) : c k * x =
      ((if k = i then ⅟(2 : R) else 0) + (if k = j then ⅟(2 : R) else 0)) • x :=
    mul_of_mem_peirceBlock hc k hx
  simp_rw [hterm, ← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_ite_eq']

private def subsumPeirceDegree [DecidableEq ι] (S : Finset ι) : Sym2 ι → Fin 3 :=
  Sym2.lift ⟨fun i j ↦ if i ∈ S then (if j ∈ S then 0 else 1) else (if j ∈ S then 1 else 2),
    fun i j ↦ by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]⟩

private theorem peirceSpaces_sum_eq_iSup_fiber [DecidableEq ι] (hc : IsCompleteSystem c)
    (S : Finset ι) :
    peirceSpaces R (∑ k ∈ S, c k) =
      fun ν ↦ ⨆ s, ⨆ (_ : subsumPeirceDegree S s = ν), peirceBlock R c s := by
  let M : Fin 3 → Submodule R J :=
    fun ν ↦ ⨆ s, ⨆ (_ : subsumPeirceDegree S s = ν), peirceBlock R c s
  have hM : DirectSum.IsInternal M :=
    (isInternal_peirceBlock (R := R) hc).iSup_fiber (subsumPeirceDegree S)
  have hP : DirectSum.IsInternal (peirceSpaces R (∑ k ∈ S, c k)) :=
    isInternal_peirceSpaces (R := R) (hc.isIdempotentElem_sum S).eq
  let _ : DirectSum.Decomposition M := hM.chooseDecomposition
  let _ : DirectSum.Decomposition (peirceSpaces R (∑ k ∈ S, c k)) := hP.chooseDecomposition
  refine (DirectSum.Decomposition.eq_of_subset M (peirceSpaces R (∑ k ∈ S, c k))
    fun ν x hx ↦ ?_).symm
  have hle : M ν ≤ peirceSpaces R (∑ k ∈ S, c k) ν := by
    refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    induction s using Sym2.ind with
    | _ i j =>
      intro y hy
      have hmul := sum_mul_of_mem_peirceBlock hc S hy
      subst hs
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp only [subsumPeirceDegree, Sym2.lift_mk, hi, hj, ite_true, peirceSpaces_zero,
          mem_peirceSpace]
        simpa [hi, hj, invOf_two_add_invOf_two] using hmul
      · simp only [subsumPeirceDegree, Sym2.lift_mk, hi, hj, ite_true, ite_false, peirceSpaces_one,
          mem_peirceSpace]
        simpa [hi, hj] using hmul
      · simp only [subsumPeirceDegree, Sym2.lift_mk, hi, hj, ite_true, ite_false, peirceSpaces_one,
          mem_peirceSpace]
        simpa [hi, hj] using hmul
      · simp only [subsumPeirceDegree, Sym2.lift_mk, hi, hj, ite_false, peirceSpaces_two,
          mem_peirceSpace]
        simpa [hi, hj] using hmul
  exact hle hx

/-- The `1`-Peirce space of a partial sum `∑ k ∈ S, c k` is the sum of the blocks `J_ij` with
`i, j ∈ S`. -/
theorem peirceSpace_one_sum_eq [DecidableEq ι] (hc : IsCompleteSystem c) (S : Finset ι) :
    peirceSpace R (∑ k ∈ S, c k) 1 =
      ⨆ s, ⨆ (_ : ∀ i ∈ s, i ∈ S), peirceBlock R c s := by
  rw [← peirceSpaces_zero, peirceSpaces_sum_eq_iSup_fiber hc S]
  refine iSup_congr fun s ↦ ?_
  induction s using Sym2.ind with
  | _ i j =>
    have hiff : subsumPeirceDegree S s(i, j) = 0 ↔ ∀ k ∈ s(i, j), k ∈ S := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [subsumPeirceDegree, hi, hj, Sym2.mem_iff]
    simp only [hiff]

/-- The `0`-Peirce space of a partial sum `∑ k ∈ S, c k` is the sum of the blocks `J_ij` with
`i, j ∉ S`. -/
theorem peirceSpace_zero_sum_eq [DecidableEq ι] (hc : IsCompleteSystem c) (S : Finset ι) :
    peirceSpace R (∑ k ∈ S, c k) 0 =
      ⨆ s, ⨆ (_ : ∀ i ∈ s, i ∉ S), peirceBlock R c s := by
  rw [← peirceSpaces_two, peirceSpaces_sum_eq_iSup_fiber hc S]
  refine iSup_congr fun s ↦ ?_
  induction s using Sym2.ind with
  | _ i j =>
    have hiff : subsumPeirceDegree S s(i, j) = 2 ↔ ∀ k ∈ s(i, j), k ∉ S := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [subsumPeirceDegree, hi, hj, Sym2.mem_iff]
    simp only [hiff]

/-- The half-Peirce space of a partial sum `∑ k ∈ S, c k` is the sum of the blocks `J_ij` with
exactly one index in `S`. -/
theorem peirceSpace_invOf_two_sum_eq [DecidableEq ι] (hc : IsCompleteSystem c) (S : Finset ι) :
    peirceSpace R (∑ k ∈ S, c k) ⅟(2 : R) =
      ⨆ s, ⨆ (_ : (∃ i ∈ s, i ∈ S) ∧ (∃ j ∈ s, j ∉ S)), peirceBlock R c s := by
  rw [← peirceSpaces_one, peirceSpaces_sum_eq_iSup_fiber hc S]
  refine iSup_congr fun s ↦ ?_
  induction s using Sym2.ind with
  | _ i j =>
    have hiff : subsumPeirceDegree S s(i, j) = 1 ↔
        (∃ a ∈ s(i, j), a ∈ S) ∧ (∃ b ∈ s(i, j), b ∉ S) := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [subsumPeirceDegree, hi, hj, Sym2.mem_iff]
    simp only [hiff]

end Subsum

end Complete

end Blocks

/-! ## Products in an off-diagonal block of a Jordan frame -/

section JordanFrame

variable {K : Type*} [Field K] [IsRealClosed K] [Invertible (2 : K)] {ι J : Type*} [Fintype ι]
  [DecidableEq ι] [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  [Module.Finite K J] [IsFormallyReal J] {c : ι → J}

attribute [local instance] IsScalarTower.of_commMagma

/-- For a Jordan frame `c` and `i ≠ j`, the product of two elements `u` and `v` of the Peirce block
`J_ij` is a combination of `c i` and `c j`. The coefficient of `c i` is
`(⅟2 / mulTrace K (c i)) * traceForm K u v`, and likewise for `c j`. -/
theorem mul_eq_smul_add_smul_of_mem_peirceBlock (hc : IsJordanFrame c) {i j : ι} (hij : i ≠ j)
    {u v : J} (hu : u ∈ peirceBlock K c s(i, j)) (hv : v ∈ peirceBlock K c s(i, j)) :
    u * v = ((⅟(2 : K) / mulTrace K (c i)) * traceForm K u v) • c i +
      ((⅟(2 : K) / mulTrace K (c j)) * traceForm K u v) • c j := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have h := mul_mem_peirceBlock_self_sup hc.toIsCompleteSystem hij hu hv
  rw [peirceBlock_diag, peirceBlock_diag, (hc.isPrimitive i).peirceSpace_one_eq_span K,
    (hc.isPrimitive j).peirceSpace_one_eq_span K] at h
  obtain ⟨_, hx, _, hy, huv⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  -- Pairing the product with `c k` for `k = i, j` reads off the coefficient of `c k`.
  have key {k : ι} {t : K} (hk : c k * u = ⅟(2 : K) • u)
      (ht : traceForm K (c k) (u * v) = t * mulTrace K (c k)) :
      (⅟(2 : K) / mulTrace K (c k)) * traceForm K u v = t := by
    have h0 : mulTrace K (c k) ≠ 0 := (one_pos.trans_le
      (one_le_mulTrace_of_isIdempotentElem K (hc.isIdempotentElem k) (hc.nonzero k))).ne'
    rw [div_mul_eq_mul_div, div_eq_iff h0, ← ht, ← traceForm_assoc K u (c k) v, mul_comm u (c k),
      hk, map_smul, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨hi, hj⟩ := (mem_peirceBlock_offDiag hij).mp hu
  rw [key hi (t := a) ?_, key hj (t := b) ?_, huv]
  all_goals simp only [← huv, traceForm_apply, mul_add, mul_smul_comm, hc.orthogonal hij,
    hc.orthogonal hij.symm, (hc.isIdempotentElem i).eq, (hc.isIdempotentElem j).eq, smul_zero,
    zero_add, add_zero, map_smul, smul_eq_mul]

end JordanFrame

end TauCeti.Jordan
