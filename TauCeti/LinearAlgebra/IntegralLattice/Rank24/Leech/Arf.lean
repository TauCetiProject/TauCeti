/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ModTwo
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Classification

/-!
# The Leech lattice modulo two as a quadratic space

The Leech lattice `Λ` is even, so it carries the integral quadratic form `q(x) = B(x, x) / 2`
(`TauCeti.IntegralLattice.quadraticForm`). Its reduction `Q₂` modulo two is a quadratic form over
`ZMod 2` on `Λ / 2Λ`, a space of dimension `24` with `2 ^ 24` elements, and `Q₂` is nonsingular
because `Λ` is unimodular. On the class of a vector of norm `2k` it takes the value `k` modulo two:
it vanishes on the classes of the vectors of norm `4` and `8` and is `1` on those of norm `6`.

This file proves that `Q₂` has Arf invariant `0`, that is, that `Λ / 2Λ` is a quadratic space of
plus type. In the congruence coordinates `x = a / 2` the vectors `a = (4, -4, 0, …)` and their
translates along the first twelve coordinates, closed up by `(4, 0, …, 0, 4, 0, …)`, are twelve
minimal vectors with even pairings, so their classes span a subspace on which `Q₂` vanishes.
Pairing them against the vectors `(∓3, ±1²³)` attached to the Golay codewords whose message is
`1` on a final segment of the information coordinates gives the identity matrix modulo two, so the
subspace has dimension `12`, half of `24`. Such a subspace exists exactly when the Arf invariant
vanishes (`QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq`).

Consequently `Q₂` vanishes at `2 ^ 23 + 2 ^ 11 = 8390656` classes and is `1` at the other
`2 ^ 23 - 2 ^ 11 = 8386560`. The classes of the vectors of norm `6` are among the latter. The
zero class, the `98280` classes of the minimal vectors and the classes of the vectors of norm `8`
are pairwise disjoint and among the former, which leaves at most
`8390656 - 1 - 98280 = 8292375` classes of vectors of norm `8`. Both bounds are attained (Conway),
which is the statement that every class of `Λ / 2Λ` contains a vector of norm at most `8`; the
equalities need the numbers of vectors of norm `6` and `8` and are not proved here.

The quadratic space `Λ / 2Λ` is the one on which the first Conway group acts, and the squaring map
of the extraspecial group `2 ^ (1 + 24)` in the centralizer of an involution of the Monster is
`Q₂`: Arf invariant `0` is what makes that group of plus type.

## Main results

* `TauCeti.finrank_quotSMulTop_two_leechLattice` and
  `TauCeti.natCard_quotSMulTop_two_leechLattice`: `Λ / 2Λ` has dimension `24` over `ZMod 2` and
  `2 ^ 24` elements.
* `TauCeti.arf_reduceModTwo_quadraticForm_leechLattice`: the reduction modulo two of the quadratic
  refinement of the Leech lattice has Arf invariant `0`.
* `TauCeti.natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_zero` and
  `TauCeti.natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_one`: it vanishes at
  `8390656` classes and takes the value `1` at `8386560`.
* `TauCeti.disjoint_normClassesModTwo_leechLattice`: norm shells with distinct norms of sum less
  than `16` have no class of `Λ / 2Λ` in common.
* `TauCeti.ncard_normClassesModTwo_six_leechLattice_le` and
  `TauCeti.ncard_normClassesModTwo_eight_leechLattice_le`: at most `8386560` classes are
  represented by vectors of norm `6`, and at most `8292375` by vectors of norm `8`.

## References

* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. **7** (1969), 137–142, and
  J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.3
  (Theorem 28), for the classes of `Λ / 2Λ` and their counts.
* R. A. Wilson, *The Finite Simple Groups*, §5.4, for the quadratic form on `Λ / 2Λ`.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Appendix 1, for the Arf invariant.
-/

public section

namespace TauCeti

open BinaryGolay IntegralLattice Module

/-- `Λ / 2Λ` has dimension `24` over `ZMod 2`. -/
theorem finrank_quotSMulTop_two_leechLattice :
    finrank (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice) = 24 := by
  rw [finrank_zmod_quotSMulTop_two, finrank_leechLattice]

/-- `Λ / 2Λ` has `2 ^ 24` elements. -/
theorem natCard_quotSMulTop_two_leechLattice :
    Nat.card (QuotSMulTop (2 : ℤ) leechLattice) = 2 ^ 24 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    finrank_quotSMulTop_two_leechLattice]

/-! ### A totally singular subspace of half the dimension -/

/-- The Leech lattice vector `2s eᵢ + 2t eⱼ`, the half of `leechPairVector i j s t`. -/
private noncomputable def pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) : leechLattice :=
  ⟨_, (leechPairVector_mem hij s t).1⟩

/-- The Leech lattice vector of shape `(∓3, ±1²³)` attached to the Golay codeword that encodes the
message `a`, with its coordinate `±3` at the first check position. -/
private noncomputable def oddElem (a : Fin 12 → ZMod 2) : leechLattice :=
  ⟨_, (leechOddVector_mem (mem_code_iff.mpr ⟨a, rfl⟩) (Fin.natAdd 12 (0 : Fin 12))).1⟩

/-- The ambient coordinates of `2s eᵢ + 2t eⱼ`. -/
private theorem coe_pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) :
    (pairElem hij s t : Fin 24 → ℚ) = fun k ↦ (leechPairVector i j s t k : ℚ) / 2 :=
  (rfl)

/-- The vectors `2s eᵢ + 2t eⱼ` have norm `4`. -/
private theorem integralNorm_pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) :
    leechLattice.integralNorm (pairElem hij s t) = 4 := by
  refine leechLattice.mem_vectorsOfNorm_intCast.mp ?_
  rw [mem_vectorsOfNorm, coe_pairElem, leechLattice_norm_intCast_div_two,
    (leechPairVector_mem hij s t).2]
  norm_num

/-- Twice the pairing of `2s eᵢ + 2t eⱼ` with the lattice vector `b / 2` is `s bᵢ + t bⱼ`. -/
private theorem two_mul_integralForm_pairElem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ)
    {b : Fin 24 → ℤ} (hb : (fun k ↦ (b k : ℚ) / 2) ∈ leechLattice.carrier) :
    2 * leechLattice.integralForm (pairElem hij s t) ⟨_, hb⟩ = s * b i + t * b j := by
  have hsum : ∑ k, leechPairVector i j s t k * b k = 4 * s * b i + 4 * t * b j := by
    rw [Fintype.sum_eq_add i j hij fun k hk ↦ by simp [hk.1, hk.2]]
    simp [hij.symm]
  have h := leechLattice.integralForm_cast (pairElem hij s t) ⟨_, hb⟩
  rw [coe_pairElem, leechLattice_form_intCast_div_two, hsum] at h
  have h8 : ((8 * leechLattice.integralForm (pairElem hij s t) ⟨_, hb⟩ : ℤ) : ℚ) =
      ((4 * s * b i + 4 * t * b j : ℤ) : ℚ) := by
    rw [Int.cast_mul, h]
    push_cast
    ring
  linarith [Int.cast_injective h8]

/-- The classes of two vectors `2s eᵢ + 2t eⱼ` pair to zero in `Λ / 2Λ`. -/
private theorem intCast_integralForm_pairElem_pairElem {i j k l : Fin 24} (hij : i ≠ j)
    (hkl : k ≠ l) (s t u v : ℤˣ) :
    ((leechLattice.integralForm (pairElem hij s t) (pairElem hkl u v) : ℤ) : ZMod 2) = 0 := by
  have h : 2 * leechLattice.integralForm (pairElem hij s t) (pairElem hkl u v) = _ :=
    two_mul_integralForm_pairElem hij s t (leechPairVector_mem hkl u v).1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [leechPairVector_apply] at h
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg] at h <;> split_ifs at h <;> omega

/-- The class of `2s eᵢ + 2t eⱼ` pairs with the class of the vector `(∓3, ±1²³)` of the message `a`
to `aᵢ + aⱼ`, plus `1` when `s = t`, for `i` and `j` among the information coordinates. -/
private theorem intCast_integralForm_pairElem_oddElem {i j : Fin 12}
    (hij : i.castAdd 12 ≠ j.castAdd 12) (s t : ℤˣ) (a : Fin 12 → ZMod 2) :
    ((leechLattice.integralForm (pairElem hij s t) (oddElem a) : ℤ) : ZMod 2) =
      a i + a j + if s = t then 1 else 0 := by
  have h : 2 * leechLattice.integralForm (pairElem hij s t) (oddElem a) = _ :=
    two_mul_integralForm_pairElem hij s t
      (leechOddVector_mem (mem_code_iff.mpr ⟨a, rfl⟩) (Fin.natAdd 12 (0 : Fin 12))).1
  have hne (k : Fin 12) : k.castAdd 12 ≠ Fin.natAdd 12 0 := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [leechOddVector_apply, hne, ↓reduceIte, Fin.append_left, one_mul] at h
  rw [← ZMod.natCast_zmod_val (a i), ← ZMod.natCast_zmod_val (a j), ← Int.cast_natCast,
    ← Int.cast_natCast (R := ZMod 2), ← Int.cast_add,
    show (if s = t then (1 : ZMod 2) else 0) = ((if s = t then 1 else 0 : ℤ) : ZMod 2) by
      split_ifs <;> simp,
    ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, show (1 : ℤˣ) ≠ -1 by decide,
      show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte] at h ⊢ <;> omega

/-- Consecutive information coordinates, taken cyclically, are distinct. -/
private theorem castAdd_ne_castAdd_add_one (k : Fin 12) :
    k.castAdd 12 ≠ (k + 1).castAdd 12 :=
  (Fin.castAdd_injective 12 12).ne <| by revert k; decide

/-- The twelve Lagrangian vectors: `2 eₖ - 2 eₖ₊₁` for `k < 11`, and `2 e₁₁ + 2 e₀`. The sign of
the last one matters: the twelve cyclic differences `2 eₖ - 2 eₖ₊₁` sum to zero. -/
private noncomputable def lagrangianElem (k : Fin 12) : leechLattice :=
  pairElem (castAdd_ne_castAdd_add_one k) 1 (if k = 11 then 1 else -1)

/-- The classes in `Λ / 2Λ` of the twelve Lagrangian vectors. -/
private noncomputable def lagrangianClass (k : Fin 12) : QuotSMulTop (2 : ℤ) leechLattice :=
  Submodule.Quotient.mk (lagrangianElem k)

/-- The message `(0, …, 0, 1, …, 1)` with its first `1` at position `l + 1`. The vectors
`(∓3, ±1²³)` of the Golay codewords encoding these messages pair with the Lagrangian vectors as
the identity matrix modulo two. -/
private def dualMessage (l : Fin 12) : Fin 12 → ZMod 2 := fun m ↦ if l < m then 1 else 0

/-- The pairings of the Lagrangian vectors with the dual vectors, read off the messages, form the
identity matrix. -/
private theorem dualMessage_add_dualMessage (k l : Fin 12) :
    dualMessage l k + dualMessage l (k + 1) +
        (if (1 : ℤˣ) = if k = 11 then 1 else -1 then 1 else 0) =
      if l = k then 1 else 0 := by
  revert k l
  decide

/-- The classes of the twelve Lagrangian vectors span a totally singular subspace for `Q₂`. -/
private theorem isTotallyIsotropic_span_lagrangianClass :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.IsTotallyIsotropic
      (Submodule.span (ZMod 2) (Set.range lagrangianClass)) := by
  refine QuadraticMap.isTotallyIsotropic_span_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [lagrangianClass, QuadraticForm.reduceModTwo_mk, quadraticForm_apply, lagrangianElem,
      integralNorm_pairElem]
    decide
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    rw [lagrangianClass, lagrangianClass, QuadraticForm.polar_reduceModTwo_mk,
      polar_quadraticForm, lagrangianElem, lagrangianElem, intCast_integralForm_pairElem_pairElem]

/-- The classes of the twelve Lagrangian vectors are linearly independent: their polar pairings
with the classes of the vectors `(∓3, ±1²³)` of the messages `dualMessage` form the identity
matrix. -/
private theorem linearIndependent_lagrangianClass : LinearIndependent (ZMod 2) lagrangianClass := by
  let Q₂ := (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
  let f : QuotSMulTop (2 : ℤ) leechLattice →ₗ[ZMod 2] Fin 12 → ZMod 2 :=
    LinearMap.pi fun l ↦ Q₂.polarBilin.flip (Submodule.Quotient.mk (oddElem (dualMessage l)))
  refine LinearIndependent.of_comp f ?_
  convert (Pi.basisFun (ZMod 2) (Fin 12)).linearIndependent using 1
  ext k l
  simp only [Function.comp_apply, f, LinearMap.pi_apply, LinearMap.flip_apply,
    QuadraticMap.polarBilin_apply_apply, Q₂, lagrangianClass, QuadraticForm.polar_reduceModTwo_mk,
    polar_quadraticForm, Pi.basisFun_apply, Pi.single_apply, lagrangianElem,
    intCast_integralForm_pairElem_oddElem]
  exact dualMessage_add_dualMessage k l

/-! ### The Arf invariant and the values of the quadratic form -/

/-- **The quadratic refinement of the Leech lattice has Arf invariant zero modulo two.** The
reduction modulo two of the half-norm quadratic form `B(x, x) / 2` of the Leech lattice `Λ`, a
nonsingular quadratic form over `ZMod 2` on `Λ / 2Λ`, has Arf invariant `0`: the space `Λ / 2Λ`
contains a totally singular subspace of dimension `12`. -/
theorem arf_reduceModTwo_quadraticForm_leechLattice :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.arf = 0 := by
  rw [QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
      isUnimodular_leechLattice)]
  refine ⟨_, isTotallyIsotropic_span_lagrangianClass, ?_⟩
  rw [finrank_span_eq_card linearIndependent_lagrangianClass, Fintype.card_fin,
    finrank_quotSMulTop_two_leechLattice]

/-- **The zeros of the quadratic refinement of the Leech lattice modulo two.** The reduction
modulo two of the half-norm quadratic form of the Leech lattice `Λ` vanishes at exactly
`8390656 = 2 ^ 23 + 2 ^ 11` of the `2 ^ 24` classes of `Λ / 2Λ`. -/
theorem natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_zero :
    Nat.card {c : QuotSMulTop (2 : ℤ) leechLattice //
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 0} = 8390656 := by
  classical
  have := Fintype.ofFinite (QuotSMulTop (2 : ℤ) leechLattice)
  have h := QuadraticMap.card_subtype_apply_eq_zero_of_pos_of_finrank_eq
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
      isUnimodular_leechLattice)
    (m := 12) (by decide) finrank_quotSMulTop_two_leechLattice
  rw [arf_reduceModTwo_quadraticForm_leechLattice, ZMod.val_zero] at h
  norm_num at h
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast h

/-- **The classes of odd half-norm in the Leech lattice modulo two.** The reduction modulo two of
the half-norm quadratic form of the Leech lattice `Λ` takes the value `1` at exactly
`8386560 = 2 ^ 23 - 2 ^ 11` of the `2 ^ 24` classes of `Λ / 2Λ`. -/
theorem natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_one :
    Nat.card {c : QuotSMulTop (2 : ℤ) leechLattice //
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 1} = 8386560 := by
  classical
  have := Fintype.ofFinite (QuotSMulTop (2 : ℤ) leechLattice)
  have h := QuadraticMap.card_subtype_apply_eq_one_of_pos_of_finrank_eq
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
      isUnimodular_leechLattice)
    (m := 12) (by decide) finrank_quotSMulTop_two_leechLattice
  rw [arf_reduceModTwo_quadraticForm_leechLattice, ZMod.val_zero] at h
  norm_num at h
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast h

/-! ### The classes of the short vectors -/

/-- **Short vectors of different norms are not congruent modulo `2Λ`.** Two norm shells of the
Leech lattice `Λ` whose norms are distinct and sum to less than `16` are represented by disjoint
sets of classes of `Λ / 2Λ`. With the shell of norm `0` this says that a nonzero vector of norm
less than `16` is not in `2Λ`. -/
theorem disjoint_normClassesModTwo_leechLattice {m n : ℚ} (hmn : m ≠ n) (h : m + n < 16) :
    Disjoint (leechLattice.normClassesModTwo m) (leechLattice.normClassesModTwo n) :=
  leechLattice.disjoint_normClassesModTwo hmn fun z hz ↦ by
    have := four_le_norm_leechLattice z.property fun h0 ↦ hz (Subtype.ext h0)
    linarith

/-- **At most `8386560` classes of `Λ / 2Λ` contain a vector of norm `6`.** These classes are
among those at which the quadratic form `B(x, x) / 2` modulo two takes the value `1`. -/
theorem ncard_normClassesModTwo_six_leechLattice_le :
    (leechLattice.normClassesModTwo 6).ncard ≤ 8386560 := by
  have := Fintype.ofFinite (QuotSMulTop (2 : ℤ) leechLattice)
  have hcard : {c | (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 1}.ncard =
      8386560 := by
    rw [← Nat.card_coe_set_eq, Set.coe_ofPred,
      natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_one]
  rw [← hcard]
  refine Set.ncard_le_ncard (fun c hc ↦ ?_) (Set.toFinite _)
  exact (reduceModTwo_quadraticForm_of_mem_normClassesModTwo isEven_leechLattice (t := 6)
    (by exact_mod_cast hc)).trans (by decide)

/-- **At most `8292375` classes of `Λ / 2Λ` contain a vector of norm `8`.** These classes, the
`98280` classes of the minimal vectors and the zero class are pairwise distinct, and the quadratic
form `B(x, x) / 2` modulo two vanishes at all of them, which it does at `8390656` classes. -/
theorem ncard_normClassesModTwo_eight_leechLattice_le :
    (leechLattice.normClassesModTwo 8).ncard ≤ 8292375 := by
  have := Fintype.ofFinite (QuotSMulTop (2 : ℤ) leechLattice)
  have hzero : (0 : QuotSMulTop (2 : ℤ) leechLattice) ∈ leechLattice.normClassesModTwo 0 :=
    leechLattice.mk_mem_normClassesModTwo (x := 0) (mem_vectorsOfNorm.mpr (by simp))
  have h0 : (0 : QuotSMulTop (2 : ℤ) leechLattice) ∉
      leechLattice.normClassesModTwo 4 ∪ leechLattice.normClassesModTwo 8 := by
    rintro (h | h)
    · exact (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num)).le_bot ⟨hzero, h⟩
    · exact (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num)).le_bot ⟨hzero, h⟩
  have hsub : insert 0 (leechLattice.normClassesModTwo 4 ∪ leechLattice.normClassesModTwo 8) ⊆
      {c | (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 0} := by
    rintro c (rfl | hc | hc)
    · exact map_zero _
    · exact (reduceModTwo_quadraticForm_of_mem_normClassesModTwo isEven_leechLattice (t := 4)
        (by exact_mod_cast hc)).trans (by decide)
    · exact (reduceModTwo_quadraticForm_of_mem_normClassesModTwo isEven_leechLattice (t := 8)
        (by exact_mod_cast hc)).trans (by decide)
  have hcard : {c | (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c = 0}.ncard =
      8390656 := by
    rw [← Nat.card_coe_set_eq, Set.coe_ofPred,
      natCard_subtype_reduceModTwo_quadraticForm_leechLattice_apply_eq_zero]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_union_eq
      (disjoint_normClassesModTwo_leechLattice (by norm_num) (by norm_num)),
    ncard_normClassesModTwo_four_leechLattice, hcard] at hle
  omega

end TauCeti
