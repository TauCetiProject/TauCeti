/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.Data.Finset.Card
import TauCeti.LinearAlgebra.Basis.SumCoords

/-!
# Repetition and single-parity-check codes

The repetition code consists of constant words, and the single-parity-check code consists of
words whose coordinate sum is zero. They are Euclidean duals. A positive-length repetition
code has as many words as its alphabet; at length zero it has only one word.
Over a finite field with `q` elements, the parity-check code has `q^(n - 1)` words at length `n`,
including length zero, where the natural-number subtraction gives exponent zero. Over any
division ring, and over any ring with the strong rank condition, it has dimension `n - 1`.

Their weight enumerators are computed in
`TauCeti.InformationTheory.Coding.Elementary.WeightEnumerator`.

## References

W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
Press (2003), §§1.2–1.4.
-/

public section

namespace TauCeti

open Finset

variable (R ι : Type*)

/-- The repetition code is the submodule of constant words. -/
def repetitionCode [Semiring R] : Submodule R (ι → R) :=
  LinearMap.range (LinearMap.const (R := R) (ι := ι) (M₂ := R))

/-- Membership in the repetition code means being constant. -/
@[simp]
theorem mem_repetitionCode [Semiring R] {x : ι → R} :
    x ∈ repetitionCode R ι ↔ ∃ a, Function.const ι a = x := by
  simp [repetitionCode]

/-- The single-parity-check code is the kernel of the coordinate-sum map. -/
def singleParityCheckCode [Semiring R] [Fintype ι] : Submodule R (ι → R) :=
  LinearMap.ker (∑ i, LinearMap.proj i)

/-- Membership in the single-parity-check code means having coordinate sum zero. -/
@[simp]
theorem mem_singleParityCheckCode [Semiring R] [Fintype ι] {x : ι → R} :
    x ∈ singleParityCheckCode R ι ↔ ∑ i, x i = 0 := by
  simp [singleParityCheckCode, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]

variable {R ι} in
/-- The difference of two coordinate vectors has coordinate sum zero. -/
theorem single_sub_single_mem_singleParityCheckCode [Ring R] [Fintype ι] [DecidableEq ι]
    (i j : ι) : (Pi.single i 1 - Pi.single j 1 : ι → R) ∈ singleParityCheckCode R ι := by
  simp [mem_singleParityCheckCode, sum_sub_distrib]

/-- The single-parity-check code is the kernel of the sum of the coordinates in the standard
basis. -/
theorem singleParityCheckCode_eq_ker_sumCoords [Semiring R] [Fintype ι] :
    singleParityCheckCode R ι = LinearMap.ker (Pi.basisFun R ι).sumCoords := by
  ext x
  rw [mem_singleParityCheckCode, LinearMap.mem_ker, Module.Basis.coe_sumCoords_of_fintype]
  simp

variable {ι} in
/-- The differences `e_i - e_q` of coordinate vectors, for a fixed coordinate `q`, span the
single-parity-check code. -/
theorem span_range_single_sub_single [Ring R] [Fintype ι] [DecidableEq ι] (q : ι) :
    Submodule.span R (Set.range fun i ↦ (Pi.single i 1 - Pi.single q 1 : ι → R)) =
      singleParityCheckCode R ι := by
  simpa [singleParityCheckCode_eq_ker_sumCoords] using
    ((Pi.basisFun R ι).ker_sumCoords_eq_span q).symm

/-- If `d = #ι * r` whenever `ι` is nonempty, there is a permutation-equivariant family
of parity-check words `f i` such that `d • u = ∑ i, u i • f i` for every parity-check word `u`. -/
theorem exists_smul_eq_sum_smul_singleParityCheckCode [CommRing R] [Fintype ι] (d r : R)
    (hd : Nonempty ι → Fintype.card ι * r = d) :
    ∃ f : ι → ι → R, (∀ i, f i ∈ singleParityCheckCode R ι) ∧
      (∀ (σ : Equiv.Perm ι) i, f (σ i) ∘ σ = f i) ∧
      ∀ u ∈ singleParityCheckCode R ι, d • u = ∑ i, u i • f i := by
  classical
  refine ⟨fun i ↦ Pi.single i d - fun _ ↦ r, ?_, ?_, ?_⟩
  · intro i
    simp [mem_singleParityCheckCode, sum_sub_distrib, hd ⟨i⟩]
  · intro σ i
    ext j
    simp [Pi.single_apply]
  · intro u hu
    ext j
    rw [mem_singleParityCheckCode] at hu
    simp [Pi.single_apply, mul_sub, sum_sub_distrib, ← sum_mul, hu, mul_comm d]

/-- With at least three coordinates, the pointwise product of three parity-check words
can be any prescribed coordinate vector. -/
theorem exists_mem_singleParityCheckCode_mul_mul_eq_single [Ring R] [Fintype ι] [DecidableEq ι]
    (h : 2 < Fintype.card ι) (a : ι) :
    ∃ u ∈ singleParityCheckCode R ι, ∃ v ∈ singleParityCheckCode R ι,
      ∃ w ∈ singleParityCheckCode R ι,
        ∀ i, u i * v i * w i = (Pi.single a 1 : ι → R) i := by
  obtain ⟨b, -, c, -, hb, hc, hbc⟩ := exists_mem_notMem_ne_of_card_add_one_lt_card
    (s := {a}) (t := univ) (by simpa using h)
  simp only [mem_singleton] at hb hc
  refine ⟨_, single_sub_single_mem_singleParityCheckCode a b, _,
    single_sub_single_mem_singleParityCheckCode a b, _,
    single_sub_single_mem_singleParityCheckCode a c, fun i ↦ ?_⟩
  by_cases hi : i = a
  · simp [hi, hb, hc]
  · by_cases hib : i = b
    · simp [hib, hb, hbc]
    · simp [hi, hib]

/-- With at most one coordinate, the single-parity-check code is zero. Lower priority lets
`singleParityCheckCode_eq_top_of_isEmpty` retain the normal form for an empty index type. -/
@[simp low]
theorem singleParityCheckCode_eq_bot_of_subsingleton [Semiring R] [Fintype ι] [Subsingleton ι] :
    singleParityCheckCode R ι = ⊥ := by
  ext u
  simp only [mem_singleParityCheckCode, Submodule.mem_bot]
  constructor
  · intro hu
    ext i
    rwa [Fintype.sum_subsingleton _ i] at hu
  · rintro rfl
    simp

variable {R ι} in
/-- A word in the single-parity-check code with at most one coordinate is zero. -/
theorem eq_zero_of_mem_singleParityCheckCode [Semiring R] [Fintype ι] [Subsingleton ι]
    {u : ι → R} (hu : u ∈ singleParityCheckCode R ι) : u = 0 := by
  simpa only [singleParityCheckCode_eq_bot_of_subsingleton, Submodule.mem_bot] using hu

/-- The dual of the repetition code is the single-parity-check code. -/
@[simp]
theorem euclideanDual_repetitionCode [CommSemiring R] [Fintype ι] :
    Submodule.euclideanDual (repetitionCode R ι) = singleParityCheckCode R ι := by
  ext y
  simp only [Submodule.mem_euclideanDual, mem_repetitionCode, mem_singleParityCheckCode]
  constructor
  · intro h
    simpa [dotProduct] using h (Function.const ι 1) ⟨1, rfl⟩
  · rintro h _ ⟨a, rfl⟩
    simp [dotProduct, ← mul_sum, h]

/-- The dual of the single-parity-check code over a field is the repetition code. -/
@[simp]
theorem euclideanDual_singleParityCheckCode [Field R] [Fintype ι] :
    Submodule.euclideanDual (singleParityCheckCode R ι) = repetitionCode R ι := by
  rw [← euclideanDual_repetitionCode, Submodule.euclideanDual_euclideanDual]

/-- With no coordinates, the repetition code is zero. -/
@[simp]
theorem repetitionCode_eq_bot_of_isEmpty [Semiring R] [IsEmpty ι] : repetitionCode R ι = ⊥ :=
  Subsingleton.elim _ _

/-- With no coordinates, the parity-check code is the whole word space. -/
@[simp]
theorem singleParityCheckCode_eq_top_of_isEmpty [Semiring R] [Fintype ι] [IsEmpty ι] :
    singleParityCheckCode R ι = ⊤ :=
  Subsingleton.elim _ _

/-- A positive-length repetition code has as many words as its alphabet. -/
@[simp↓]
theorem natCard_repetitionCode [Semiring R] [Nonempty ι] :
    Nat.card (repetitionCode R ι) = Nat.card R := by
  unfold repetitionCode
  exact Nat.card_range_of_injective (Function.const_injective (α := ι) (β := R))

/-- Over a finite field, the parity-check code has `q^(n - 1)` words, including at length zero. -/
@[simp↓]
theorem natCard_singleParityCheckCode [Field R] [Finite R] [Fintype ι] :
    Nat.card (singleParityCheckCode R ι) = Nat.card R ^ (Fintype.card ι - 1) := by
  cases isEmpty_or_nonempty ι with
  | inl hι => simp [Fintype.card_eq_zero]
  | inr hι =>
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := R))
    rw [mul_pow_sub_one (ne_of_gt (Fintype.card_pos))]
    simpa only [natCard_repetitionCode, euclideanDual_repetitionCode] using
      Submodule.natCard_mul_natCard_euclideanDual (repetitionCode R ι)

/-- Over a division ring, and more generally over a ring with the strong rank condition, the
parity-check code has dimension `n - 1` at length `n`, including at length zero, where the
natural-number subtraction gives dimension zero. -/
@[simp]
theorem finrank_singleParityCheckCode [Ring R] [StrongRankCondition R] [Fintype ι] :
    Module.finrank R (singleParityCheckCode R ι) = Fintype.card ι - 1 := by
  cases isEmpty_or_nonempty ι with
  | inl hι => simp [Fintype.card_eq_zero, Module.finrank_zero_of_subsingleton]
  | inr hι =>
    obtain ⟨q⟩ := hι
    classical
    rw [singleParityCheckCode_eq_ker_sumCoords,
      Module.finrank_eq_card_basis ((Pi.basisFun R ι).sumCoordsKerBasis q),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end TauCeti
