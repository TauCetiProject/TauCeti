/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Quantum.Pauli
import TauCeti.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming.Ball

/-!
# The weight of a Pauli operator

The weight of the Pauli operator `X(a) Z(b)` on qubits indexed by `ι` is the number of qubits `i`
with `a i ≠ 0` or `b i ≠ 0`, the qubits on which it does not act as the identity. It is the
Hamming weight of the word `i ↦ (a i, b i)` over the alphabet `ZMod 2 × ZMod 2`, not the sum of
the Hamming weights of `a` and `b`: on one qubit, `X(1) Z(1)` has weight `1`.

## Main definitions

* `TauCeti.pauliWeight a b`: the weight of `X(a) Z(b)`.

## Main statements

* `TauCeti.pauliWeight_eq_hammingNorm`: the weight is the Hamming weight of `i ↦ (a i, b i)`.
* `TauCeti.pauliWeight_eq_zero_iff`, `TauCeti.pauliWeight_le_card`: the weight is zero exactly for
  the identity, and is at most the number of qubits.
* `TauCeti.exists_eq_zero_or_single_of_pauliWeight_eq_one`: a weight-`1` Pauli label pair is
  supported on a single qubit.
* `TauCeti.pauliWeight_le_card_of_forall_notMem`: a Pauli operator supported in a set `A` of
  qubits has weight at most `|A|`.
* `TauCeti.pauliWeight_add_le`: the weight of `X(a + a') Z(b + b')`, which is the product of
  `X(a) Z(b)` and `X(a') Z(b')` up to a sign, is at most the sum of their weights.
* `TauCeti.exists_pauliOp_eq_smul_mul_of_pauliWeight_le_add`: a Pauli operator of weight at most
  `t₁ + t₂` is, up to a sign, the product of one of weight at most `t₁` and one of weight at most
  `t₂`.
* `TauCeti.card_pauliWeight_le_eq_sum`: on `n` qubits there are `∑_{j ≤ t} (n choose j) 3^j`
  Pauli labels `(a, b)` of weight at most `t`.

## References

* Daniel Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010); arXiv:0904.2557v1.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The weight of the Pauli operator `X(a) Z(b)`: the number of qubits `i` with `a i ≠ 0` or
`b i ≠ 0`. -/
def pauliWeight (a b : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0).card

/-- The defining formula of `TauCeti.pauliWeight`. -/
theorem pauliWeight_def (a b : ι → ZMod 2) :
    pauliWeight a b = (Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0).card := by
  rw [pauliWeight]

/-- The weight of `X(a) Z(b)` is the Hamming weight of the word `i ↦ (a i, b i)`. -/
theorem pauliWeight_eq_hammingNorm (a b : ι → ZMod 2) :
    pauliWeight a b = hammingNorm fun i ↦ (a i, b i) := by
  simp only [pauliWeight_def, hammingNorm, ne_eq, Prod.mk_eq_zero, not_and_or]

/-- The weight of `X(a) Z(b)` is zero exactly when `a = 0` and `b = 0`. -/
@[simp]
theorem pauliWeight_eq_zero_iff {a b : ι → ZMod 2} : pauliWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [pauliWeight_eq_hammingNorm, hammingNorm_eq_zero]
  simp [funext_iff, forall_and]

/-- A weight-`1` Pauli label pair `(a, b)` is supported on a single qubit `p`. -/
theorem exists_eq_zero_or_single_of_pauliWeight_eq_one [DecidableEq ι] {a b : ι → ZMod 2}
    (hab : pauliWeight a b = 1) :
    ∃ p : ι, (a = 0 ∨ a = Pi.single p 1) ∧ (b = 0 ∨ b = Pi.single p 1) := by
  rw [pauliWeight_eq_hammingNorm, hammingNorm_eq_one_iff_exists_eq_single] at hab
  obtain ⟨p, ⟨x, y⟩, -, hxy⟩ := hab
  refine ⟨p, ?_, ?_⟩
  · have ha : a = Pi.single p x := funext fun q => by
      have := congrArg Prod.fst (congrFun hxy q)
      by_cases hq : q = p
      · subst hq; simpa using this
      · simpa [hq] using this
    fin_cases x
    · exact Or.inl (by rw [ha]; exact Pi.single_zero p)
    · exact Or.inr ha
  · have hb : b = Pi.single p y := funext fun q => by
      have := congrArg Prod.snd (congrFun hxy q)
      by_cases hq : q = p
      · subst hq; simpa using this
      · simpa [hq] using this
    fin_cases y
    · exact Or.inl (by rw [hb]; exact Pi.single_zero p)
    · exact Or.inr hb

/-- The identity `X(0) Z(0)` has weight zero. -/
theorem pauliWeight_zero_zero : pauliWeight (0 : ι → ZMod 2) 0 = 0 :=
  pauliWeight_eq_zero_iff.2 ⟨rfl, rfl⟩

/-- The weight of a Pauli operator is at most the number of qubits. -/
theorem pauliWeight_le_card (a b : ι → ZMod 2) : pauliWeight a b ≤ Fintype.card ι := by
  rw [pauliWeight_eq_hammingNorm]
  exact hammingNorm_le_card_fintype

/-- The weight of the pure X operator `X(a) Z(0)` is the Hamming weight of `a`. -/
@[simp]
theorem pauliWeight_zero_right (a : ι → ZMod 2) : pauliWeight a 0 = hammingNorm a := by
  simp [pauliWeight_def, hammingNorm]

/-- The weight of the pure Z operator `X(0) Z(b)` is the Hamming weight of `b`. -/
@[simp]
theorem pauliWeight_zero_left (b : ι → ZMod 2) : pauliWeight 0 b = hammingNorm b := by
  simp [pauliWeight_def, hammingNorm]

/-- A Pauli operator `X(a) Z(b)` whose labels vanish outside a set `A` of qubits has weight at
most `|A|`. -/
theorem pauliWeight_le_card_of_forall_notMem {A : Finset ι} {a b : ι → ZMod 2}
    (h : ∀ i ∉ A, a i = 0 ∧ b i = 0) : pauliWeight a b ≤ A.card := by
  rw [pauliWeight_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  by_contra hiA
  simp_all

/-- The Hamming weight of `a` is at most the weight of `X(a) Z(b)`. -/
theorem hammingNorm_le_pauliWeight_left (a b : ι → ZMod 2) :
    hammingNorm a ≤ pauliWeight a b := by
  rw [pauliWeight_def, hammingNorm]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ↦ Or.inl)

/-- The Hamming weight of `b` is at most the weight of `X(a) Z(b)`. -/
theorem hammingNorm_le_pauliWeight_right (a b : ι → ZMod 2) :
    hammingNorm b ≤ pauliWeight a b := by
  rw [pauliWeight_def, hammingNorm]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ↦ Or.inr)

/-- The weight of `X(a + a') Z(b + b')` is at most the sum of the weights of `X(a) Z(b)` and
`X(a') Z(b')`. By `TauCeti.pauliOp_mul_pauliOp`, `X(a + a') Z(b + b')` is the product of these
two operators up to a sign, so this bounds the weight of the product. -/
theorem pauliWeight_add_le (a b a' b' : ι → ZMod 2) :
    pauliWeight (a + a') (b + b') ≤ pauliWeight a b + pauliWeight a' b' := by
  simpa only [pauliWeight_eq_hammingNorm, Pi.add_def, Prod.mk_add_mk] using
    hammingNorm_add_le (fun i ↦ (a i, b i)) fun i ↦ (a' i, b' i)

/-- If the weight of `X(a) Z(b)` is at most `t₁ + t₂`, then `a = a₁ + a₂` and `b = b₁ + b₂` with
`X(a₁) Z(b₁)` of weight at most `t₁` and `X(a₂) Z(b₂)` of weight at most `t₂`. -/
theorem exists_add_eq_and_pauliWeight_le_of_pauliWeight_le_add {a b : ι → ZMod 2} {t₁ t₂ : ℕ}
    (h : pauliWeight a b ≤ t₁ + t₂) :
    ∃ a₁ b₁ a₂ b₂ : ι → ZMod 2, a₁ + a₂ = a ∧ b₁ + b₂ = b ∧
      pauliWeight a₁ b₁ ≤ t₁ ∧ pauliWeight a₂ b₂ ≤ t₂ := by
  rw [pauliWeight_eq_hammingNorm] at h
  obtain ⟨y, z, hyz, hy, hz⟩ := exists_add_eq_and_hammingNorm_le_of_hammingNorm_le_add h
  refine ⟨fun i ↦ (y i).1, fun i ↦ (y i).2, fun i ↦ (z i).1, fun i ↦ (z i).2,
    funext fun i ↦ ?_, funext fun i ↦ ?_, ?_, ?_⟩
  · simpa using congr_arg Prod.fst (congr_fun hyz i)
  · simpa using congr_arg Prod.snd (congr_fun hyz i)
  · simpa only [pauliWeight_eq_hammingNorm, Prod.mk.eta] using hy
  · simpa only [pauliWeight_eq_hammingNorm, Prod.mk.eta] using hz

/-- A Pauli operator of weight at most `t₁ + t₂` is, up to a sign, the product of a Pauli operator
of weight at most `t₁` and a Pauli operator of weight at most `t₂`. -/
theorem exists_pauliOp_eq_smul_mul_of_pauliWeight_le_add [DecidableEq ι] {a b : ι → ZMod 2}
    {t₁ t₂ : ℕ} (h : pauliWeight a b ≤ t₁ + t₂) :
    ∃ a₁ b₁ a₂ b₂ : ι → ZMod 2, pauliWeight a₁ b₁ ≤ t₁ ∧ pauliWeight a₂ b₂ ≤ t₂ ∧
      pauliOp a b = (-1 : ℂ) ^ (b₁ ⬝ᵥ a₂).val • (pauliOp a₁ b₁ * pauliOp a₂ b₂) := by
  obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, h₁, h₂⟩ :=
    exists_add_eq_and_pauliWeight_le_of_pauliWeight_le_add h
  refine ⟨a₁, b₁, a₂, b₂, h₁, h₂, ?_⟩
  rw [pauliOp_mul_pauliOp, smul_smul, ← mul_pow]
  simp

/-- **The number of Pauli labels of bounded weight.** On `n` qubits there are
`∑_{j ≤ t} (n choose j) 3^j` pairs `(a, b)` for which `X(a) Z(b)` has weight at most `t`: the
words `i ↦ (a i, b i)` run through the Hamming ball of radius `t` about `0`. -/
theorem card_pauliWeight_le_eq_sum [DecidableEq ι] (t : ℕ) :
    Fintype.card {v : (ι → ZMod 2) × (ι → ZMod 2) // pauliWeight v.1 v.2 ≤ t} =
      ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j := by
  let e : {v : (ι → ZMod 2) × (ι → ZMod 2) // pauliWeight v.1 v.2 ≤ t} ≃
      {w : ι → ZMod 2 × ZMod 2 // hammingDist 0 w ≤ t} :=
    ((Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ZMod 2) fun _ ↦ ZMod 2).subtypeEquiv fun w ↦ by
      simp [hammingDist_zero_left, pauliWeight_eq_hammingNorm]).symm
  rw [Fintype.card_congr e, Fintype.card_subtype, card_hammingBall, Nat.hammingBallVolume_def]
  simp [Fintype.card_prod, ZMod.card]

end TauCeti
