/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.InformationTheory.Coding.Quantum.Weight
public import TauCeti.InformationTheory.Hamming.Ball

/-!
# The quantum Hamming bound

A quantum code `Q` on `n` qubits, indexed here by a finite type `ι` with `n` elements, is
**nondegenerate** for the Pauli errors of weight at most `t` when the translates `X(a) Z(b) • Q`
for the Pauli operators of weight at most `t` are linearly independent: a sum
`∑ X(a) Z(b) • ψ_{a,b}` with `ψ_{a,b} ∈ Q` vanishes only when every `ψ_{a,b}` is zero. It then
has at most `2^n / ∑_{j ≤ t} (n choose j) 3^j` dimensions, the quantum Hamming bound.

## Main definitions

* `Submodule.IsNondegenerate Q t`: the code `Q` is nondegenerate for Pauli errors of weight at
  most `t`.

## Main results

* `Submodule.isNondegenerate_iff_linearIndependent`: for a basis `ψ_i` of `Q`, nondegeneracy is
  the linear independence of the vectors `X(a) Z(b) ψ_i` over the Pauli operators of weight at
  most `t`.
* `Submodule.finrank_mul_sum_le_of_isNondegenerate`: the quantum Hamming bound
  `dim Q * ∑_{j ≤ t} (n choose j) 3^j ≤ 2^n` for a nondegenerate code.

## References

* Daniel Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010); arXiv:0904.2557v1,
  equation (35) and Theorem 4.
-/

public section

open Finset Matrix Module

namespace Submodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q Q' : Submodule ℂ ((ι → ZMod 2) → ℂ)}
  {t t' : ℕ}

/-- The code `Q` is nondegenerate for the Pauli errors of weight at most `t` when a sum of
`X(a) Z(b) • ψ_{a,b}` over these errors and `ψ_{a,b} ∈ Q` vanishes only when every `ψ_{a,b}`
is zero. -/
def IsNondegenerate (Q : Submodule ℂ ((ι → ZMod 2) → ℂ)) (t : ℕ) : Prop :=
  ∀ ψ : (ι → ZMod 2) × (ι → ZMod 2) → (ι → ZMod 2) → ℂ, (∀ v, ψ v ∈ Q) →
    ∑ v ∈ Finset.univ.filter (fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦
        TauCeti.pauliWeight v.1 v.2 ≤ t), TauCeti.pauliOp v.1 v.2 *ᵥ ψ v = 0 →
      ∀ v : (ι → ZMod 2) × (ι → ZMod 2), TauCeti.pauliWeight v.1 v.2 ≤ t → ψ v = 0

/-- The defining condition of `Submodule.IsNondegenerate`. -/
theorem isNondegenerate_iff : IsNondegenerate Q t ↔
    ∀ ψ : (ι → ZMod 2) × (ι → ZMod 2) → (ι → ZMod 2) → ℂ, (∀ v, ψ v ∈ Q) →
      ∑ v ∈ Finset.univ.filter (fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦
          TauCeti.pauliWeight v.1 v.2 ≤ t), TauCeti.pauliOp v.1 v.2 *ᵥ ψ v = 0 →
        ∀ v : (ι → ZMod 2) × (ι → ZMod 2), TauCeti.pauliWeight v.1 v.2 ≤ t → ψ v = 0 :=
  Iff.rfl

/-- A code nondegenerate for the Pauli errors of weight at most `t` is nondegenerate for those of
weight at most any `t' ≤ t`. -/
theorem IsNondegenerate.mono (hQ : IsNondegenerate Q t) (ht : t' ≤ t) :
    IsNondegenerate Q t' := by
  intro ψ hψ h0 v hv
  -- Extend the family by zero to the errors of weight between `t'` and `t`.
  have h := hQ (fun w ↦ if TauCeti.pauliWeight w.1 w.2 ≤ t' then ψ w else 0)
    (fun w ↦ by split_ifs <;> simp [hψ]) ?_ v (hv.trans ht)
  · simpa [hv] using h
  · refine Eq.trans ?_ h0
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : TauCeti.pauliWeight w.1 w.2 ≤ t'
    · simp [hw, hw.trans ht]
    · simp [hw]

/-- A subcode of a nondegenerate code is nondegenerate for the same errors. -/
theorem IsNondegenerate.of_le (hQ : IsNondegenerate Q t) (h : Q' ≤ Q) : IsNondegenerate Q' t :=
  fun ψ hψ ↦ hQ ψ fun v ↦ h (hψ v)

/-- Every code is nondegenerate for the errors of weight `0`: the only one is the identity. -/
@[simp]
theorem isNondegenerate_zero : IsNondegenerate Q 0 := by
  intro ψ _ h0 v hv
  have hfilter : Finset.univ.filter (fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦
      TauCeti.pauliWeight v.1 v.2 ≤ 0) = {0} := by
    ext w
    simp [Prod.ext_iff]
  obtain rfl : v = 0 := by simpa [Prod.ext_iff] using hv
  rw [hfilter, Finset.sum_singleton] at h0
  simpa using h0

/-- The code `Q` is nondegenerate for the Pauli errors of weight at most `t` exactly when the
linear map sending a family `(ψ_v)` in `Q`, indexed by the Pauli labels `v = (a, b)` of weight at
most `t`, to `∑ X(a) Z(b) ψ_v` is injective. -/
theorem isNondegenerate_iff_injective_lsum : IsNondegenerate Q t ↔
    Function.Injective (LinearMap.lsum ℂ
      (fun _ : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} ↦ Q) ℂ
      fun v ↦ (TauCeti.pauliOp v.val.1 v.val.2).mulVecLin ∘ₗ Q.subtype) := by
  rw [injective_iff_map_eq_zero, isNondegenerate_iff]
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, Matrix.mulVecLin_apply]
  constructor
  · intro hQ f hf
    -- Extend the family `f` by zero to all Pauli labels.
    let ψ : (ι → ZMod 2) × (ι → ZMod 2) → (ι → ZMod 2) → ℂ := fun v ↦
      if hv : TauCeti.pauliWeight v.1 v.2 ≤ t then f ⟨v, hv⟩ else 0
    have hψ (v) : ψ v ∈ Q := by
      by_cases hv : TauCeti.pauliWeight v.1 v.2 ≤ t <;> simp [ψ, hv]
    have hsum : ∑ v ∈ Finset.univ.filter (fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦
        TauCeti.pauliWeight v.1 v.2 ≤ t), TauCeti.pauliOp v.1 v.2 *ᵥ ψ v = 0 := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ, ← hf]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [ψ, v.property]
    funext v
    simpa [ψ, v.property] using hQ ψ hψ hsum v v.property
  · intro hinj ψ hψ h0 v hv
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ] at h0
    exact congrArg Subtype.val (congrFun (hinj (fun w ↦ ⟨ψ w, hψ w⟩) h0) ⟨v, hv⟩)

/-- For a basis `ψ_i` of `Q`, the code `Q` is nondegenerate for the Pauli errors of weight at most
`t` exactly when the vectors `X(a) Z(b) ψ_i`, over the Pauli operators of weight at most `t` and
the basis vectors, are linearly independent. -/
theorem isNondegenerate_iff_linearIndependent {κ : Type*} (b : Basis κ ℂ Q) :
    IsNondegenerate Q t ↔ LinearIndependent ℂ
      fun p : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} × κ ↦
        TauCeti.pauliOp p.1.val.1 p.1.val.2 *ᵥ (b p.2 : (ι → ZMod 2) → ℂ) := by
  let B := Pi.basis fun _ : {v : (ι → ZMod 2) × (ι → ZMod 2) //
    TauCeti.pauliWeight v.1 v.2 ≤ t} ↦ b
  rw [isNondegenerate_iff_injective_lsum, ← linearIndependent_equiv (Equiv.sigmaEquivProd _ _)]
  set L := LinearMap.lsum ℂ
    (fun _ : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} ↦ Q) ℂ
    fun v ↦ (TauCeti.pauliOp v.val.1 v.val.2).mulVecLin ∘ₗ Q.subtype with hL
  have hB : (fun p : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} × κ ↦
      TauCeti.pauliOp p.1.val.1 p.1.val.2 *ᵥ (b p.2 : (ι → ZMod 2) → ℂ)) ∘
        Equiv.sigmaEquivProd _ _ = L ∘ B := by
    funext p
    simp only [Function.comp_apply, B, Pi.basis_apply, hL, LinearMap.lsum_piSingle]
    simp
  rw [hB]
  exact ⟨fun h ↦ B.linearIndependent.map' L (LinearMap.ker_eq_bot.2 h),
    fun h ↦ LinearMap.injective_of_linearIndependent B.span_eq h⟩

omit [DecidableEq ι] in
/-- The equivalence between pairs of words and words of pairs identifies the Pauli labels of
weight at most `t` with the Hamming ball of radius `t` about `0`, so there are
`∑_{j ≤ t} (n choose j) 3^j` of them. -/
private lemma card_pauliWeight_le (t : ℕ)
    [Fintype {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t}] :
    Fintype.card {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} =
      ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j := by
  classical
  let e : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} ≃
      {w : ι → ZMod 2 × ZMod 2 // hammingDist 0 w ≤ t} :=
    ((Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ZMod 2) fun _ ↦ ZMod 2).subtypeEquiv fun w ↦ by
      simp [hammingDist_zero_left, TauCeti.pauliWeight_eq_hammingNorm]).symm
  rw [Fintype.card_congr e, Fintype.card_subtype, TauCeti.card_hammingBall,
    Nat.hammingBallVolume_def]
  simp [Fintype.card_prod, ZMod.card]

/-- **The quantum Hamming bound**: a code `Q` on `n` qubits that is nondegenerate for the Pauli
errors of weight at most `t` satisfies `dim Q * ∑_{j ≤ t} (n choose j) 3^j ≤ 2^n`. -/
theorem finrank_mul_sum_le_of_isNondegenerate (hQ : IsNondegenerate Q t) :
    finrank ℂ Q * ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j ≤
      2 ^ Fintype.card ι := by
  have hle := LinearMap.finrank_le_finrank_of_injective (isNondegenerate_iff_injective_lsum.1 hQ)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_pauliWeight_le,
    Module.finrank_fintype_fun_eq_card, smul_eq_mul, mul_comm] at hle
  simpa using hle

end Submodule
