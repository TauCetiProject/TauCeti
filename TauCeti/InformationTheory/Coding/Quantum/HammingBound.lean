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
public import TauCeti.InformationTheory.Coding.Quantum.Weight
public import TauCeti.InformationTheory.Hamming.Ball

/-!
# The quantum Hamming bound

A quantum code `Q` on `n` qubits is **nondegenerate** for the Pauli errors of weight at most `t`
when the translates `X(a) Z(b) • Q` for the Pauli operators of weight at most `t` are linearly
independent: a sum `∑ X(a) Z(b) • ψ_{a,b}` with `ψ_{a,b} ∈ Q` vanishes only when every
`ψ_{a,b}` is zero. It then has at most `2^n / ∑_{j ≤ t} (n choose j) 3^j` dimensions, the
quantum Hamming bound.

## Main definitions

* `Submodule.IsNondegenerate Q t`: the code `Q` is nondegenerate for Pauli errors of weight at
  most `t`.

## Main results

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

variable {n : ℕ}

/-- The code `Q` is nondegenerate for the Pauli errors of weight at most `t` when a sum of
`X(a) Z(b) • ψ_{a,b}` over these errors and `ψ_{a,b} ∈ Q` vanishes only when every `ψ_{a,b}`
is zero. -/
def IsNondegenerate (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)) (t : ℕ) : Prop :=
  ∀ ψ : (Fin n → ZMod 2) × (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℂ, (∀ v, ψ v ∈ Q) →
    ∑ v ∈ Finset.univ.filter (fun v : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        TauCeti.pauliWeight v.1 v.2 ≤ t), TauCeti.pauliOp v.1 v.2 *ᵥ ψ v = 0 →
      ∀ v : (Fin n → ZMod 2) × (Fin n → ZMod 2), TauCeti.pauliWeight v.1 v.2 ≤ t → ψ v = 0

/-- There are `∑_{j ≤ t} (n choose j) 3^j` Pauli labels `(a, b)` of weight at most `t`. -/
private lemma card_pauliWeight_le (n t : ℕ) :
    Fintype.card {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} =
      ∑ j ∈ Finset.range (t + 1), n.choose j * 3 ^ j := by
  classical
  let e : {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) //
      TauCeti.pauliWeight v.1 v.2 ≤ t} ≃
      {w : Fin n → ZMod 2 × ZMod 2 // hammingDist (0 : Fin n → ZMod 2 × ZMod 2) w ≤ t} :=
  { toFun := fun v ↦ ⟨fun i ↦ (v.val.1 i, v.val.2 i), by
      simpa [hammingDist_zero_left, TauCeti.pauliWeight_eq_hammingNorm] using v.property⟩
    invFun := fun w ↦ ⟨(fun i ↦ (w.val i).1, fun i ↦ (w.val i).2), by
      simpa [TauCeti.pauliWeight_eq_hammingNorm, hammingDist_zero_left] using w.property⟩
    left_inv := fun v ↦ by
      apply Subtype.ext
      exact Prod.ext (funext fun i ↦ rfl) (funext fun i ↦ rfl)
    right_inv := fun w ↦ by
      apply Subtype.ext
      funext i
      rfl }
  calc
    Fintype.card {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) //
        TauCeti.pauliWeight v.1 v.2 ≤ t} =
        Fintype.card {w : Fin n → ZMod 2 × ZMod 2 //
          hammingDist (0 : Fin n → ZMod 2 × ZMod 2) w ≤ t} := Fintype.card_congr e
    _ = #{w : Fin n → ZMod 2 × ZMod 2 |
          hammingDist (0 : Fin n → ZMod 2 × ZMod 2) w ≤ t} := Fintype.card_subtype _
    _ = (Fintype.card (ZMod 2 × ZMod 2)).hammingBallVolume (Fintype.card (Fin n)) t :=
        TauCeti.card_hammingBall (x := 0) t
    _ = ∑ j ∈ Finset.range (t + 1), n.choose j * 3 ^ j := by
        rw [Nat.hammingBallVolume_def]
        simp [Fintype.card_prod, ZMod.card]

/-- The linear map sending a family of codewords indexed by Pauli labels of weight at most `t`
to the sum of their translated vectors. -/
private noncomputable def pauliSumLinearMap (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)) (t : ℕ) :
    (({v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} → Q) →ₗ[ℂ]
      ((Fin n → ZMod 2) → ℂ)) := by
  classical
  exact ∑ v : {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t},
    ((TauCeti.pauliOp v.val.1 v.val.2).mulVecLin.comp (Q.subtype.comp (LinearMap.proj v)))

/-- The value of `pauliSumLinearMap` on a family of codewords. -/
private theorem pauliSumLinearMap_apply (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)) (t : ℕ)
    (f : {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} → Q) :
    pauliSumLinearMap Q t f =
      ∑ v : {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t},
        TauCeti.pauliOp v.val.1 v.val.2 *ᵥ (f v : (Fin n → ZMod 2) → ℂ) := by
  classical
  simp [pauliSumLinearMap, LinearMap.sum_apply]

/-- The map `pauliSumLinearMap` is injective for a nondegenerate code. -/
private theorem pauliSumLinearMap_injective {Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)} {t : ℕ}
    (hQ : IsNondegenerate Q t) : Function.Injective (pauliSumLinearMap Q t) := by
  classical
  intro f g hfg
  have hzero : pauliSumLinearMap Q t (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  have hsum : pauliSumLinearMap Q t (f - g) =
      ∑ v : {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t},
        TauCeti.pauliOp v.val.1 v.val.2 *ᵥ ((f - g) v : (Fin n → ZMod 2) → ℂ) :=
    pauliSumLinearMap_apply Q t (f - g)
  let ψ : (Fin n → ZMod 2) × (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℂ := fun v ↦
    if hv : TauCeti.pauliWeight v.1 v.2 ≤ t then
      ((f - g) ⟨v, hv⟩ : (Fin n → ZMod 2) → ℂ)
    else 0
  have hψ : ∀ v, ψ v ∈ Q := by
    intro v
    by_cases hv : TauCeti.pauliWeight v.1 v.2 ≤ t
    · have hmem : ((f - g) ⟨v, hv⟩ : (Fin n → ZMod 2) → ℂ) ∈ Q := ((f - g) ⟨v, hv⟩).property
      simpa [ψ, hv] using hmem
    · simp [ψ, hv]
  have hfilter : ∑ v ∈ Finset.univ.filter (fun v : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      TauCeti.pauliWeight v.1 v.2 ≤ t),
        TauCeti.pauliOp v.1 v.2 *ᵥ ψ v =
      ∑ v : {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t},
        TauCeti.pauliOp v.val.1 v.val.2 *ᵥ ((f - g) v : (Fin n → ZMod 2) → ℂ) := by
    rw [← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [ψ, x.property]
  have hzero' : ∑ v ∈ Finset.univ.filter (fun v : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      TauCeti.pauliWeight v.1 v.2 ≤ t),
        TauCeti.pauliOp v.1 v.2 *ᵥ ψ v = 0 := by
    rw [hfilter, ← hsum, hzero]
  have hψzero := hQ ψ hψ hzero'
  have hsub : f - g = 0 := by
    funext v
    have h := hψzero v.val v.property
    simp [ψ, v.property] at h
    simpa using Subtype.ext h
  exact sub_eq_zero.mp hsub

/-- **The quantum Hamming bound**: a code `Q` of dimension `dim Q` that is nondegenerate for
the Pauli errors of weight at most `t` satisfies
`dim Q * ∑_{j ≤ t} (n choose j) 3^j ≤ 2^n`. -/
theorem finrank_mul_sum_le_of_isNondegenerate
    {Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)} {t : ℕ} (hQ : IsNondegenerate Q t) :
    finrank ℂ Q * ∑ j ∈ Finset.range (t + 1), n.choose j * 3 ^ j ≤ 2 ^ n := by
  classical
  let S := {v : (Fin n → ZMod 2) × (Fin n → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t}
  have hle : finrank ℂ (S → Q) ≤ finrank ℂ ((Fin n → ZMod 2) → ℂ) :=
    LinearMap.finrank_le_finrank_of_injective (pauliSumLinearMap_injective (Q := Q) hQ)
  have hpi : finrank ℂ (S → Q) = Fintype.card S * finrank ℂ Q := by
    rw [Module.finrank_pi_fintype]
    simp [Finset.sum_const]
  rw [hpi, Module.finrank_fintype_fun_eq_card] at hle
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  rw [show Fintype.card S = ∑ j ∈ Finset.range (t + 1), n.choose j * 3 ^ j from
    card_pauliWeight_le n t] at hle
  simpa [mul_comm] using hle

end Submodule
