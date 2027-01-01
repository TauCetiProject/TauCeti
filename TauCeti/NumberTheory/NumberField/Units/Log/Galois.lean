/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Logarithms of Galois conjugates of units

The logarithms of the absolute values of the Galois conjugates of a unit sum to zero.
If all of them vanish and the field is totally real, the unit is `1` or `-1`.

## Main results

* `TauCeti.NumberField.Units.sum_log_norm_algEquiv_eq_zero`: the sum over the Galois group vanishes.
* `TauCeti.NumberField.Units.eq_one_or_neg_one_of_forall_log_norm_algEquiv_eq_zero`: a unit with
  all logarithmic conjugates zero is `±1`.
-/

public section

open NumberField

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm of the absolute value of a conjugate of a unit is additive in the unit. -/
theorem log_norm_algEquiv_mul (φ : K →+* ℂ) (g : K ≃ₐ[ℚ] K) (v w : (𝓞 K)ˣ) :
    Real.log ‖φ (g ((v * w : (𝓞 K)ˣ) : K))‖ =
      Real.log ‖φ (g (v : K))‖ + Real.log ‖φ (g (w : K))‖ := by
  simp only [NumberField.Units.coe_mul, map_mul, norm_mul]
  exact Real.log_mul (by simp) (by simp)

/-- The logarithm of the absolute value of a conjugate turns finite products of units into sums. -/
theorem log_norm_algEquiv_prod (φ : K →+* ℂ) (g : K ≃ₐ[ℚ] K) {α : Type*} (s : Finset α)
    (v : α → (𝓞 K)ˣ) :
    Real.log ‖φ (g ((∏ i ∈ s, v i : (𝓞 K)ˣ) : K))‖ =
      ∑ i ∈ s, Real.log ‖φ (g (v i : K))‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_norm_algEquiv_mul, ih]

/-- In a Galois number field, the logarithms of the absolute values of all Galois conjugates of
a unit sum to zero. -/
theorem sum_log_norm_algEquiv_eq_zero [IsGalois ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    (φ : K →+* ℂ) (v : (𝓞 K)ˣ) :
    ∑ g : K ≃ₐ[ℚ] K, Real.log ‖φ (g (v : K))‖ = 0 := by
  obtain rfl : ‹Fintype (K ≃ₐ[ℚ] K)› = AlgEquiv.fintype ℚ K := Subsingleton.elim _ _
  rw [← Real.log_prod (fun g _ ↦ by simp), ← norm_prod, ← map_prod]
  rw [← Algebra.norm_eq_prod_automorphisms ℚ (v : K)]
  rcases (abs_eq zero_le_one).1 (NumberField.Units.norm K v) with h | h <;> rw [h] <;> simp

/-- In a totally real Galois number field, a unit all of whose Galois conjugates have absolute
value one is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_forall_log_norm_algEquiv_eq_zero [IsGalois ℚ K] [IsTotallyReal K]
    (φ : K →+* ℂ) (v : (𝓞 K)ˣ)
    (hv : ∀ g : K ≃ₐ[ℚ] K, Real.log ‖φ (g (v : K))‖ = 0) : v = 1 ∨ v = -1 := by
  classical
  let e : (K ≃ₐ[ℚ] K) → (K →+* ℂ) := fun g ↦ φ.comp g.toRingHom
  have he : Function.Injective e := by
    intro g h H
    ext x
    apply φ.injective
    exact DFunLike.congr_fun H x
  have hc : Nat.card (K ≃ₐ[ℚ] K) = Nat.card (K →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  have hs := ((Nat.bijective_iff_injective_and_card e).2 ⟨he, hc⟩).2
  have : IsSemireal K := isSemireal_of_isTotallyReal K
  suffices h : v ∈ NumberField.Units.torsion K from
    torsion_eq_one_or_neg_one_of_isSemireal ⟨v, h⟩
  rw [NumberField.Units.mem_torsion]
  intro w
  obtain ⟨g, hg⟩ := hs w.embedding
  have h := hv g
  have hnorm : ‖φ (g (v : K))‖ = 1 := by
    have hpos : 0 < ‖φ (g (v : K))‖ := by simp
    have hex := congrArg Real.exp h
    simpa [Real.exp_log hpos] using hex
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply, ← hg]
  exact hnorm

end TauCeti.NumberField.Units
