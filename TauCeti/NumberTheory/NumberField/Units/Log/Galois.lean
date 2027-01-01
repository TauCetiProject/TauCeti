/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Ideal.Norm
import Mathlib.Algebra.Ring.Semireal.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Logarithms of embeddings and Galois conjugates of units

The logarithms of the absolute values of a unit under all complex embeddings sum to zero.
If all of them vanish and the field is totally real, the unit is `1` or `-1`. In a Galois number
field these statements can be indexed by the Galois group.

## Main results

* `TauCeti.NumberField.Units.sum_log_norm_embeddings_eq_zero`: the sum over all complex embeddings
  vanishes.
* `TauCeti.NumberField.Units.eq_one_or_neg_one_of_forall_log_norm_embeddings_eq_zero`: a unit with
  all logarithmic embeddings zero is `±1`.
* `TauCeti.NumberField.Units.sum_log_norm_algEquiv_eq_zero`: the sum over the Galois group vanishes.
* `TauCeti.NumberField.Units.eq_one_or_neg_one_of_forall_log_norm_algEquiv_eq_zero`: the Galois
  form of the preceding criterion.
-/

public section

open NumberField

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K]

/-- The logarithm of the absolute value of an embedding of a unit is additive in the unit. -/
theorem log_norm_mul (φ : K →+* ℂ) (v w : (𝓞 K)ˣ) :
    Real.log ‖φ ((v * w : (𝓞 K)ˣ) : K)‖ =
      Real.log ‖φ (v : K)‖ + Real.log ‖φ (w : K)‖ := by
  simp only [NumberField.Units.coe_mul, map_mul, norm_mul]
  exact Real.log_mul (by simp) (by simp)

/-- The logarithm of the absolute value of an embedding turns finite products of units into
sums. -/
theorem log_norm_prod (φ : K →+* ℂ) {α : Type*} (s : Finset α) (v : α → (𝓞 K)ˣ) :
    Real.log ‖φ ((∏ i ∈ s, v i : (𝓞 K)ˣ) : K)‖ =
      ∑ i ∈ s, Real.log ‖φ (v i : K)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_norm_mul, ih]

variable [NumberField K]

/-- In a number field, the logarithms of the absolute values of a unit under all complex
embeddings sum to zero. -/
theorem sum_log_norm_embeddings_eq_zero (v : (𝓞 K)ˣ) :
    ∑ σ : K →+* ℂ, Real.log ‖σ (v : K)‖ = 0 := by
  rw [← Real.log_prod (fun σ _ ↦ by simp), ← norm_prod,
    ← TauCeti.NumberField.algebraMap_norm_eq_prod_embeddings]
  rcases (abs_eq zero_le_one).1 (NumberField.Units.norm K v) with h | h <;> rw [h] <;> simp

/-- In a totally real number field, a unit whose absolute value is one under every complex
embedding is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_forall_log_norm_embeddings_eq_zero [IsTotallyReal K]
    (v : (𝓞 K)ˣ) (hv : ∀ σ : K →+* ℂ, Real.log ‖σ (v : K)‖ = 0) : v = 1 ∨ v = -1 := by
  suffices h : v ∈ NumberField.Units.torsion K from
    torsion_eq_one_or_neg_one_of_isSemireal ⟨v, h⟩
  rw [NumberField.Units.mem_torsion]
  intro w
  have hpos : 0 < ‖w.embedding (v : K)‖ := by simp
  have hw : w (v : K) = ‖w.embedding (v : K)‖ := by
    calc w (v : K) = InfinitePlace.mk w.embedding (v : K) := by rw [InfinitePlace.mk_embedding]
      _ = ‖w.embedding (v : K)‖ := InfinitePlace.apply _ _
  rw [hw]
  simpa [Real.exp_log hpos] using congrArg Real.exp (hv w.embedding)

/-- In a Galois number field, the logarithms of the absolute values of all Galois conjugates of
a unit sum to zero. -/
theorem sum_log_norm_algEquiv_eq_zero [IsGalois ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    (φ : K →+* ℂ) (v : (𝓞 K)ˣ) :
    ∑ g : K ≃ₐ[ℚ] K, Real.log ‖φ (g (v : K))‖ = 0 := by
  obtain rfl : ‹Fintype (K ≃ₐ[ℚ] K)› = AlgEquiv.fintype ℚ K := Subsingleton.elim _ _
  rw [← Real.log_prod (fun g _ ↦ by simp), φ.prod_norm_automorphisms_eq_absNorm (v : 𝓞 K),
    Ideal.span_singleton_eq_top.2 v.isUnit, Ideal.absNorm_top, Nat.cast_one, Real.log_one]

/-- In a totally real Galois number field, a unit all of whose Galois conjugates have absolute
value one is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_forall_log_norm_algEquiv_eq_zero [IsGalois ℚ K] [IsTotallyReal K]
    (φ : K →+* ℂ) (v : (𝓞 K)ˣ)
    (hv : ∀ g : K ≃ₐ[ℚ] K, Real.log ‖φ (g (v : K))‖ = 0) : v = 1 ∨ v = -1 := by
  apply eq_one_or_neg_one_of_forall_log_norm_embeddings_eq_zero v
  intro σ
  let e : (K ≃ₐ[ℚ] K) → (K →+* ℂ) := fun g ↦ φ.comp (g : K →+* K)
  have he : Function.Injective e := by
    intro a b h
    ext x
    exact φ.injective (DFunLike.congr_fun h x)
  have hc : Nat.card (K ≃ₐ[ℚ] K) = Nat.card (K →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card (α := K →+* ℂ),
      NumberField.Embeddings.card]
  obtain ⟨g, rfl⟩ := ((Nat.bijective_iff_injective_and_card e).2 ⟨he, hc⟩).2 σ
  exact hv g

end TauCeti.NumberField.Units
