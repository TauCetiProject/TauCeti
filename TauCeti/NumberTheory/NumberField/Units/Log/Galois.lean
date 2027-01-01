/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.Ideal.Norm
import Mathlib.Algebra.Ring.Semireal.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Logarithms of embeddings and Galois conjugates of units

The logarithms of the absolute values of a unit under all Galois conjugates sum to zero.
If the logarithms vanish under all complex embeddings, the unit is torsion. In a semireal
field this implies the unit is `1` or `-1`. For a Galois extension these criteria can also be
tested on the conjugates under any one complex embedding.

## Main results

* `TauCeti.NumberField.Units.mem_torsion_of_forall_log_norm_embeddings_eq_zero`:
  vanishing under every complex embedding implies torsion.
* `TauCeti.NumberField.Units.mem_torsion_of_forall_log_norm_algEquiv_eq_zero`:
  vanishing under all Galois conjugates implies torsion.
* `TauCeti.NumberField.Units.sum_log_norm_algEquiv_eq_zero`:
  the sum over the Galois group vanishes.
-/

public section

open NumberField

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K]

/-- The logarithm of the absolute value of an embedding turns finite products of units into
sums. -/
theorem log_norm_prod (φ : K →+* ℂ) {α : Type*} (s : Finset α) (v : α → (𝓞 K)ˣ) :
    Real.log ‖φ ((∏ i ∈ s, v i : (𝓞 K)ˣ) : K)‖ =
      ∑ i ∈ s, Real.log ‖φ (v i : K)‖ := by
  let f : (𝓞 K)ˣ →* ℂ := φ.toMonoidHom.comp
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom _))
  change Real.log ‖f (∏ i ∈ s, v i)‖ = ∑ i ∈ s, Real.log ‖f (v i)‖
  rw [map_prod, norm_prod, Real.log_prod (fun i _ ↦ by simp [f])]

variable [NumberField K]

/-- A unit whose absolute value is one under every complex embedding is torsion. -/
theorem mem_torsion_of_forall_log_norm_embeddings_eq_zero
    (v : (𝓞 K)ˣ) (hv : ∀ σ : K →+* ℂ, Real.log ‖σ (v : K)‖ = 0) :
    v ∈ NumberField.Units.torsion K := by
  rw [NumberField.Units.mem_torsion]
  intro w
  rw [← w.norm_embedding_eq]
  exact Real.eq_one_of_pos_of_log_eq_zero (by simp) (hv w.embedding)

/-- In a semireal number field, a unit whose absolute value is one under every complex
embedding is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_forall_log_norm_embeddings_eq_zero [IsSemireal K]
    (v : (𝓞 K)ˣ) (hv : ∀ σ : K →+* ℂ, Real.log ‖σ (v : K)‖ = 0) : v = 1 ∨ v = -1 :=
  torsion_eq_one_or_neg_one_of_isSemireal
    ⟨v, mem_torsion_of_forall_log_norm_embeddings_eq_zero v hv⟩

/-- In a Galois number field, the logarithms of the absolute values of all Galois conjugates of
a unit sum to zero. -/
theorem sum_log_norm_algEquiv_eq_zero [IsGalois ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    (φ : K →+* ℂ) (v : (𝓞 K)ˣ) :
    ∑ g : K ≃ₐ[ℚ] K, Real.log ‖φ (g (v : K))‖ = 0 := by
  obtain rfl : ‹Fintype (K ≃ₐ[ℚ] K)› = AlgEquiv.fintype ℚ K := Subsingleton.elim _ _
  rw [← Real.log_prod (fun g _ ↦ by simp), φ.prod_norm_automorphisms_eq_absNorm (v : 𝓞 K),
    Ideal.span_singleton_eq_top.2 v.isUnit, Ideal.absNorm_top, Nat.cast_one, Real.log_one]

/-- In a Galois number field, a unit all of whose Galois conjugates have absolute
value one at a fixed complex embedding is torsion. -/
theorem mem_torsion_of_forall_log_norm_algEquiv_eq_zero [IsGalois ℚ K]
    (φ : K →+* ℂ) (v : (𝓞 K)ˣ)
    (hv : ∀ g : K ≃ₐ[ℚ] K, Real.log ‖φ (g (v : K))‖ = 0) :
    v ∈ NumberField.Units.torsion K := by
  apply mem_torsion_of_forall_log_norm_embeddings_eq_zero v
  intro σ
  obtain ⟨g, rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (k := ℚ) φ σ (Subsingleton.elim _ _)
  exact hv g.symm

/-- In a semireal Galois number field, a unit all of whose Galois conjugates have absolute
value one at a fixed complex embedding is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_forall_log_norm_algEquiv_eq_zero [IsGalois ℚ K] [IsSemireal K]
    (φ : K →+* ℂ) (v : (𝓞 K)ˣ)
    (hv : ∀ g : K ≃ₐ[ℚ] K, Real.log ‖φ (g (v : K))‖ = 0) : v = 1 ∨ v = -1 :=
  torsion_eq_one_or_neg_one_of_isSemireal
    ⟨v, mem_torsion_of_forall_log_norm_algEquiv_eq_zero φ v hv⟩

end TauCeti.NumberField.Units
