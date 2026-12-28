/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Primitive elements over a subfield that dominate at one infinite place

Let `K` be a number field, `φ : K →+* ℂ` a complex embedding with infinite place `w₀`, and `k` a
subfield of `K`. An element `α` of `K` that is strictly larger at `w₀` than at every other infinite
place generates `K` over `k`, provided `φ` does not send `k` into `ℝ` unless `w₀` is real.

Indeed, a `k`-embedding `ψ : K → ℂ` (with `ℂ` a `k`-algebra through `φ`) taking the value `φ α` at
`α` defines an infinite place at which `α` is as large as at `w₀`, so it defines `w₀` and is either
`φ` or its complex conjugate. The conjugate agrees with `φ` on `k` only if `φ (k) ⊆ ℝ`, which the
hypothesis excludes when `w₀` is complex, while for `w₀` real the conjugate is `φ` itself. So `φ`
is the only such embedding, and `α` is a primitive element of `K / k`.

Over `k = ℚ` Mathlib has a variant, `NumberField.is_primitive_element_of_infinitePlace_lt`, for
algebraic integers smaller than `1` away from `w₀`, which uses a bound on the real part at a complex
`w₀` in place of the condition on `k`; the proof here adapts Mathlib's to the base `k`. The present
form is what makes a small algebraic integer a generator over an imaginary subfield such as `ℚ(i)`.

## Main results

* `TauCeti.NumberField.adjoin_simple_eq_top_of_forall_infinitePlace_lt`: if `w α < w₀ α` at every
  infinite place `w ≠ w₀`, then `k⟮α⟯ = ⊤`.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **A primitive element over a subfield, from one dominant infinite place.** Let `φ : K →+* ℂ`
define the infinite place `w₀ = mk φ`, and let `k` be a subfield of `K` such that `φ` sends some
element of `k` off the real line unless `w₀` is real. If `α ∈ K` has `w α < w₀ α` at every infinite
place `w ≠ w₀`, then `α` generates `K` over `k`. The condition on `k` cannot be dropped:
`ℚ(√-5)` has a single infinite place, which is complex, so every `α` satisfies the domination
condition, yet `2` does not generate `ℚ(√-5)` over `ℚ`. -/
theorem adjoin_simple_eq_top_of_forall_infinitePlace_lt (φ : K →+* ℂ) (k : IntermediateField ℚ K)
    (hk : ¬(InfinitePlace.mk φ).IsReal → ∃ x ∈ k, (φ x).im ≠ 0) {α : K}
    (hα : ∀ w : InfinitePlace K, w ≠ InfinitePlace.mk φ → w α < InfinitePlace.mk φ α) :
    IntermediateField.adjoin k {α} = ⊤ := by
  let : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  let φk : K →ₐ[k] ℂ := { φ with commutes' := fun _ ↦ rfl }
  rw [Field.primitive_element_iff_algHom_eq_of_eval k ℂ (fun _ ↦ IsAlgClosed.splits _) α φk]
  intro ψ hψ
  -- The embedding `ψ` defines the place `w₀`, since `α` is as large there as at `w₀`.
  have hmk : InfinitePlace.mk φ = InfinitePlace.mk (ψ : K →+* ℂ) := by
    by_contra hne
    have h := hα _ (Ne.symm hne)
    rw [apply, apply] at h
    exact h.ne (congrArg norm hψ).symm
  refine AlgHom.toRingHom_injective ?_
  rcases mk_eq_iff.mp hmk with h | h
  · exact h
  · by_cases hw : (InfinitePlace.mk φ).IsReal
    · rwa [isReal_iff.mp (isReal_mk_iff.mp hw)] at h
    · -- The conjugate of `φ` agrees with `φ` on `k`, so `φ` maps `k` into `ℝ`.
      obtain ⟨x, hx, him⟩ := hk hw
      have hx' : (ψ : K →+* ℂ) x = φ x := ψ.commutes ⟨x, hx⟩
      rw [← h, conjugate_coe_eq] at hx'
      exact absurd (Complex.conj_eq_iff_im.mp hx') him

end TauCeti.NumberField
