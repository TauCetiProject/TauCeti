/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi

/-!
# Spanning by pure products on finite dependent function spaces

Let `Φ` be a finite index type, `α : Φ → Type*` a family of finite types, and `K` a commutative
semiring. If for each `τ : Φ` a set `S τ : Set (α τ → K)` spans `α τ → K`, then the set of pure
products `fun T ↦ ∏ τ, v τ (T τ)` with `v τ ∈ S τ` spans `(∀ τ, α τ) → K`.

## Main results

* `Submodule.span_setOf_pi_prod_eq_top`: if `Submodule.span K (S τ) = ⊤` for every `τ : Φ`, then
  the pure products `fun T ↦ ∏ τ, v τ (T τ)` with `v τ ∈ S τ` span `(∀ τ, α τ) → K`.
-/

public section

namespace Submodule

/-- If for each `τ` in a finite index type `Φ` a set `S τ` spans `α τ → K` (with each `α τ`
finite), then the pure products `fun T ↦ ∏ τ, v τ (T τ)` with `v τ ∈ S τ` span
`(∀ τ, α τ) → K`. -/
theorem span_setOf_pi_prod_eq_top {K : Type*} [CommSemiring K] {Φ : Type*} [Fintype Φ]
    {α : Φ → Type*} [∀ τ, Finite (α τ)] {S : ∀ τ : Φ, Set (α τ → K)}
    (hspan : ∀ τ, Submodule.span K (S τ) = ⊤) :
    Submodule.span K {f : (∀ τ : Φ, α τ) → K |
        ∃ v : ∀ τ : Φ, α τ → K, (∀ τ, v τ ∈ S τ) ∧ f = fun T ↦ ∏ τ : Φ, v τ (T τ)} = ⊤ := by
  classical
  have : ∀ τ, Fintype (α τ) := fun τ ↦ Fintype.ofFinite _
  set P := Submodule.span K {f : (∀ τ : Φ, α τ) → K |
    ∃ v : ∀ τ : Φ, α τ → K, (∀ τ, v τ ∈ S τ) ∧ f = fun T ↦ ∏ τ : Φ, v τ (T τ)}
  have hstep (s : Finset Φ) : ∀ v : ∀ τ : Φ, α τ → K,
      (∀ τ, τ ∉ s → v τ ∈ S τ) → (fun T ↦ ∏ τ : Φ, v τ (T τ)) ∈ P := by
    induction s using Finset.induction with
    | empty => exact fun v hv ↦ Submodule.subset_span ⟨v, fun τ ↦ hv τ (Finset.notMem_empty τ), rfl⟩
    | @insert a s ha ih =>
      intro v hv
      have hrest (w) (T : ∀ τ : Φ, α τ) :
          ∏ τ ∈ Finset.univ.erase a, Function.update v a w τ (T τ) =
            ∏ τ ∈ Finset.univ.erase a, v τ (T τ) :=
        Finset.prod_congr rfl fun τ hτ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ)]
      simpa only [Function.update_eq_self] using Submodule.span_induction (p := fun w _ ↦
        (fun T ↦ ∏ τ, Function.update v a w τ (T τ)) ∈ P)
        (fun w hw ↦ ih (Function.update v a w) fun τ hτ ↦ by
          by_cases hτa : τ = a
          · subst hτa; simpa using hw
          · simpa [Function.update_of_ne hτa] using hv τ (by simp [hτa, hτ]))
        (by
          convert P.zero_mem using 1
          ext T; exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp))
        (fun w₁ w₂ _ _ h₁ h₂ ↦ by
          convert P.add_mem h₁ h₂ using 1
          ext T; simp only [Pi.add_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            Function.update_self, hrest, add_mul])
        (fun c w _ hw ↦ by
          convert P.smul_mem c hw using 1
          ext T; simp only [Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self, hrest,
            mul_assoc])
        (hspan a ▸ Submodule.mem_top : v a ∈ Submodule.span K (S a))
  rw [eq_top_iff]
  intro u _
  rw [← Finset.univ_sum_single u]
  refine P.sum_mem fun T _ ↦ ?_
  convert P.smul_mem (u T) (hstep Finset.univ (fun τ ↦ Pi.single (T τ) 1) (by simp)) using 1
  ext U; simp [Pi.single_apply, Finset.prod_boole, ← funext_iff]

end Submodule
