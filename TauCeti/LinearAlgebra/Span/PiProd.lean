/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi
import TauCeti.LinearAlgebra.Multilinear.Span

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
  let f : (∀ τ : Φ, α τ → K) →ₘₗ[K] ((∀ τ : Φ, α τ) → K) :=
    MultilinearMap.pi fun T ↦
      (MultilinearMap.mkPiAlgebra K Φ K).compLinearMap fun τ ↦
        LinearMap.proj (R := K) (φ := fun _ : α τ ↦ K) (T τ)
  have hmem (T : ∀ τ : Φ, α τ) :
      (fun U : ∀ τ : Φ, α τ ↦ ∏ τ : Φ, (Pi.single (T τ) (1 : K) : α τ → K) (U τ)) ∈
        Submodule.span K {g : (∀ τ : Φ, α τ) → K |
          ∃ v : ∀ τ : Φ, α τ → K, (∀ τ, v τ ∈ S τ) ∧ g = fun U ↦ ∏ τ : Φ, v τ (U τ)} := by
    refine Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v, fun τ ↦ hv τ trivial, rfl⟩)
      (f.map_mem_span_image_pi S (m := fun τ ↦ Pi.single (T τ) 1) fun τ ↦
        hspan τ ▸ Submodule.mem_top)
  rw [eq_top_iff]
  intro u _
  rw [← Finset.univ_sum_single u]
  refine Submodule.sum_mem _ fun T _ ↦ ?_
  convert Submodule.smul_mem _ (u T) (hmem T) using 1
  ext U
  simp [Pi.single_apply, Finset.prod_boole, ← funext_iff]

end Submodule
