/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# The kernel and range of a product of linear maps

Mathlib identifies the kernel of `f.prod g : M → M₂ × M₃` with `ker f ⊓ ker g`
(`LinearMap.ker_prod`). This file records the membership criterion that this gives and the two
inclusions of `ker (f.prod g)` into the kernels of the components.

It also computes the range of `P.prod d₁` when `d₁` is the second map of a complex
`G --d₀--> B --d₁--> C` (so `d₁ ∘ d₀ = 0`) and `P ∘ d₀` is onto: then `ker P ⊔ ker d₁ = ⊤`, and
Mathlib's `LinearMap.range_prod_eq` gives the range `⊤ × range d₁`.

## Main results

* `LinearMap.mem_ker_prod`: `x ∈ ker (f.prod g)` exactly when `f x = 0` and `g x = 0`.
* `LinearMap.ker_prod_le_ker_left`, `LinearMap.ker_prod_le_ker_right`: the kernel of `f.prod g`
  lies in the kernels of `f` and of `g`.
* `LinearMap.ker_sup_ker_eq_top_of_surjective_comp`: if `d₁ ∘ d₀ = 0` and `P ∘ d₀` is onto, then
  `ker P ⊔ ker d₁ = ⊤`.
* `LinearMap.range_prod_eq_prod_top_range`: under the same hypotheses, the range of `P.prod d₁` is
  `⊤ × range d₁`.
-/

public section

namespace LinearMap

variable {R M M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- A vector lies in the kernel of `f.prod g` exactly when both `f` and `g` vanish on it. -/
theorem mem_ker_prod {f : M →ₗ[R] M₂} {g : M →ₗ[R] M₃} {x : M} :
    x ∈ ker (f.prod g) ↔ f x = 0 ∧ g x = 0 := by
  rw [ker_prod, Submodule.mem_inf, mem_ker, mem_ker]

/-- The kernel of `f.prod g` lies in the kernel of `f`. -/
theorem ker_prod_le_ker_left (f : M →ₗ[R] M₂) (g : M →ₗ[R] M₃) : ker (f.prod g) ≤ ker f :=
  (ker_prod f g).trans_le inf_le_left

/-- The kernel of `f.prod g` lies in the kernel of `g`. -/
theorem ker_prod_le_ker_right (f : M →ₗ[R] M₂) (g : M →ₗ[R] M₃) : ker (f.prod g) ≤ ker g :=
  (ker_prod f g).trans_le inf_le_right

section Ring

variable {R : Type*} [Ring R] {G B A C : Type*} [AddCommGroup G] [Module R G] [AddCommGroup B]
  [Module R B] [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] {d₀ : G →ₗ[R] B}
  {d₁ : B →ₗ[R] C} {P : B →ₗ[R] A}

/-- If `d₁ ∘ d₀ = 0` and `P ∘ d₀` is onto, every vector is a sum of an element of `ker P` and an
element of `ker d₁`; indeed `b = (b - d₀ g) + d₀ g` for any `g` with `P (d₀ g) = P b`. -/
theorem ker_sup_ker_eq_top_of_surjective_comp (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Surjective (P ∘ₗ d₀)) : ker P ⊔ ker d₁ = ⊤ := by
  refine eq_top_iff.2 fun b _ ↦ ?_
  obtain ⟨g, hg⟩ := hP (P b)
  rw [← sub_add_cancel b (d₀ g)]
  refine Submodule.add_mem_sup (mem_ker.2 ?_) (mem_ker.2 (LinearMap.congr_fun h g))
  rw [map_sub, ← comp_apply, hg, sub_self]

/-- If `d₁ ∘ d₀ = 0` and `P ∘ d₀` is onto, the range of `P.prod d₁` is `⊤ × range d₁`. -/
theorem range_prod_eq_prod_top_range (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Surjective (P ∘ₗ d₀)) :
    range (P.prod d₁) = (⊤ : Submodule R A).prod (range d₁) := by
  rw [range_prod_eq (ker_sup_ker_eq_top_of_surjective_comp h hP),
    range_eq_top.2 (Function.Surjective.of_comp (f := P) hP)]

end Ring

end LinearMap
