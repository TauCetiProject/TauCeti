/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Products of homogeneous endomorphisms along a list

If the endomorphisms `Fₖ` of a module are homogeneous of degree `αₖ` with respect to a family of
pieces indexed by a commutative additive monoid, then the product `F_(k₁) ⋯ F_(kₗ)` is homogeneous
of degree `α_(k₁) + ⋯ + α_(kₗ)`.

## Main results

* `LinearMap.IsHomogeneous.list_prod_map`: the product along a list of indices. Applied to a
  homogeneous element, with `LinearMap.IsHomogeneous.map_mem`, it gives the degree of
  `F_(k₁) ⋯ F_(kₗ) v`.
-/

public section

namespace LinearMap

/-- Let the degrees lie in a commutative additive monoid. If `Fₖ` is homogeneous of degree `αₖ` for
every `k` in the list `w = [k₁, …, kₗ]`, then `F_(k₁) ⋯ F_(kₗ)` is homogeneous of degree
`α_(k₁) + ⋯ + α_(kₗ)`. -/
theorem IsHomogeneous.list_prod_map {κ R M ι σ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid ι] [SetLike σ M] {F : κ → Module.End R M} {𝒜 : ι → σ} {α : κ → ι} {w : List κ}
    (hF : ∀ k ∈ w, (F k).IsHomogeneous 𝒜 𝒜 (α k)) :
    (w.map F).prod.IsHomogeneous 𝒜 𝒜 (w.map α).sum := by
  induction w with
  | nil => simp [Module.End.one_eq_id]
  | cons k w ih =>
    rw [List.forall_mem_cons] at hF
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, add_comm (α k),
      Module.End.mul_eq_comp]
    exact hF.1.comp (ih hF.2)

end LinearMap
