/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Exactness of products

A family of exact pairs `Xᵢ → Yᵢ → Zᵢ` gives an exact pair `∏ᵢ Xᵢ → ∏ᵢ Yᵢ → ∏ᵢ Zᵢ` of
componentwise maps. This is the exactness of arbitrary products of abelian groups or modules,
used for instance to pass from a levelwise exact sequence of towers to the exact sequence of the
products of their terms. For linear maps the converse holds: a componentwise pair
`LinearMap.piMap f`, `LinearMap.piMap g` is exact exactly when every `f i`, `g i` is
(`LinearMap.exact_piMap_iff`).
-/

public section

/-- Products of exact pairs are exact: if `Xᵢ → Yᵢ → Zᵢ` is exact for every `i`, then so is the
componentwise pair `∏ᵢ Xᵢ → ∏ᵢ Yᵢ → ∏ᵢ Zᵢ`. -/
theorem Function.Exact.piMap {ι : Type*} {X Y Z : ι → Type*} [∀ i, Zero (Z i)]
    {f : ∀ i, X i → Y i} {g : ∀ i, Y i → Z i} (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (Pi.map f) (Pi.map g) := by
  intro y
  simp only [funext_iff, Pi.map_apply, Pi.zero_apply, h _ _, Set.range_piMap, Set.mem_univ_pi]

/-- **A componentwise pair of linear maps is exact exactly when each component pair is.** For
families `f i : Mᵢ → Nᵢ` and `g i : Nᵢ → Pᵢ` of linear maps, `LinearMap.piMap f` and
`LinearMap.piMap g` form an exact pair exactly when `f i`, `g i` does for every `i`. -/
theorem LinearMap.exact_piMap_iff {R ι : Type*} [Semiring R] {M N P : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, AddCommMonoid (P i)]
    [∀ i, Module R (M i)] [∀ i, Module R (N i)] [∀ i, Module R (P i)]
    {f : ∀ i, M i →ₗ[R] N i} {g : ∀ i, N i →ₗ[R] P i} :
    Function.Exact (LinearMap.piMap f) (LinearMap.piMap g) ↔
      ∀ i, Function.Exact (f i) (g i) := by
  classical
  refine ⟨fun h i y ↦ ?_, fun h ↦ by simpa using Function.Exact.piMap h⟩
  -- Test exactness of the product at the vector with the single nonzero coordinate `y`.
  have hy := h (Pi.single i y)
  simp only [LinearMap.coe_piMap, funext_iff, Pi.map_apply, Pi.zero_apply] at hy
  refine ⟨fun hgy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hy.1 fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hgy
      · simp [Pi.single_eq_of_ne hj]
    exact ⟨x i, by simpa using congr_fun hx i⟩
  · rintro ⟨x, rfl⟩
    have := hy.2 ⟨Pi.single i x, funext fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [Pi.single_eq_of_ne hj]⟩ i
    simpa using this
