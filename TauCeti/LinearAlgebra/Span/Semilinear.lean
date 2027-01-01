/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Semilinear maps and spans over smaller rings

Let `f` be a map between modules over `K` and `L` which is semilinear along `σ : K → L`, and let `K`
and `L` be algebras over `A` and `B`. If `σ` maps the image of `A` in `K` into the image of `B` in
`L`, then `f` maps the `A`-span of a set `s` into every `B`-submodule that contains the image of `s`
(`LinearMap.map_mem_of_mem_span`). No ring homomorphism `A → B` is needed.

For example, a map which is semilinear along an involution `v ↦ v⁻¹` preserves the span of a set
over `ℤ[v, v⁻¹]` if it maps the set into this span.

For two maps `f` and `f'` which are semilinear along the same `σ`, the pair `(f x, f' x)` lies in
the span of the pairs `(f y, f' y)` for `y ∈ s` if `x` lies in the span of `s`
(`LinearMap.prodMk_mem_span_image_of_mem_span`).
-/

public section

/-- Let `f` be semilinear along `σ : K → L`, where `σ` maps the image of `A` in `K` into the image
of `B` in `L`. If `f` maps the set `s` into the `B`-submodule `p`, then it maps the `A`-span of `s`
into `p`. For a ring homomorphism `f` this is `Submodule.map_mem_span_of_forall_exists` of Tau
Ceti. -/
theorem LinearMap.map_mem_of_mem_span {A B K L M N : Type*} [CommSemiring A] [CommSemiring B]
    [Semiring K] [Semiring L] [Algebra A K] [Algebra B L] [AddCommMonoid M] [Module K M]
    [Module A M] [IsScalarTower A K M] [AddCommMonoid N] [Module L N] [Module B N]
    [IsScalarTower B L N] {σ : K →+* L} (f : M →ₛₗ[σ] N)
    (hσ : ∀ a : A, ∃ b : B, algebraMap B L b = σ (algebraMap A K a)) {s : Set M}
    {p : Submodule B N} (hs : ∀ x ∈ s, f x ∈ p) {x : M} (hx : x ∈ Submodule.span A s) :
    f x ∈ p := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hσ a
    rw [← algebraMap_smul K a x, map_smulₛₗ, ← hb, algebraMap_smul]
    exact p.smul_mem b hx

/-- If `x` lies in the span of a set `s`, its images under two semilinear maps along the same ring
homomorphism form a pair in the span of the pairs of images of the elements of `s`. -/
theorem LinearMap.prodMk_mem_span_image_of_mem_span {R R₂ M N N' : Type*} [Semiring R] [Semiring R₂]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R₂ N] [AddCommMonoid N'] [Module R₂ N']
    {σ : R →+* R₂} (f : M →ₛₗ[σ] N) (f' : M →ₛₗ[σ] N') {s : Set M} {x : M}
    (hx : x ∈ Submodule.span R s) :
    (f x, f' x) ∈ Submodule.span R₂ ((fun y ↦ (f y, f' y)) '' s) :=
  Submodule.image_span_subset_span
    { toFun y := (f y, f' y)
      map_add' y z := by simp
      map_smul' c y := by simp : M →ₛₗ[σ] N × N' } s ⟨x, hx, rfl⟩
