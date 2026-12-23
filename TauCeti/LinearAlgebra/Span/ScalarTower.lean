/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Spans over a second ring of scalars

An isomorphism of a larger-scalar span transports the original submodule to a submodule
generating its target. When a scalar `r` takes one coefficient subalgebra into another,
the same scalar takes the enlarged span back into the original submodule. These two facts
let one control lattices over a smaller order from their spans over an overorder.

The image under a semilinear map of the span of a set `s` has the same span over the larger scalars
as the image of `s` (`Submodule.span_image_span`).
-/

public section

open Pointwise

namespace Submodule

/-- For a semilinear map `f`, the images under `f` of the span of a set `s` and of `s` itself have
the same span, also over a scalar extension. In contrast to `Submodule.map_span`, the ring
homomorphism defining semilinearity need not be surjective. This is
`Submodule.span_range_eq_span_range_comp_of_span_eq_top` for the restriction of `f` to the span. -/
@[simp]
theorem span_image_span {R R' S M N : Type*} [Semiring R] [Semiring R'] [Semiring S] [SMul R' S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R' N] [Module S N]
    [IsScalarTower R' S N] {σ : R →+* R'} (f : M →ₛₗ[σ] N) (s : Set M) :
    span S (f '' span R s) = span S (f '' s) := by
  have hs : span R (Set.range (Set.inclusion (subset_span : s ⊆ span R s))) = ⊤ := by
    rw [Set.range_inclusion]
    exact span_span_coe_preimage
  have h := span_range_eq_span_range_comp_of_span_eq_top (S := S) hs (f.domRestrict (span R s))
  rwa [LinearMap.coe_domRestrict, Set.range_domRestrict, Set.domRestrict_eq, Function.comp_assoc,
    Set.val_comp_inclusion, Set.range_comp, Subtype.range_coe] at h

/-- An isomorphism from the larger-scalar span of a submodule to `N` carries the
original submodule to an isomorphic submodule spanning `N`. -/
theorem exists_span_eq_and_nonempty_linearEquiv {R S V W : Type*} [Semiring R] [Semiring S]
    [SMul R S] [AddCommMonoid V] [Module R V] [Module S V] [IsScalarTower R S V]
    [AddCommMonoid W] [Module R W] [Module S W] [IsScalarTower R S W]
    (M : Submodule R V) {N : Submodule S W} (e : span S (M : Set V) ≃ₗ[S] N) :
    ∃ P : Submodule R W, span S (P : Set W) = N ∧ Nonempty (M ≃ₗ[R] P) := by
  let g := N.subtype ∘ₗ e.toLinearMap
  let f := g.restrictScalars R ∘ₗ M.inclusionSpan S
  refine ⟨LinearMap.range f, ?_, ⟨LinearEquiv.ofInjective f
    (N.injective_subtype.comp (e.injective.comp (M.injective_inclusionSpan S)))⟩⟩
  calc
    span S (f.range : Set W) = (span S (Set.range (M.inclusionSpan S))).map g := by
      simp only [f, LinearMap.coe_range, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
        Set.range_comp, map_span]
    _ = N := by simp [M.span_range_inclusionSpan S, g, LinearMap.range_comp]

/-- If `r Γ ⊆ Λ`, multiplication by `r` takes the `Γ`-span of a `Λ`-module back into it. -/
theorem smul_restrictScalars_span_le {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid V] [Module A V] [Module R V] [IsScalarTower R A V]
    {Λ Γ : Subalgebra R A} (M : Submodule Λ V) {r : R}
    (hr : ∀ a ∈ Γ, r • a ∈ Λ) :
    r • (span Γ (M : Set V)).restrictScalars R ≤ M.restrictScalars R := by
  intro y hy
  rw [mem_smul_pointwise_iff_exists] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp only [restrictScalars_mem] at hx ⊢
  induction hx using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa only [smul_add] using M.add_mem hx hy
  | smul_mem a x hx =>
    simpa only [Subalgebra.smul_def, smul_assoc] using
      M.smul_mem (⟨r • (a : A), hr a a.property⟩ : Λ) hx

end Submodule
