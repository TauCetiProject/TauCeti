/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Partial diffeomorphisms from a total space to a product over the base

Let `V` be a family of fibres over `M`, with a manifold structure on its total space. A *fibrewise
chart* is a partial diffeomorphism `Φ` from the total space of `V` to `M × N` over the identity of
`M`, so of the form `Φ (x, v) = (x, φ_x v)`; the main example, for `V = u^* TN`, is
`(x, v) ↦ (x, exp_{u x} v)`. This file records that `Φ` and its inverse preserve the point of `M`,
in the forms used to pass between sections of `V` and maps `M → N`.

## Main results

* `PartialDiffeomorph.prodMk_snd_apply_mk`: `Φ (x, v) = (x, (Φ (x, v)).2)`.
* `PartialDiffeomorph.exists_mk_eq_symm`: `Φ⁻¹ (x, y)` lies in the fibre over `x`.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {M N F : Type*} {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [ChartedSpace H₁ (TotalSpace F V)] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H₂ (M × N)] {n : ℕ∞ω}
  (Φ : PartialDiffeomorph I₁ I₂ (TotalSpace F V) (M × N) n)

/-- A fibrewise chart `Φ`, a partial diffeomorphism from the total space of `V` to `M × N` over the
identity of `M`, sends a vector `v` over `x` in its source to a pair with first component `x`. -/
theorem prodMk_snd_apply_mk (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {x : M} {v : V x}
    (hv : TotalSpace.mk' F x v ∈ Φ.source) :
    (x, (Φ (TotalSpace.mk' F x v)).2) = Φ (TotalSpace.mk' F x v) :=
  Prod.ext (hproj _ hv).symm rfl

/-- The inverse of a fibrewise chart `Φ`, a partial diffeomorphism from the total space of `V` to
`M × N` over the identity of `M`, sends `(x, y)` in its domain to a vector over `x`. -/
theorem exists_mk_eq_symm (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {x : M} {y : N}
    (h : (x, y) ∈ Φ.target) : ∃ v : V x, TotalSpace.mk' F x v = Φ.symm (x, y) := by
  rw [← mem_range, TotalSpace.range_mk, mem_preimage, mem_singleton_iff]
  exact (hproj _ (Φ.toPartialEquiv.map_target h)).symm.trans
    (congrArg Prod.fst (Φ.toPartialEquiv.right_inv h))

end PartialDiffeomorph
