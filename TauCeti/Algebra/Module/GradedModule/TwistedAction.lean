/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Twisted graded actions are bijective

Let a group `G` act on a type `X`. Let `V x` be a submodule of a `k`-module `M` for each
`x : X`, and suppose that these submodules span `M`. Let `k` have the Orzech property, as every
commutative ring and every Noetherian ring has. Let `T g` be `k`-linear maps with `T 1 = id`, with
`T g` mapping `V x` into `V (g • x)`, and with `T g (T h v) = b g h ((g * h) • x) • T (g * h) v` for
`v ∈ V x`, where each `b g h y` is a unit of `k`. Then each `T g` is bijective. Its inverse maps
`V x` into `V (g⁻¹ • x)`, and on `V x` it equals the scalar `(b g g⁻¹ x)⁻¹` times `T g⁻¹`. The
module `M` need not be finitely generated.

This is the invertibility step for graded vector spaces with a cocycle-twisted conjugation action,
as for the twisted quantum double of a finite group. There, each operator `T g` must be invertible
on the graded pieces.

## Main declarations

* `TauCeti.TwistedGradedAction.apply_apply_inv`: `T g ∘ T g⁻¹` is the scalar `b g g⁻¹ x` on `V x`.
* `TauCeti.TwistedGradedAction.apply_units_inv_smul`: `T g` maps `(b g g⁻¹ x)⁻¹ • T g⁻¹ v` to `v`
  for `v ∈ V x`. This needs no spanning and no finiteness hypothesis.
* `TauCeti.TwistedGradedAction.bijective`: each `T g` is bijective.
* `TauCeti.TwistedGradedAction.eq_units_inv_smul_of_apply_eq`: the preimage of `v ∈ V x` under `T g`
  is `(b g g⁻¹ x)⁻¹ • T g⁻¹ v`.
* `TauCeti.TwistedGradedAction.mem_of_apply_eq`: the preimage of `v ∈ V x` lies in `V (g⁻¹ • x)`.

## References

* S. Majid, *Quantum double for quasi-Hopf algebras*, arXiv:q-alg/9701002v2 (1997), §2 and
  Propositions 3.2–3.3.
-/

public section

namespace TauCeti.TwistedGradedAction

section Semiring

variable {k : Type*} [Semiring k] {G : Type*} [Group G] {X : Type*} [MulAction G X]
  {M : Type*} [AddCommMonoid M] [Module k M] {V : X → Submodule k M} {T : G → M →ₗ[k] M}
  {b : G → G → X → kˣ}

/-- If `T 1 = id` and the maps `T g` compose up to the units `b`, then `T g ∘ T g⁻¹` is the unit
scalar `b g g⁻¹ x` on `V x`. -/
theorem apply_apply_inv (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    (g : G) {x : X} {v : M} (hv : v ∈ V x) : T g (T g⁻¹ v) = ((b g g⁻¹ x : kˣ) : k) • v := by
  simpa only [mul_inv_cancel, one_smul, hone, LinearMap.id_apply] using hmul g g⁻¹ x v hv

/-- If `T 1 = id` and the maps `T g` compose up to the units `b`, then `T g` maps
`(b g g⁻¹ x)⁻¹ • T g⁻¹ v` to `v` for `v ∈ V x`. -/
theorem apply_units_inv_smul (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    (g : G) {x : X} {v : M} (hv : v ∈ V x) :
    T g ((((b g g⁻¹ x)⁻¹ : kˣ) : k) • T g⁻¹ v) = v := by
  rw [map_smul, apply_apply_inv hone hmul g hv, smul_smul, Units.inv_mul, one_smul]

end Semiring

section Orzech

variable {k : Type*} [Semiring k] [OrzechProperty k] {G : Type*} [Group G] {X : Type*}
  [MulAction G X] {M : Type*} [AddCommMonoid M] [Module k M] {V : X → Submodule k M}
  {T : G → M →ₗ[k] M} {b : G → G → X → kˣ}

/-- If `T 1 = id`, the maps `T g` compose up to the units `b`, and the submodules `V x` span `M`,
then each `T g` is bijective. -/
protected theorem bijective (hspan : ⨆ x, V x = ⊤)
    (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    (g : G) : Function.Bijective (T g) := by
  have hsurj : Function.Surjective (T g) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan]
    exact iSup_le fun x v hv => ⟨_, apply_units_inv_smul hone hmul g hv⟩
  refine ⟨fun w w' hw ↦ ?_, hsurj⟩
  obtain ⟨f, hf, hfw⟩ := (Submodule.mem_iSup_iff_exists_finsupp V w).1 (hspan ▸ Submodule.mem_top)
  obtain ⟨f', hf', hfw'⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp V w').1 (hspan ▸ Submodule.mem_top)
  -- On `V x`, the composite `T g⁻¹ ∘ T g` is the unit scalar `b g⁻¹ g x`.
  have hS {x : X} {v : M} (hv : v ∈ V x) : T g⁻¹ (T g v) = ((b g⁻¹ g x : kˣ) : k) • v := by
    simpa only [inv_inv] using apply_apply_inv hone hmul g⁻¹ hv
  -- The submodule `N` is finitely generated, contains both elements, and the composite maps it onto
  -- itself.
  let s := Set.range f ∪ Set.range f'
  have hs : ∀ v ∈ s, ∃ x, v ∈ V x := by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨x, hf x⟩, ⟨x, hf' x⟩]
  let N := Submodule.span k s
  have : Module.Finite k N :=
    Module.Finite.span_of_finite k (f.finite_range.union f'.finite_range)
  have hmaps : ∀ v ∈ N, (T g⁻¹ ∘ₗ T g) v ∈ N := fun v hv ↦ by
    refine (Submodule.span_le (p := N.comap (T g⁻¹ ∘ₗ T g))).2 (fun y hy ↦ ?_) hv
    obtain ⟨x, hx⟩ := hs y hy
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, hS hx]
    exact N.smul_mem _ (Submodule.subset_span hy)
  have hsurjN : Function.Surjective ((T g⁻¹ ∘ₗ T g).restrict hmaps) := by
    rintro ⟨y, hy⟩
    have hle : N ≤ N.map (T g⁻¹ ∘ₗ T g) := Submodule.span_le.2 fun y hy ↦ by
      obtain ⟨x, hx⟩ := hs y hy
      refine ⟨(((b g⁻¹ g x)⁻¹ : kˣ) : k) • y, N.smul_mem _ (Submodule.subset_span hy), ?_⟩
      rw [LinearMap.comp_apply, map_smul, map_smul, hS hx, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨v, hv, hvy⟩ := hle hy
    exact ⟨⟨v, hv⟩, Subtype.ext hvy⟩
  have hwN : w ∈ N := hfw ▸ N.sum_mem fun x _ ↦ Submodule.subset_span (.inl ⟨x, rfl⟩)
  have hwN' : w' ∈ N := hfw' ▸ N.sum_mem fun x _ ↦ Submodule.subset_span (.inr ⟨x, rfl⟩)
  have heq : (T g⁻¹ ∘ₗ T g).restrict hmaps ⟨w, hwN⟩ = (T g⁻¹ ∘ₗ T g).restrict hmaps ⟨w', hwN'⟩ :=
    Subtype.ext <| by simp [LinearMap.restrict_apply, hw]
  exact congrArg Subtype.val <|
    OrzechProperty.injective_of_surjective_endomorphism _ hsurjN heq

/-- The preimage of `v ∈ V x` under the bijective map `T g` is `(b g g⁻¹ x)⁻¹ • T g⁻¹ v`. -/
theorem eq_units_inv_smul_of_apply_eq (hspan : ⨆ x, V x = ⊤)
    (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    {g : G} {x : X} {v w : M} (hv : v ∈ V x) (hw : T g w = v) :
    w = (((b g g⁻¹ x)⁻¹ : kˣ) : k) • T g⁻¹ v :=
  (TwistedGradedAction.bijective hspan hone hmul g).1
    (hw.trans (apply_units_inv_smul hone hmul g hv).symm)

/-- If moreover `T g` maps `V x` into `V (g • x)`, then the preimage of `v ∈ V x` under `T g`
lies in `V (g⁻¹ • x)`. -/
theorem mem_of_apply_eq (hspan : ⨆ x, V x = ⊤)
    (hone : T 1 = LinearMap.id) (hmem : ∀ g x, ∀ v ∈ V x, T g v ∈ V (g • x))
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    {g : G} {x : X} {v w : M} (hv : v ∈ V x) (hw : T g w = v) : w ∈ V (g⁻¹ • x) := by
  rw [eq_units_inv_smul_of_apply_eq hspan hone hmul hv hw]
  exact Submodule.smul_mem _ _ (hmem g⁻¹ x v hv)

end Orzech

end TauCeti.TwistedGradedAction
