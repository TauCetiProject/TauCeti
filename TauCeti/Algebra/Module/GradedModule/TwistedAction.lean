/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Twisted graded actions are bijective

Let a group `G` act on a type `X`. Let `V x` be a submodule of a `k`-module `M` for each
`x : X`. Suppose that these submodules span `M`, and that `M` is finite-dimensional over the
division ring `k`. Let `T g` be `k`-linear maps with `T 1 = id`, with `T g` mapping `V x` into
`V (g • x)`, and with `T g (T h v) = b g h ((g * h) • x) • T (g * h) v` for `v ∈ V x`, where
each `b g h y` is a unit of `k`. Then each `T g` is bijective. Its inverse maps `V x` into
`V (g⁻¹ • x)`, and on `V x` it equals the scalar `(b g g⁻¹ x)⁻¹` times `T g⁻¹`.

## Main declarations

* `TauCeti.twisted_bijective_and_inverse`: each `T g` is bijective, and its inverse on `V x`
  is `(b g g⁻¹ x)⁻¹ • T g⁻¹`.

## References

* S. Majid, *Quantum double for quasi-Hopf algebras*, arXiv:q-alg/9701002v2 (1997), §2 and
  Propositions 3.2–3.3.
-/

public section

namespace TauCeti

variable {k : Type*} [DivisionRing k] {G : Type*} [Group G] {X : Type*} [MulAction G X]
  {M : Type*} [AddCommGroup M] [Module k M]

/-- Let `G` act on `X`. Let the submodules `V x` span the finite-dimensional `k`-module `M`.
Let `T g` be `k`-linear maps with `T 1 = id`, `T g` mapping `V x` into `V (g • x)`, and
`T g (T h v) = b g h ((g * h) • x) • T (g * h) v` for `v ∈ V x`, where `b g h y` is a unit.
Then `T g` is bijective. Every preimage `w` of `v ∈ V x` lies in `V (g⁻¹ • x)` and equals
`(b g g⁻¹ x)⁻¹ • T g⁻¹ v`. -/
theorem twisted_bijective_and_inverse [FiniteDimensional k M]
    (V : X → Submodule k M) (hspan : ⨆ x, V x = ⊤)
    (T : G → M →ₗ[k] M) (b : G → G → X → kˣ)
    (hone : T 1 = LinearMap.id)
    (hmem : ∀ g x, ∀ v ∈ V x, T g v ∈ V (g • x))
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    (g : G) :
    Function.Bijective (T g) ∧
      ∀ x, ∀ v ∈ V x, ∀ w : M, T g w = v →
        w ∈ V (g⁻¹ • x) ∧ w = (((b g g⁻¹ x)⁻¹ : kˣ) : k) • T g⁻¹ v := by
  -- Step 1: `T g` sends `(b g g⁻¹ x)⁻¹ • T g⁻¹ v` back to `v`.
  have right : ∀ x, ∀ v ∈ V x,
      T g ((((b g g⁻¹ x)⁻¹ : kˣ) : k) • T g⁻¹ v) = v := by
    intro x v hv
    have hm := hmul g g⁻¹ x v hv
    rw [mul_inv_cancel, one_smul, hone, LinearMap.id_apply] at hm
    rw [map_smul, hm, smul_smul, Units.inv_mul, one_smul]
  -- Step 2: `T g` is surjective, because the pieces `V x` span `M`.
  have hsurj : Function.Surjective (T g) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan]
    refine iSup_le fun x => ?_
    intro v hv
    exact LinearMap.mem_range.mpr ⟨_, right x v hv⟩
  -- Step 3: `T g` is injective, because `M` is finite-dimensional.
  have hinj : Function.Injective (T g) := LinearMap.injective_iff_surjective.mpr hsurj
  refine ⟨⟨hinj, hsurj⟩, fun x v hv w hw => ?_⟩
  have hwe : w = (((b g g⁻¹ x)⁻¹ : kˣ) : k) • T g⁻¹ v := by
    apply hinj
    rw [right x v hv]
    exact hw
  refine ⟨?_, hwe⟩
  rw [hwe]
  exact Submodule.smul_mem _ _ (hmem g⁻¹ x v hv)

end TauCeti
