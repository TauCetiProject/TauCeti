/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Projection

/-!
# Inverse images of summands under a projective presentation

Given a surjection from a projective module, the preimage of a direct summand is a retract of
the product of the source and the kernel. Thus finiteness and projectivity pass from those
two modules to the preimage, even when the target is far from projective. This applies to
elementary modifications along a divisor, where the target is killed by the divisor ideal.
-/

public section

namespace LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module.Projective R M]
  [AddCommGroup N] [Module R N]

/-- The preimage of a direct summand under a surjection from a projective module
is a direct summand of the product of the source and the kernel. -/
theorem exists_split_comap_of_isComplemented (f : M →ₗ[R] N) (hf : Function.Surjective f)
    {V : Submodule R N} (hV : IsComplemented V) :
    ∃ (i : V.comap f →ₗ[R] M × ker f) (p : M × ker f →ₗ[R] V.comap f), p.comp i = id := by
  obtain ⟨W, hW⟩ := hV
  -- Lift the projection to an endomorphism of the source. It need not be idempotent.
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f ((V.projection W hW).comp f) hf
  have he (x : M) : f (g x) = V.projection W hW (f x) := DFunLike.congr_fun hg x
  let t := g.codRestrict (V.comap f) fun x ↦ by
    rw [Submodule.mem_comap, he]
    exact Submodule.projection_apply_mem hW _
  -- On the preimage the error of the lift is kernel-valued.
  let j := (V.comap f).subtype
  let d := (j - g.comp j).codRestrict (ker f) fun x ↦ by
    simp only [j, mem_ker, LinearMap.sub_apply, comp_apply, Submodule.subtype_apply, map_sub, he]
    rw [Submodule.projection_apply_of_mem_left hW (x.property : f x ∈ V), sub_self]
  let k := Submodule.inclusion (ker_le_comap (p := V) f)
  refine ⟨j.prod d, t.coprod k, ?_⟩
  ext x
  simp [t, d, j, k]

end LinearMap
