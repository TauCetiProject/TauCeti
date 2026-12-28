/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness through a finitely generated subquotient

Let `f : V → V'` be a linear map over a Noetherian ring, such as a field, carrying a submodule `K`
into a submodule `K'`, and let `S` be a submodule of `V'`. A module `Q` onto which `K` surjects, by
a map killing the `v ∈ K` with `f v ∈ S`, is a quotient of a submodule of the subquotient
`K' ⧸ (S ∩ K')`. So `Q` is finitely generated, for instance finite dimensional over a field, when
that subquotient is (`Module.Finite.of_surjective_of_map_mem`).

This compares cohomology spaces: a cohomology space `Q` that is a quotient of cocycles `K` is
finite dimensional when the cocycles map into those of a complex `K'` with finite-dimensional
cohomology `K' ⧸ S`, and coboundaries of the second complex pull back to classes zero in `Q`.
-/

public section

namespace Module.Finite

variable {𝕜 V V' Q : Type*} [Ring 𝕜] [IsNoetherianRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup V'] [Module 𝕜 V'] [AddCommGroup Q] [Module 𝕜 Q]

/-- Let `f` be a linear map carrying `K` into `K'`, and let `π : K → Q` be a surjection killing the
`v ∈ K` with `f v ∈ S`. Then `Q` is a quotient of a submodule of `K' ⧸ (S ∩ K')`, so over a
Noetherian ring it is finitely generated when `K' ⧸ (S ∩ K')` is. -/
theorem of_surjective_of_map_mem {K : Submodule 𝕜 V} {K' : Submodule 𝕜 V'} (S : Submodule 𝕜 V')
    [Module.Finite 𝕜 (K' ⧸ S.comap K'.subtype)] (f : V →ₗ[𝕜] V') (hK : ∀ v ∈ K, f v ∈ K')
    {π : K →ₗ[𝕜] Q} (hπ : Function.Surjective π) (h : ∀ v : K, f v ∈ S → π v = 0) :
    Module.Finite 𝕜 Q := by
  let g : K →ₗ[𝕜] K' ⧸ S.comap K'.subtype := (S.comap K'.subtype).mkQ ∘ₗ f.restrict hK
  have hg : LinearMap.ker g ≤ LinearMap.ker π := fun v hv ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hv
    exact h v hv
  have : Module.Finite 𝕜 (K ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  refine Module.Finite.of_surjective ((LinearMap.ker g).liftQ π hg) fun q ↦ ?_
  obtain ⟨a, rfl⟩ := hπ q
  exact ⟨Submodule.Quotient.mk a, Submodule.liftQ_apply _ _ _⟩

end Module.Finite
