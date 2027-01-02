/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Restrict

/-!
# Vectors orthogonal to the kernel of a linear map

Let `B` be a bilinear form on a vector space `V` and `τ : V → X` a surjective linear map. If
`ker τ` is finite-dimensional and `B` separates it on the left, then `τ` maps the vectors `v` with
`B v w = 0` for all `w ∈ ker τ` bijectively onto `X`. This is the existence and uniqueness of a
preimage of `x : X` that is orthogonal to `ker τ`, such as the harmonic function with given boundary
values.

## Main results

* `LinearMap.BilinForm.bijective_domRestrict_orthogonalBilin_flip`: the bijectivity.
-/

public section

namespace LinearMap.BilinForm

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]

/-- If `B` separates the finite-dimensional kernel of a surjective linear map `τ` on the left, then
`τ` restricts to a bijection from the vectors that are left `B`-orthogonal to `ker τ` onto its
codomain. -/
theorem bijective_domRestrict_orthogonalBilin_flip (B : LinearMap.BilinForm K V) {τ : V →ₗ[K] X}
    [FiniteDimensional K τ.ker] (hτ : Function.Surjective τ)
    (hB : ∀ w ∈ τ.ker, (∀ v ∈ τ.ker, B w v = 0) → w = 0) :
    Function.Bijective (τ.domRestrict (τ.ker.orthogonalBilin B.flip)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (hB v hv v.property), fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hτ x
  -- Correct an arbitrary preimage by the solution of a variational problem on `ker τ`.
  obtain ⟨w, ⟨hw, hwv⟩, -⟩ := B.existsUnique_mem_forall_apply_eq τ.ker hB (B v)
  refine ⟨⟨v - w, fun z hz ↦ ?_⟩, ?_⟩
  · rw [flip_apply, map_sub₂, hwv z hz, sub_self]
  · rw [domRestrict_apply, map_sub, mem_ker.1 hw, sub_zero]

end LinearMap.BilinForm
