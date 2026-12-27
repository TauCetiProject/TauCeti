/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear maps into a submodule that agree with a given map where possible

A linear map `T : V → W` with values in a submodule `S` of `W` can be regarded as a map `V → S`,
`LinearMap.codRestrict`. If only some values of `T` lie in `S`, then over a division ring there is
still a linear map `V → S` that agrees with `T` at every vector that `T` sends into `S`
(`LinearMap.exists_coe_apply_eq_of_apply_mem`).
-/

public section

namespace LinearMap

/-- For a semilinear map `T` on a vector space and a submodule `S` of its codomain, there is a
semilinear map with values in `S` that agrees with `T` at every vector that `T` sends into `S`. -/
theorem exists_coe_apply_eq_of_apply_mem {K R V W : Type*} [DivisionRing K] [Semiring R]
    {σ : K →+* R} [AddCommGroup V] [Module K V] [AddCommMonoid W] [Module R W]
    (T : V →ₛₗ[σ] W) (S : Submodule R W) :
    ∃ U : V →ₛₗ[σ] S, ∀ v, T v ∈ S → (U v : W) = T v := by
  obtain ⟨π, hπ⟩ := (S.comap T).subtype.exists_leftInverse_of_injective (S.comap T).ker_subtype
  refine ⟨(T.submoduleComap S).comp π, fun v hv ↦ ?_⟩
  have hπv : π v = ⟨v, hv⟩ := by simpa using LinearMap.congr_fun hπ ⟨v, hv⟩
  rw [comp_apply, hπv, submoduleComap_apply_coe]

end LinearMap
