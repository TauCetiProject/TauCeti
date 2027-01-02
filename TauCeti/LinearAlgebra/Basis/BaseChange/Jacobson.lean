/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import Mathlib.LinearAlgebra.StdBasis
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Lifting a basis along a map with kernel in the Jacobson radical

Along a surjective ring map reflecting units, prescribed lifts of a basis of the reduction
of a finite projective module form a basis. In fact it suffices that the semilinear map
have kernel in the module radical. For scalar extension along a surjection this follows
from `IsBaseChange.iff_of_surjective_algebraMap` and `Ring.jacobson_smul_top_le`, since
the ring kernel lies in the Jacobson radical. The linear combination map of the lifts is then a
projective cover of a projective module.
-/

public section

open Module Submodule TauCeti

namespace LinearMap

variable {R S M N ι : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S} [RingHomSurjective σ] [IsLocalHom σ]
  [Module.Finite R M] [Module.Projective R M]

/-- Prescribed lifts of a basis along a semilinear map with radical kernel form a basis
of the finite projective source if the scalar map is surjective and reflects units. -/
theorem exists_basis_coe_eq_of_ker_le_jacobson (f : M →ₛₗ[σ] N)
    (hk : f.ker ≤ Module.jacobson R M) (b : Basis ι S N) (v : ι → M)
    (hv : ∀ i, f (v i) = b i) : ∃ e : Basis ι R M, ⇑e = v := by
  have hm : (span R (Set.range v)).map f = ⊤ := by
    have he : f ∘ v = ⇑b := funext hv
    rw [map_span, ← Set.range_comp, he, b.span_eq]
  have hs : span R (Set.range v) = ⊤ := by
    apply (isSuperfluous_of_le_jacobson hk).eq_top_of_sup_eq_top
    rw [sup_comm, ← comap_map_eq, hm, comap_top]
  refine ⟨Basis.mk ?_ hs.ge, Basis.coe_mk ..⟩
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton R := subsingleton_iff_zero_eq_one.mp (isUnit_zero_iff.mp
      (isUnit_of_map_unit σ 0 (by rw [Subsingleton.elim (σ 0) 1]; exact isUnit_one)))
    exact linearIndependent_of_subsingleton
  have : Module.Finite S N := Module.Finite.of_surjective f (by
    rw [← range_eq_top, ← Submodule.map_top, ← hs, hm])
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let g := Fintype.linearCombination R v
  have hg : IsProjectiveCover g := by
    refine ⟨inferInstance, range_eq_top.mp ((Fintype.range_linearCombination R v).trans hs),
      isSuperfluous_of_le_jacobson ?_⟩
    intro x hx
    have h : ∑ i, σ (x i) • b i = 0 := by
      simpa only [g, Fintype.linearCombination_apply, map_sum, map_smulₛₗ, hv, map_zero]
        using congrArg f (mem_ker.mp hx)
    have hx' := Fintype.linearIndependent_iff.mp b.linearIndependent (σ ∘ x) h
    apply Ring.jacobson_smul_top_le R (ι → R)
    rw [(Pi.basisFun R ι).mem_smul_top_iff]
    intro i
    apply TauCeti.Ring.ker_le_jacobson_of_isLocalHom σ
    rw [Pi.basisFun_repr, RingHom.mem_ker]
    exact hx' i
  exact linearIndependent_iff_injective_fintypeLinearCombination.mpr hg.bijective_of_projective.1

end LinearMap
