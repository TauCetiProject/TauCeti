/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.IntegralFinite.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integral finiteness for scalar operators

On a coefficient domain `E`, a nonzero vector of the one-dimensional module `E` is integrally
finite for multiplication by `a` exactly when `a` is integral over the scalar ring `R`.
The reverse implication uses the finite module `R[a]`; the forward implication is Mathlib's
determinant trick for a nonzero finite invariant submodule.

In particular, in any faithful field algebra, multiplication by the inverse of a nonzero
nonunit of the scalar ring has zero integrally finite part. Thus even a one-dimensional
stable vector space need not have nonzero integrally finite vectors. For the integers of a
local field, taking a uniformizer gives the inverse-uniformizer example.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 8.19 and Remark 8.20 (integral Hecke finiteness).
-/

public section

namespace TauCeti

variable {R E : Type*} [CommRing R] [CommRing E] [IsDomain E] [Algebra R E]

/-- For a scalar operator on a coefficient domain, either the vector is zero or the scalar
is integral over `R`. Both alternatives suffice for integral finiteness. -/
@[simp] theorem isIntegrallyFinite_smul_iff (a x : E) :
    IsIntegrallyFinite R (fun _ : Unit ↦ LinearMap.lsmul E E a) x ↔
      x = 0 ∨ IsIntegral R a := by
  constructor
  · intro h
    obtain ⟨L, hL, hx, hLT⟩ := (isIntegrallyFinite_iff _ _ _).1 h
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · refine Or.inr (isIntegral_of_smul_mem_submodule L ?_ hL a (fun y hy ↦ hLT () y hy))
      intro hL0
      exact hx0 ((Submodule.mem_bot R).1 (hL0 ▸ hx))
  · rintro (rfl | ha)
    · exact IsIntegrallyFinite.zero _
    · have h1 : IsIntegrallyFinite R (fun _ : Unit ↦ LinearMap.lsmul E E a) 1 := by
        apply (isIntegrallyFinite_iff _ _ _).2
        refine ⟨(Algebra.adjoin R {a}).toSubmodule, ha.fg_adjoin_singleton,
          (Algebra.adjoin R {a}).one_mem, ?_⟩
        intro _ y hy
        exact (Algebra.adjoin R {a}).mul_mem (Algebra.subset_adjoin (Set.mem_singleton a)) hy
      simpa using h1.smul x

/-- The inverse of a nonzero nonunit of the scalar ring has no nonzero integrally finite
vectors in a faithful field algebra, despite preserving the one-dimensional coefficient space. -/
theorem integrallyFiniteSubmodule_inv_smul_eq_bot {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] (a : R) (ha : a ≠ 0) (haunit : ¬ IsUnit a) :
    integrallyFiniteSubmodule R
      (fun _ : Unit ↦ LinearMap.lsmul K K (algebraMap R K a)⁻¹) = ⊥ := by
  have hnot : ¬ IsIntegral R (algebraMap R K a)⁻¹ := by
    intro hint
    let S := Algebra.adjoin R {(algebraMap R K a)⁻¹}
    have : Module.Finite R S := Module.Finite.of_fg hint.fg_adjoin_singleton
    have hinj : Function.Injective (algebraMap R S) := by
      intro r s h
      exact FaithfulSMul.algebraMap_injective R K (congrArg (fun z : S ↦ (z : K)) h)
    have : IsLocalHom (algebraMap R S) :=
      (algebraMap_isIntegral_iff.2 (inferInstance : Algebra.IsIntegral R S)).isLocalHom hinj
    have haK : algebraMap R K a ≠ 0 := by
      intro h
      exact ha (FaithfulSMul.algebraMap_injective R K (by simpa using h))
    apply haunit
    apply isUnit_of_map_unit (algebraMap R S) a
    refine isUnit_iff_exists_inv.2 ⟨⟨(algebraMap R K a)⁻¹,
      Algebra.subset_adjoin (Set.mem_singleton _)⟩, ?_⟩
    apply Subtype.ext
    simpa using mul_inv_cancel₀ haK
  ext x
  simp [isIntegrallyFinite_smul_iff, hnot]

end TauCeti
