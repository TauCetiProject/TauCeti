/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import TauCeti.LinearAlgebra.Dual.Opposite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Maps from an opposite dual to a projective-injective module

Let `f : K → P` be an injective map of right modules over a ring `A`, with `K` finitely
generated and `P` projective. Restriction along `f` is a left-linear map between the duals
`Hom_A(P, A) → Hom_A(K, A)`, and it need not be surjective. Nevertheless a left-linear map from
`Hom_A(K, A)` to a projective-injective left module vanishes as soon as it vanishes on all
restrictions (`TauCeti.unopDual_hom_eq_zero_of_comp_lcomp_eq_zero`).

The functionals on a projective right module with values in `A` separate its points
(`TauCeti.forall_unopDual_apply_eq_zero_iff`).
-/

public section

namespace TauCeti

universe u v

variable {A : Type u} [Ring A]

/-- The right-linear functionals with values in `A` separate the points of a projective right
module. -/
theorem forall_unopDual_apply_eq_zero_iff {P : Type*} [AddCommGroup P] [Module Aᵐᵒᵖ P]
    [Module.Projective Aᵐᵒᵖ P] (x : P) : (∀ g : P →ₗ[Aᵐᵒᵖ] A, g x = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ (Module.forall_dual_apply_eq_zero_iff Aᵐᵒᵖ x).mp fun φ ↦ ?_,
    fun hx g ↦ by rw [hx, map_zero]⟩
  rw [← MulOpposite.unop_eq_zero_iff, ← opDualCodomainEquiv_symm_apply]
  exact h _

/-- Let `f : K → P` be an injective map from a finitely generated right module to a projective
right module, and let `I` be a projective-injective left module. A left-linear map from the dual
of `K` to `I` is zero if it vanishes on the restrictions of all functionals on `P`. -/
theorem unopDual_hom_eq_zero_of_comp_lcomp_eq_zero {K P : Type*} {I : Type v} [Small.{v} A]
    [AddCommGroup K] [Module Aᵐᵒᵖ K] [Module.Finite Aᵐᵒᵖ K]
    [AddCommGroup P] [Module Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P]
    [AddCommGroup I] [Module A I] [Module.Projective A I] [Module.Injective A I]
    {f : K →ₗ[Aᵐᵒᵖ] P} (hf : Function.Injective f) (l : (K →ₗ[Aᵐᵒᵖ] A) →ₗ[A] I)
    (hl : l ∘ₗ f.lcomp A A = 0) : l = 0 := by
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ K
  obtain ⟨L, hL⟩ := Module.Injective.extension_property A I _ _ _
    (q.lcomp_injective_of_surjective hq) l
  ext a
  refine (Module.forall_dual_apply_eq_zero_iff A (l a)).mp fun ψ ↦ ?_
  -- The functional `ψ ∘ L` on the dual of a finite free module is evaluation at a vector.
  let x := (unopDualEvalEquiv A (Fin m → Aᵐᵒᵖ)).symm (ψ ∘ₗ L)
  have hx (b : K →ₗ[Aᵐᵒᵖ] A) : b (q x) = ψ (l b) := by
    rw [← hL]
    exact apply_unopDualEvalEquiv_symm A _ (ψ ∘ₗ L) (q.lcomp A A b)
  have hz : q x = 0 := by
    refine hf (((forall_unopDual_apply_eq_zero_iff (A := A) (f (q x))).mp fun g ↦ ?_).trans
      (map_zero f).symm)
    have hg : l (f.lcomp A A g) = 0 := LinearMap.congr_fun hl g
    exact (hx (f.lcomp A A g)).trans (by rw [hg, map_zero])
  rw [← hx a, hz, map_zero]

end TauCeti
