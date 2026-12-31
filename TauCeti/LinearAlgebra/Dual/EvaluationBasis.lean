/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Basis.Span.Extend

/-!
# Bases of point evaluations

Let `V` be a finite-dimensional subspace of functions. Any independent set of
evaluations on `V` extends to a basis of the dual of `V` that consists of evaluations.
The index set of the basis contains the prescribed points. In particular every functional on `V` is
a finite combination of evaluations.
-/

public section

open Set Module

namespace Submodule

variable {G 𝕜 : Type*} [Field 𝕜]

/-- Extend independent evaluations on a subspace of functions to a basis of its dual
consisting of evaluations. -/
theorem exists_basis_dual_proj_comp_subtype (V : Submodule 𝕜 (G → 𝕜)) [Module.Finite 𝕜 V]
    {s : Set G} (hi : LinearIndepOn 𝕜 (fun z ↦ (LinearMap.proj z).comp V.subtype) s) :
    ∃ (t : Set G) (b : Basis t 𝕜 (Dual 𝕜 V)), s ⊆ t ∧
      ∀ i : t, (LinearMap.proj i.val).comp V.subtype = b i := by
  apply hi.exists_basis_of_span_range_eq_top
  apply Submodule.span_eq_top_of_ne_zero
  intro f hf
  have hf' : f.val ≠ 0 := by simpa using hf
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hf'
  exact ⟨_, mem_range_self z, hz⟩

/-- **On a finite-dimensional space of functions every linear functional is a finite combination of
values.** The space is a subspace `S` of `V`, whose elements are functions through the injective map
`e`. -/
theorem exists_forall_dual_apply_eq_sum {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {e : V →ₗ[𝕜] G → 𝕜} (he : Function.Injective e) (S : Submodule 𝕜 V) [Module.Finite 𝕜 S]
    (φ : Dual 𝕜 S) : ∃ (s : Finset G) (c : G → 𝕜), ∀ x : S, φ x = ∑ p ∈ s, c p * e x p := by
  have h : φ ∈ span 𝕜 (range fun p ↦ LinearMap.proj p ∘ₗ e ∘ₗ S.subtype) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun x hx ↦ by
      have hx0 : x = 0 := Subtype.ext <| he <| funext fun p ↦ by
        simpa using (mem_iInf _).1 hx p
      simp [hx0]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  exact ⟨c.support, c, fun x ↦ by simp [← hc, Finsupp.sum, LinearMap.sum_apply]⟩

end Submodule
