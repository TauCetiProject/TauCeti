/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Basis.SpanExtend

/-!
# Interpolation in a finite-dimensional space of functions

Every function in a finite-dimensional function space can be recovered from its
values at finitely many points. The points may include any prescribed point at
which some function in the space is nonzero.
-/

public section

open Set Module

namespace Submodule

variable {G 𝕜 : Type*} [Field 𝕜]

/-- Extend independent evaluations on a subspace of functions to a basis of its dual
consisting of evaluations. -/
theorem exists_basis_eval (V : Submodule 𝕜 (G → 𝕜)) [Module.Finite 𝕜 V] {s : Set G}
    (hi : LinearIndepOn 𝕜 (fun z ↦ (LinearMap.proj z).comp V.subtype) s) :
    ∃ (t : Set G) (b : Basis t 𝕜 (Dual 𝕜 V)), s ⊆ t ∧
      ∀ i : t, (LinearMap.proj i.val).comp V.subtype = b i := by
  apply hi.exists_basis_of_span_range_eq_top
  apply Submodule.span_eq_top_of_ne_zero
  intro f hf
  have hf' : f.val ≠ 0 := by simpa using hf
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hf'
  exact ⟨_, mem_range_self z, hz⟩

/-- Choose interpolation points including a prescribed point of nonzero
evaluation. The interpolation functions have the identity value matrix. -/
theorem exists_interpolation_at (V : Submodule 𝕜 (G → 𝕜)) [Module.Finite 𝕜 V] {y : G}
    (hy : ∃ f : V, f.val y ≠ 0) :
    ∃ (d : ℕ) (x : Fin d → G) (b : Fin d → V), y ∈ range x ∧
      (∀ i j, (b j).val (x i) = if i = j then 1 else 0) ∧
      ∀ (f : V) (z : G), f.val z = ∑ i, (b i).val z * f.val (x i) := by
  classical
  let ev : G → Dual 𝕜 V := fun z ↦ (LinearMap.proj z).comp V.subtype
  have ev_apply (z : G) (f : V) : ev z f = f.val z := by simp [ev]
  have hne : ev y ≠ 0 := by
    obtain ⟨f, hf⟩ := hy
    intro he
    apply hf
    rw [← ev_apply, he, LinearMap.zero_apply]
  have hi : LinearIndepOn 𝕜 ev {y} := (linearIndepOn_singleton_iff 𝕜).mpr hne
  obtain ⟨t, a, hyt, ha⟩ := V.exists_basis_eval hi
  have : Finite t := a.linearIndependent.finite
  let _ := Fintype.ofFinite t
  let d := Fintype.card t
  let u := Fintype.equivFin t
  let e := a.reindex u
  let x : Fin d → G := fun i ↦ (u.symm i).val
  have hx (i : Fin d) : ev (x i) = e i := by
    rw [show e = a.reindex u from rfl, Basis.reindex_apply]
    exact ha _
  have hye : y ∈ range x := by
    refine ⟨u ⟨y, hyt (mem_singleton y)⟩, ?_⟩
    simp [x]
  let b : Fin d → V := fun i ↦ (evalEquiv 𝕜 V).symm (e.dualBasis i)
  refine ⟨d, x, b, hye, ?_, ?_⟩
  · intro j k
    rw [← ev_apply, hx]
    simp only [b, apply_evalEquiv_symm_apply, Basis.dualBasis_apply, Basis.repr_self_apply]
  · intro f z
    have hsum := congrArg (fun l : Dual 𝕜 V ↦ l f) (e.sum_repr (ev z))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hsum
    simpa only [← ev_apply, b, hx, apply_evalEquiv_symm_apply, Basis.dualBasis_apply]
      using hsum.symm

end Submodule
