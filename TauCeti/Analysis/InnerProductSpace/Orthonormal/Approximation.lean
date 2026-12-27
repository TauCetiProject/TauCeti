/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.Normed.Module.LinearIndependent

/-!
# Orthonormal approximation in a dense subspace

A finite orthonormal family in an inner product space can be approximated, coordinate by
coordinate, by an exactly orthonormal family in any dense linear subspace. This allows
finite orthonormal systems to be chosen with additional regularity, for example with simple
function representatives in an `L²` space. Neither the ambient space nor the subspace needs
to be complete.

The argument uses continuity of normalized Gram–Schmidt at a linearly independent family.
-/

public section

open Filter InnerProductSpace Set Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem exists_orthonormal_fin_mem_submodule {n : ℕ} {e : Fin n → E}
    (he : Orthonormal 𝕜 e) {S : Submodule 𝕜 E} (hS : Dense (S : Set E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fin n → E, Orthonormal 𝕜 f ∧ (∀ i, f i ∈ S) ∧ ∀ i, ‖f i - e i‖ < ε := by
  have hfix : gramSchmidtNormed 𝕜 e = e := by
    ext i
    exact gramSchmidtNormed_eq_self_of_inner_eq_zero
      (fun j hj ↦ he.inner_eq_zero hj.ne) (he.norm_eq_one i)
  have hcont : ContinuousAt (fun v : Fin n → E ↦ gramSchmidtNormed 𝕜 v) e := by
    exact continuousAt_pi.mpr fun i ↦ ContinuousAt.gramSchmidtNormed i
      (fun j _ ↦ (continuous_apply j).continuousAt) (he.linearIndependent.linearIndepOn _)
  have hnear : ∀ᶠ v : Fin n → E in 𝓝 e, ∀ i, ‖gramSchmidtNormed 𝕜 v i - e i‖ < ε := by
    apply eventually_all.mpr
    intro i
    have hi : ContinuousAt (fun v ↦ gramSchmidtNormed 𝕜 v i - e i) e :=
      ((continuous_apply i).continuousAt.comp hcont).sub continuousAt_const
    exact hi.norm.eventually_lt_const (by simpa [hfix] using hε)
  have hind : ∀ᶠ v : Fin n → E in 𝓝 e, LinearIndependent 𝕜 v :=
    TauCeti.isOpen_setOfPred_linearIndependent.eventually_mem he.linearIndependent
  obtain ⟨v, hv, hli, hvε⟩ :=
    (dense_pi univ (fun _ _ ↦ hS)).inter_nhds_nonempty (hind.and hnear)
  refine ⟨gramSchmidtNormed 𝕜 v, gramSchmidtNormed_orthonormal hli, ?_, hvε⟩
  intro i
  rw [gramSchmidtNormed]
  apply S.smul_mem
  apply Submodule.span_le.mpr ?_ (gramSchmidt_mem_span 𝕜 v (le_refl i))
  rintro _ ⟨j, _, rfl⟩
  exact hv j (mem_univ j)

/-- A finite orthonormal family can be approximated arbitrarily closely by an orthonormal
family of vectors in any dense linear subspace. -/
theorem Orthonormal.exists_orthonormal_mem_submodule_norm_sub_lt {ι : Type*} [Finite ι]
    {e : ι → E} (he : Orthonormal 𝕜 e) {S : Submodule 𝕜 E} (hS : Dense (S : Set E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ι → E, Orthonormal 𝕜 f ∧ (∀ i, f i ∈ S) ∧ ∀ i, ‖f i - e i‖ < ε := by
  classical
  cases nonempty_fintype ι
  let a := Fintype.equivFin ι
  obtain ⟨f, hf, hfS, hfε⟩ := exists_orthonormal_fin_mem_submodule
    (he.comp a.symm a.symm.injective) hS hε
  refine ⟨f ∘ a, hf.comp a a.injective, fun i ↦ hfS (a i), fun i ↦ ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hfε (a i)
