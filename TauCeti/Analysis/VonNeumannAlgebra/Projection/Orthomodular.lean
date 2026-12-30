/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
public import TauCeti.Order.Orthomodular.Basic

/-!
# Orthomodularity of the projection lattice of a von Neumann algebra

For any concrete von Neumann algebra `M` acting on a complex Hilbert space `H`, the complete
ortholattice `M.Projection` of orthogonal projections in `M` satisfies the orthomodular law
`p ⊔ (q ⊓ pᶜ) = q` for `p ≤ q`, and therefore carries a canonical
`TauCeti.SigmaOrthomodularPoset` instance. Orthogonality in this poset coincides with vanishing
of the operator product (`VonNeumannAlgebra.Projection.isOrtho_iff_mul_eq_zero`).

## References

* G. Kalmbach, *Orthomodular Lattices*, Academic Press, 1983.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002.
-/

public section

namespace VonNeumannAlgebra.Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- If `p ≤ q` in `M.Projection` and `q ⊓ pᶜ = ⊥`, then `p = q`. -/
theorem eq_of_le_of_inf_compl_eq_bot {p q : M.Projection} (hpq : p ≤ q)
    (h : q ⊓ pᶜ = ⊥) : p = q := by
  refine le_antisymm hpq ?_
  rw [le_iff_range_le]
  intro x hx
  have hpx_mem : (p : H →L[ℂ] H) x ∈ (p : H →L[ℂ] H).range := ⟨x, rfl⟩
  have hqpx_mem : (p : H →L[ℂ] H) x ∈ (q : H →L[ℂ] H).range :=
    le_iff_range_le.1 hpq hpx_mem
  have hcomp_mem : ((pᶜ : M.Projection) : H →L[ℂ] H) x ∈
      ((q ⊓ pᶜ : M.Projection) : H →L[ℂ] H).range := by
    rw [← toSubmodule_closedRange, closedRange_inf]
    refine ⟨?_, ?_⟩
    · rw [toSubmodule_closedRange, coe_compl]
      have hsub := (q : H →L[ℂ] H).range.sub_mem hx hqpx_mem
      simpa only [SetLike.mem_coe, _root_.sub_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply] using hsub
    · rw [toSubmodule_closedRange]
      exact ⟨x, rfl⟩
  rw [h, coe_bot] at hcomp_mem
  have hzero : ((pᶜ : M.Projection) : H →L[ℂ] H) x = 0 := by
    rw [LinearMap.mem_range] at hcomp_mem
    obtain ⟨y, hy⟩ := hcomp_mem
    simpa using hy.symm
  rw [coe_compl, _root_.sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    sub_eq_zero] at hzero
  exact hzero ▸ hpx_mem

/-- The projection lattice `M.Projection` of a concrete von Neumann algebra is a
σ-orthomodular poset. -/
noncomputable instance instSigmaOrthomodularPoset :
    TauCeti.SigmaOrthomodularPoset M.Projection where
  compl_compl := compl_compl
  compl_anti := fun h ↦ compl_le_compl_iff.2 h
  isLUB_pair_compl p := by
    simpa only [sup_compl_eq_top] using (isLUB_pair (a := p) (b := pᶜ))
  exists_isLUB_pair_of_isOrtho {p q} _ := ⟨p ⊔ q, isLUB_pair⟩
  eq_of_le_of_isGLB_compl_bot {p q} hpq hbot :=
    eq_of_le_of_inf_compl_eq_bot hpq (isGLB_pair.unique hbot)
  exists_isLUB_range_of_pairwise_isOrtho q _ := ⟨⨆ n, q n, isLUB_iSup⟩

/-- **Orthomodular law** for projections in a concrete von Neumann algebra. -/
theorem orthomodular {p q : M.Projection} (hpq : p ≤ q) : p ⊔ (q ⊓ pᶜ) = q :=
  isLUB_pair.unique (TauCeti.isLUB_of_le_of_isGLB_compl hpq isGLB_pair)

/-- Two projections in `M` are orthogonal in the orthomodular-poset sense if and only if their
operator product is zero. -/
theorem isOrtho_iff_mul_eq_zero {p q : M.Projection} :
    TauCeti.IsOrtho p q ↔ (p : H →L[ℂ] H) * q = 0 := by
  rw [TauCeti.isOrtho_def]
  exact le_compl_iff_mul_eq_zero

end VonNeumannAlgebra.Projection
