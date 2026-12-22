/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Annihilator
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Joint eigenspaces of the transposes of a spanning family

Let `V` be a torsion-free module over a domain `R`, and let `f : ι → End V` be a family of
endomorphisms whose joint eigenspaces `V_χ = ⨅ i, eigenspace (f i) (χ i)` span `V`. The operators
`f i` then commute and are simultaneously diagonalizable, and `V_χ` has the sum of the other joint
eigenspaces as a complement. The joint eigenspace for `χ` of the transposes `(f i).dualMap` is the
annihilator of that complement, so restriction identifies it with the dual of `V_χ`. No finiteness
is needed for this. If only finitely many `V_χ` are nonzero, the joint eigenspaces of the transposes
span the dual. Without that hypothesis they need not: for a diagonal operator with infinitely many
eigenvalues, a functional that is nonzero on every eigenspace is not a finite sum of eigenvectors of
the transpose.

## Main results

* `Module.End.isCompl_iInf_eigenspace`: `V_χ` and the sum of the other joint eigenspaces are
  complementary.
* `Module.End.iInf_eigenspace_dualMap_eq_dualAnnihilator`: the joint eigenspace of the transposes
  is an annihilator.
* `Module.End.iInfEigenspaceDualMapEquiv`: it is the dual of `V_χ`, by restriction.
* `Module.End.iSup_iInf_eigenspace_dualMap_eq_top`: the joint eigenspaces of the transposes span
  the dual when only finitely many `V_χ` are nonzero.
-/

public section

namespace Module.End

variable {R V ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
  {f : ι → End R V}

/-- If `V` is torsion-free and the joint eigenspaces of a family span, each has the sum of the
others as a complement. -/
theorem isCompl_iInf_eigenspace [Module.IsTorsionFree R V]
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤) (χ : ι → R) :
    IsCompl (⨅ i, (f i).eigenspace (χ i)) (⨆ (ψ) (_ : ψ ≠ χ), ⨅ i, (f i).eigenspace (ψ i)) := by
  refine ⟨TauCeti.iSupIndep_iInf_eigenspace f χ, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rw [← hf]
  refine iSup_le fun ψ => ?_
  rcases eq_or_ne ψ χ with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le ψ h le_rfl)

/-- If the joint eigenspaces of a family span, the joint eigenspace of the transposes for `χ`
consists of the functionals vanishing on every joint eigenspace for `ψ ≠ χ`. -/
theorem iInf_eigenspace_dualMap_eq_dualAnnihilator
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤) (χ : ι → R) :
    ⨅ i, eigenspace (f i).dualMap (χ i) =
      (⨆ (ψ) (_ : ψ ≠ χ), ⨅ i, (f i).eigenspace (ψ i)).dualAnnihilator := by
  ext φ
  simp only [Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf, Submodule.mem_dualAnnihilator,
    mem_eigenspace_iff]
  refine ⟨fun hφ ψ hψ v hv => ?_, fun hφ i => LinearMap.ext fun v => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
    have h := LinearMap.congr_fun (hφ i) v
    rw [LinearMap.dualMap_apply, hv i, map_smul, LinearMap.smul_apply, ← sub_eq_zero,
      ← sub_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hi)
  · have hv : v ∈ ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) := hf ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem ψ v hv =>
      have hv' : ∀ i, f i v = ψ i • v := by simpa [Submodule.mem_iInf] using hv
      rw [LinearMap.dualMap_apply, hv' i, map_smul, LinearMap.smul_apply]
      rcases eq_or_ne ψ χ with rfl | h
      · rfl
      · rw [hφ ψ h v hv', smul_zero, smul_zero]
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

/-- If the joint eigenspaces of a family span, restriction identifies the joint eigenspace of the
transposes for `χ` with the dual of the joint eigenspace of the family for `χ`. -/
noncomputable def iInfEigenspaceDualMapEquiv [Module.IsTorsionFree R V]
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤) (χ : ι → R) :
    (⨅ i, eigenspace (f i).dualMap (χ i) : Submodule R (Dual R V)) ≃ₗ[R]
      Dual R (⨅ i, (f i).eigenspace (χ i) : Submodule R V) :=
  (LinearEquiv.ofEq _ _ (iInf_eigenspace_dualMap_eq_dualAnnihilator hf χ)).trans
    (Submodule.dualAnnihilatorEquivOfIsCompl _ _ (isCompl_iInf_eigenspace hf χ))

/-- The identification `Module.End.iInfEigenspaceDualMapEquiv` is restriction of functionals. -/
@[simp]
theorem iInfEigenspaceDualMapEquiv_apply [Module.IsTorsionFree R V]
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤) (χ : ι → R)
    (φ : (⨅ i, eigenspace (f i).dualMap (χ i) : Submodule R (Dual R V)))
    (v : (⨅ i, (f i).eigenspace (χ i) : Submodule R V)) :
    iInfEigenspaceDualMapEquiv hf χ φ v = (φ : Dual R V) v := by
  rw [iInfEigenspaceDualMapEquiv, LinearEquiv.trans_apply,
    Submodule.dualAnnihilatorEquivOfIsCompl_apply, LinearEquiv.coe_ofEq_apply]

/-- If the joint eigenspaces of a family span and only finitely many are nonzero, the joint
eigenspaces of the transposes span the dual. -/
theorem iSup_iInf_eigenspace_dualMap_eq_top [Module.IsTorsionFree R V]
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤)
    (hfin : {χ : ι → R | ⨅ i, (f i).eigenspace (χ i) ≠ ⊥}.Finite) :
    ⨆ χ : ι → R, ⨅ i, eigenspace (f i).dualMap (χ i) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun φ => ?_
  let π : (ι → R) → End R V := fun χ => Submodule.projection _ _ (isCompl_iInf_eigenspace hf χ)
  -- `φ` is the sum of its compositions with the projections to the nonzero joint eigenspaces.
  have hφ : φ = ∑ χ ∈ hfin.toFinset, φ ∘ₗ π χ := by
    ext v
    have hv : v ∈ ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) := hf ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem χ v hv =>
      rw [LinearMap.sum_apply, Finset.sum_eq_single χ]
      · rw [LinearMap.comp_apply, Submodule.projection_apply_of_mem_left _ hv]
      · intro ψ _ hψ
        rw [LinearMap.comp_apply, (Submodule.projection_apply_eq_zero_iff _).mpr, map_zero]
        exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hψ.symm hv)
      · intro hχ
        have h0 : v = 0 := by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hχ
          rwa [hχ, Submodule.mem_bot] at hv
        rw [h0, map_zero]
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
  rw [hφ]
  refine Submodule.sum_mem _ fun χ _ => Submodule.mem_iSup_of_mem χ ?_
  rw [iInf_eigenspace_dualMap_eq_dualAnnihilator hf, Submodule.mem_dualAnnihilator]
  intro v hv
  rw [LinearMap.comp_apply, (Submodule.projection_apply_eq_zero_iff _).mpr hv, map_zero]

end Module.End
