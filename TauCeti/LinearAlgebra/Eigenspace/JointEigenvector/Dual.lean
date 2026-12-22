/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Annihilator
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Projection
import TauCeti.Order.SupIndep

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
    (Submodule.dualAnnihilatorEquivOfIsCompl _ _
      ((TauCeti.iSupIndep_iInf_eigenspace f).isCompl_biSup_ne hf χ))

/-- The identification `Module.End.iInfEigenspaceDualMapEquiv` is restriction of functionals. -/
@[simp]
theorem iInfEigenspaceDualMapEquiv_apply [Module.IsTorsionFree R V]
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤) (χ : ι → R)
    (φ : (⨅ i, eigenspace (f i).dualMap (χ i) : Submodule R (Dual R V)))
    (v : (⨅ i, (f i).eigenspace (χ i) : Submodule R V)) :
    iInfEigenspaceDualMapEquiv hf χ φ v = (φ : Dual R V) v := by
  rw [iInfEigenspaceDualMapEquiv, LinearEquiv.trans_apply,
    Submodule.dualAnnihilatorEquivOfIsCompl_apply, LinearEquiv.coe_ofEq_apply]

/-- If the joint eigenspaces of a family span and the one for `χ` is zero, the joint eigenspace of
the transposes for `χ` is zero. -/
theorem iInf_eigenspace_dualMap_eq_bot
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤) {χ : ι → R}
    (h : ⨅ i, (f i).eigenspace (χ i) = ⊥) : ⨅ i, eigenspace (f i).dualMap (χ i) = ⊥ := by
  have htop := hf
  rw [iSup_split_single _ χ, h, bot_sup_eq] at htop
  rw [iInf_eigenspace_dualMap_eq_dualAnnihilator hf, htop, Submodule.dualAnnihilator_top]

/-- If the joint eigenspaces of a family span and only finitely many are nonzero, the joint
eigenspaces of the transposes span the dual. -/
theorem iSup_iInf_eigenspace_dualMap_eq_top [Module.IsTorsionFree R V]
    (hf : ⨆ χ : ι → R, ⨅ i, (f i).eigenspace (χ i) = ⊤)
    (hfin : {χ : ι → R | ⨅ i, (f i).eigenspace (χ i) ≠ ⊥}.Finite) :
    ⨆ χ : ι → R, ⨅ i, eigenspace (f i).dualMap (χ i) = ⊤ := by
  let E (χ : ι → R) : Submodule R V := ⨅ i, (f i).eigenspace (χ i)
  have : Finite {χ // E χ ≠ ⊥} := hfin.to_subtype
  have := Fintype.ofFinite {χ // E χ ≠ ⊥}
  have hind : iSupIndep fun χ : {χ // E χ ≠ ⊥} => E χ :=
    (TauCeti.iSupIndep_iInf_eigenspace f).comp Subtype.val_injective
  have htop : ⨆ χ : {χ // E χ ≠ ⊥}, E χ = ⊤ := (iSup_ne_bot_subtype E).trans hf
  refine Submodule.eq_top_iff'.mpr fun φ => ?_
  -- `φ` is the sum of its compositions with the projections to the nonzero joint eigenspaces.
  have hφ : φ = ∑ χ : {χ // E χ ≠ ⊥},
      φ ∘ₗ (E χ).subtype ∘ₗ TauCeti.internalProjection hind htop χ := LinearMap.ext fun v => by
    conv_lhs => rw [← TauCeti.sum_coe_internalProjection hind htop v, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [hφ]
  refine Submodule.sum_mem _ fun χ _ => Submodule.mem_iSup_of_mem χ.val ?_
  rw [iInf_eigenspace_dualMap_eq_dualAnnihilator hf, Submodule.mem_dualAnnihilator]
  intro v hv
  have hle : ⨆ (ψ) (_ : ψ ≠ χ.val), E ψ ≤
      LinearMap.ker (TauCeti.internalProjection hind htop χ) := by
    rw [TauCeti.ker_internalProjection]
    refine iSup₂_le fun ψ hψ => ?_
    by_cases h : E ψ = ⊥
    · exact h.le.trans bot_le
    · exact le_iSup₂_of_le ⟨ψ, h⟩ (fun h' => hψ (congrArg Subtype.val h')) le_rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp (hle hv), map_zero,
    map_zero]

end Module.End
