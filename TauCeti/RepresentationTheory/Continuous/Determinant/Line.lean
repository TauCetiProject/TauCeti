/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Dual
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.ExteriorPower
public import TauCeti.RepresentationTheory.Continuous.Determinant.Operations

/-!
# The determinant line of a continuous representation

For a continuous action on a finite projective module, `TauCeti.ContinuousRep.detLineRep`
is the induced action on its invertible determinant line. The action is scalar, given by
the determinant character, but the line need not admit a basis. A trivialization identifies
this representation with the character on the coefficient ring.

In constant rank this is the top exterior power. For varying rank the same construction
uses `TauCeti.projectiveDeterminant` and the maps of exterior algebras on each rank locus.
The line is functorial in isomorphisms, carries direct sums to tensor products and commutes
with contragredients, restriction and extension of scalars.

## References

* The Stacks Project, Tag 0FJ9, on determinants of finite projective modules.
-/

public section

open Module TensorProduct

namespace TauCeti.ContinuousRep

variable {Γ A M N P : Type*} [Group Γ] [TopologicalSpace Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [Module.Finite A M] [Module.Projective A M]
  [TopologicalSpace (projectiveDeterminant A M)] [IsModuleTopology A (projectiveDeterminant A M)]

/-- The induced representation on the invertible determinant line, with the module topology.
No trivialization or constant-rank hypothesis is needed. -/
noncomputable def detLineRep (ρ : ContinuousRep Γ A M) :
    ContinuousRep Γ A (projectiveDeterminant A M) where
  toRepresentation := LinearMap.projectiveDeterminantMapMonoidHom.comp ρ.toRepresentation
  continuous_action := by
    have := IsModuleTopology.toContinuousSMul A (projectiveDeterminant A M)
    refine ((ρ.continuous_projectiveDet_apply.comp continuous_fst).smul continuous_snd).congr
      fun p ↦ ?_
    simp [coe_toRepresentation]

@[simp]
theorem toRepresentation_detLineRep (ρ : ContinuousRep Γ A M) :
    ρ.detLineRep.toRepresentation =
      LinearMap.projectiveDeterminantMapMonoidHom.comp ρ.toRepresentation :=
  (rfl)

/-- The operator on the line is induced by the operator on the original module. -/
theorem detLineRep_apply (ρ : ContinuousRep Γ A M) (g : Γ) :
    ρ.detLineRep g = (ρ g).projectiveDeterminantMap rfl := by
  simp [detLineRep]

/-- The determinant character acts by scalar multiplication on the line. -/
@[simp]
theorem detLineRep_apply_apply (ρ : ContinuousRep Γ A M) (g : Γ)
    (x : projectiveDeterminant A M) : ρ.detLineRep g x = (ρ.det g : A) • x := by
  rw [detLineRep_apply, LinearMap.projectiveDeterminantMap_apply, coe_det_apply]

/-- In the exterior algebra the action is the restriction of the induced algebra map. -/
theorem coe_detLineRep_apply (ρ : ContinuousRep Γ A M) (g : Γ) (x : projectiveDeterminant A M) :
    (ρ.detLineRep g x : ExteriorAlgebra A M) = ExteriorAlgebra.map (ρ g) x := by
  rw [detLineRep_apply, LinearMap.coe_projectiveDeterminantMap_apply]

/-- The determinant character of the line recovers that of the original representation. -/
@[simp]
theorem det_detLineRep (ρ : ContinuousRep Γ A M) : ρ.detLineRep.det = ρ.det := by
  ext g
  simp only [coe_det_apply, detLineRep_apply, LinearMap.projectiveDeterminantMap_eq_smul_id,
    LinearMap.projectiveDet_smul_id (R := A) (d := 1)
      (M := ↥(projectiveDeterminant A M))
      (fun p ↦ by simp [rankAtStalk_projectiveDeterminant]), pow_one]

/-- Restricting the determinant line gives the determinant line of the restriction. -/
@[simp]
theorem res_detLineRep {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ']
    (ρ : ContinuousRep Γ A M) (φ : Γ' →ₜ* Γ) :
    ρ.detLineRep.res φ = (ρ.res φ).detLineRep :=
  ext fun _ _ ↦ by rw [res_apply, detLineRep_apply, detLineRep_apply, res_apply]

/-- The determinant line of a trivial action is trivial as an action on the same line. -/
@[simp]
theorem detLineRep_trivial :
    (trivial Γ A M).detLineRep = trivial Γ A (projectiveDeterminant A M) :=
  ext fun _ _ ↦ by rw [detLineRep_apply_apply, det_trivial]; simp

section Isomorphisms

variable [AddCommGroup N] [Module A N] [TopologicalSpace N] [IsModuleTopology A N]
  [Module.Finite A N] [Module.Projective A N]
  [TopologicalSpace (projectiveDeterminant A N)] [IsModuleTopology A (projectiveDeterminant A N)]
  {ρ : ContinuousRep Γ A M} {σ : ContinuousRep Γ A N}

/-- An isomorphism of representations induces the exterior-algebra isomorphism on their lines. -/
noncomputable def Iso.detLineRep (e : Iso ρ σ) : Iso ρ.detLineRep σ.detLineRep :=
  Iso.ofEquiv (.mk e.toRepresentationEquiv.toLinearEquiv.projectiveDeterminantCongr fun g ↦
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
        detLineRep_apply_apply, e.det_eq, map_smul])

@[simp]
theorem Iso.detLineRep_apply (e : Iso ρ σ) (x : projectiveDeterminant A M) :
    e.detLineRep x = e.toRepresentationEquiv.toLinearEquiv.projectiveDeterminantCongr x := by
  simp [Iso.detLineRep]

@[simp]
theorem Iso.detLineRep_refl (ρ : ContinuousRep Γ A M) :
    (Iso.refl ρ).detLineRep = Iso.refl ρ.detLineRep := by
  apply Iso.ext
  intro x
  rw [Iso.detLineRep_apply, Iso.toRepresentationEquiv_refl, Iso.refl_apply]
  exact DFunLike.congr_fun LinearEquiv.projectiveDeterminantCongr_refl x

@[simp]
theorem Iso.detLineRep_trans [AddCommGroup P] [Module A P] [TopologicalSpace P]
    [IsModuleTopology A P] [Module.Finite A P] [Module.Projective A P]
    [TopologicalSpace (projectiveDeterminant A P)] [IsModuleTopology A (projectiveDeterminant A P)]
    {τ : ContinuousRep Γ A P} (e : Iso ρ σ) (f : Iso σ τ) :
    (e.trans f).detLineRep = e.detLineRep.trans f.detLineRep := by
  apply Iso.ext
  intro x
  simp only [Iso.detLineRep_apply, Iso.trans_apply, Iso.toRepresentationEquiv_trans]
  exact DFunLike.congr_fun (e.toRepresentationEquiv.toLinearEquiv.projectiveDeterminantCongr_trans
    f.toRepresentationEquiv.toLinearEquiv) x

@[simp]
theorem Iso.symm_detLineRep (e : Iso ρ σ) : e.detLineRep.symm = e.symm.detLineRep := by
  have h : e.detLineRep.trans e.symm.detLineRep = Iso.refl ρ.detLineRep := by
    rw [← Iso.detLineRep_trans, Iso.self_trans_symm, Iso.detLineRep_refl]
  refine Iso.ext fun x ↦ ?_
  simpa only [Iso.trans_apply, Iso.apply_symm_apply, Iso.refl_apply] using
    (DFunLike.congr_fun h (e.detLineRep.symm x)).symm

variable [TopologicalSpace (projectiveDeterminant A M ⊗[A] projectiveDeterminant A N)]
  [IsModuleTopology A (projectiveDeterminant A M ⊗[A] projectiveDeterminant A N)]
  [TopologicalSpace (projectiveDeterminant A (M × N))]
  [IsModuleTopology A (projectiveDeterminant A (M × N))]

/-- The wedge product identifies the tensor product of determinant lines with the
determinant line of a direct sum, with the first summand on the left. -/
noncomputable def detLineRepProdIso (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    Iso (ρ.detLineRep.tprod σ.detLineRep) (ρ.prod σ).detLineRep :=
  Iso.ofEquiv (.mk (projectiveDeterminantProdEquiv A M N) fun g ↦ by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
      tprod_apply_tmul, detLineRep_apply_apply, det_prod, MonoidHom.mul_apply, Units.val_mul,
      ← smul_tmul', tmul_smul, map_smul, mul_smul]
    exact smul_comm _ _ _)

@[simp]
theorem detLineRepProdIso_apply (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N)
    (x : projectiveDeterminant A M ⊗[A] projectiveDeterminant A N) :
    ρ.detLineRepProdIso σ x = projectiveDeterminantProdEquiv A M N x := by
  simp [detLineRepProdIso]

end Isomorphisms

section BaseChange

variable (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [Algebra A B] [ContinuousSMul A B]
  [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (B ⊗[A] projectiveDeterminant A M)]
  [IsModuleTopology B (B ⊗[A] projectiveDeterminant A M)]
  [TopologicalSpace (projectiveDeterminant B (B ⊗[A] M))]
  [IsModuleTopology B (projectiveDeterminant B (B ⊗[A] M))]

/-- The determinant line commutes with continuous coefficient extension. -/
noncomputable def detLineRepBaseChangeIso (ρ : ContinuousRep Γ A M) :
    Iso (ρ.detLineRep.baseChange B) (ρ.baseChange B).detLineRep :=
  Iso.ofEquiv (.mk (projectiveDeterminantBaseChangeEquiv A M B) fun g ↦
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
        baseChange_apply, detLineRep_apply,
        LinearMap.projectiveDeterminantMap_baseChange])

@[simp]
theorem detLineRepBaseChangeIso_apply (ρ : ContinuousRep Γ A M)
    (x : B ⊗[A] projectiveDeterminant A M) :
    ρ.detLineRepBaseChangeIso B x = projectiveDeterminantBaseChangeEquiv A M B x := by
  simp [detLineRepBaseChangeIso]

end BaseChange

section Dual

variable [ContinuousInv Γ] [TopologicalSpace (Dual A M)] [IsModuleTopology A (Dual A M)]
  [TopologicalSpace (projectiveDeterminant A (Dual A M))]
  [IsModuleTopology A (projectiveDeterminant A (Dual A M))]
  [TopologicalSpace (Dual A (projectiveDeterminant A M))]
  [IsModuleTopology A (Dual A (projectiveDeterminant A M))]

/-- The determinant of the contragredient is the contragredient of the determinant
line, via the perfect pairing on the two lines. -/
noncomputable def detLineRepDualIso (ρ : ContinuousRep Γ A M) :
    Iso ρ.dual.detLineRep ρ.detLineRep.dual :=
  Iso.ofEquiv (.mk (projectiveDeterminantDualEquiv A M) fun g ↦
    LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
        detLineRep_apply_apply, det_dual, MonoidHom.inv_apply, dual_apply_apply, map_inv,
        map_smul, LinearMap.smul_apply])

@[simp]
theorem detLineRepDualIso_apply (ρ : ContinuousRep Γ A M)
    (φ : projectiveDeterminant A (Dual A M)) :
    ρ.detLineRepDualIso φ = projectiveDeterminantDualEquiv A M φ := by
  simp [detLineRepDualIso]

end Dual

section ConstantRank

variable {d : ℕ} [TopologicalSpace (⋀[A]^d M)] [IsModuleTopology A (⋀[A]^d M)]

/-- At constant rank `d`, the determinant representation is the top exterior power. -/
noncomputable def detLineRepExteriorPowerIso (ρ : ContinuousRep Γ A M)
    (hd : ∀ p, rankAtStalk (R := A) M p = d) :
    Iso ρ.detLineRep (ρ.exteriorPower d) :=
  Iso.ofEquiv (.mk (LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank hd)) fun g ↦
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
        detLineRep_apply_apply, coe_det_apply, map_smul, exteriorPower_apply,
        _root_.exteriorPower.map_eq_projectiveDet_smul_id hd, LinearMap.smul_apply,
        LinearMap.id_apply])

@[simp]
theorem coe_detLineRepExteriorPowerIso_apply (ρ : ContinuousRep Γ A M)
    (hd : ∀ p, rankAtStalk (R := A) M p = d) (x : projectiveDeterminant A M) :
    (ρ.detLineRepExteriorPowerIso hd x : ExteriorAlgebra A M) = x := by
  simp [detLineRepExteriorPowerIso]

end ConstantRank

section Trivialization

variable [ContinuousInv Γ]

/-- Any trivialization of the determinant line identifies its action with the character
on the coefficient ring. For a finite ordered basis `b` take `b.projectiveDeterminantEquiv`. -/
noncomputable def detLineRepOfCharacterIso (ρ : ContinuousRep Γ A M)
    (e : projectiveDeterminant A M ≃ₗ[A] A) :
    Iso ρ.detLineRep (ofCharacter ρ.continuousDet) :=
  Iso.ofEquiv (.mk e fun g ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
      detLineRep_apply_apply, map_smul, smul_eq_mul, ofCharacter_apply, coe_continuousDet])

@[simp]
theorem detLineRepOfCharacterIso_apply (ρ : ContinuousRep Γ A M)
    (e : projectiveDeterminant A M ≃ₗ[A] A) (x : projectiveDeterminant A M) :
    ρ.detLineRepOfCharacterIso e x = e x := by
  simp [detLineRepOfCharacterIso]

/-- The determinant line is isomorphic to the character representation precisely when
the underlying invertible module is trivializable. -/
theorem nonempty_detLineRep_iso_ofCharacter_iff (ρ : ContinuousRep Γ A M) :
    Nonempty (Iso ρ.detLineRep (ofCharacter ρ.continuousDet)) ↔
      Nonempty (projectiveDeterminant A M ≃ₗ[A] A) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toRepresentationEquiv.toLinearEquiv⟩,
    fun ⟨e⟩ ↦ ⟨ρ.detLineRepOfCharacterIso e⟩⟩

end Trivialization

end TauCeti.ContinuousRep
