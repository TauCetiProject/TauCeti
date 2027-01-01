/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# The projection formula for continuous induction

Let `H` be an open subgroup of finite index of a locally compact group `Γ`, `ρ` a continuous
representation of `Γ` on a finite module `M` and `σ` a continuous representation of `H` on a finite
module `U`, all with their module topologies. The **projection formula** identifies the
representation of `Γ` induced from the tensor product of the restriction of `ρ` to `H` with `σ`
with the tensor product of `ρ` and the induced representation of `σ`:

`M ⊗ Ind_H^Γ U ≅ Ind_H^Γ (Res_H M ⊗ U)`, `m ⊗ f ↦ (x ↦ ρ(x) m ⊗ f(x))`

(`TauCeti.ContinuousRep.tprodIndIso`). The function `x ↦ ρ(x) m ⊗ f(x)` is `H`-equivariant for the
diagonal action. To see that the map is bijective, evaluate on a finite right transversal `S` of
`H`: both sides become functions on `S` (`TauCeti.ContinuousRep.indVEquivPi`), and in these
coordinates the map is `TensorProduct.piRight` followed by `ρ(s) ⊗ id` in the coordinate `s`. The
resulting isomorphism does not depend on `S` (`TauCeti.ContinuousRep.tprodIndIso_tmul_apply`).

## Main definitions

* `TauCeti.ContinuousRep.tprodIndIso`: the projection formula
  `ρ ⊗ Ind_H^Γ σ ≅ Ind_H^Γ (Res_H ρ ⊗ σ)` as an isomorphism of continuous representations.
* `TauCeti.ContinuousRep.indTwistIso`: the case of a character `χ` of `Γ`, for any subgroup `H`: the
  twist of `Ind_H^Γ σ` by `χ` is induced from the twist of `σ` by `χ|_H`.
-/

public section

open TensorProduct

namespace TauCeti

namespace ContinuousRep

variable {Γ A M U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M]
  [AddCommGroup U] [Module A U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [IsModuleTopology A U] [Module.Finite A U]
  [TopologicalSpace (M ⊗[A] U)] [IsModuleTopology A (M ⊗[A] U)]
  {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) {S : Set Γ}
  (hS : Subgroup.IsComplement (H : Set Γ) S) [Finite S]
  (ρ : ContinuousRep Γ A M) (σ : ContinuousRep H A U)

/-- The linear equivalence `M ⊗ Ind_H^Γ U ≃ Ind_H^Γ (Res_H M ⊗ U)` of the projection formula,
built in the coordinates of a finite right transversal `S`. -/
noncomputable def tprodIndLinearEquiv :
    haveI := IsModuleTopology.isTopologicalAddGroup A (M ⊗[A] U)
    M ⊗[A] indV H σ ≃ₗ[A] indV H ((ρ.res (ContinuousMonoidHom.subgroupSubtype H)).tprod σ) :=
  haveI := IsModuleTopology.isTopologicalAddGroup A (M ⊗[A] U)
  haveI := Fintype.ofFinite S
  haveI := Classical.decEq S
  TensorProduct.congr (LinearEquiv.refl A M) (indVEquivPi σ hH hS).toLinearEquiv ≪≫ₗ
    TensorProduct.piRight A A M (fun _ : S ↦ U) ≪≫ₗ
    LinearEquiv.piCongrRight
      (fun s : S ↦ TensorProduct.congr
        (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toRepresentation.asGroupHom s))
        (LinearEquiv.refl A U)) ≪≫ₗ
    (indVEquivPi _ hH hS).symm.toLinearEquiv

/-- **The projection formula on pure tensors.** `m ⊗ f ↦ (x ↦ ρ(x) m ⊗ f(x))`; in particular the
map does not depend on the transversal. -/
@[simp]
theorem tprodIndLinearEquiv_tmul_apply (m : M) (f : indV H σ) (x : Γ) :
    haveI := IsModuleTopology.isTopologicalAddGroup A (M ⊗[A] U)
    (tprodIndLinearEquiv hH hS ρ σ (m ⊗ₜ f) : C(Γ, M ⊗[A] U)) x =
      ρ x m ⊗ₜ (f : C(Γ, U)) x := by
  classical
  have hx := hS.equiv_fst_mul_equiv_snd x
  have hf := (mem_indV _).1 f.property (hS.equiv x).1 (hS.equiv x).2
  rw [hx] at hf
  simp only [tprodIndLinearEquiv, LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, piRight_apply, piRightHom_tmul,
    LinearEquiv.piCongrRight_apply, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    Representation.asGroupHom_apply, coe_toRepresentation, indVEquivPi_symm_apply,
    transversalExtend_apply, tprod_apply_tmul, res_apply, indVEquivPi_apply,
    ContinuousMonoidHom.subgroupSubtype_apply]
  have hρ : ρ x m = ρ (hS.equiv x).1 (ρ (hS.equiv x).2 m) := by
    conv_lhs => rw [← hx]
    rw [map_mul, mul_apply_eq_comp]
  rw [hf, hρ]

/-- **The projection formula** for continuous induction from an open subgroup of finite index:
`ρ ⊗ Ind_H^Γ σ ≅ Ind_H^Γ (Res_H ρ ⊗ σ)`, `m ⊗ f ↦ (x ↦ ρ(x) m ⊗ f(x))`. The topology on
`M ⊗ Ind_H^Γ U` is its module topology. -/
noncomputable def tprodIndIso [LocallyCompactSpace Γ] [TopologicalSpace (M ⊗[A] indV H σ)]
    [IsModuleTopology A (M ⊗[A] indV H σ)] :
    haveI := IsModuleTopology.isTopologicalAddGroup A (M ⊗[A] U)
    haveI := isModuleTopology_indV σ hH hS
    haveI := Module.Finite.equiv (indVEquivPi σ hH hS).symm.toLinearEquiv
    Iso (ρ.tprod (ind H σ)) (ind H ((ρ.res (ContinuousMonoidHom.subgroupSubtype H)).tprod σ)) :=
  haveI := IsModuleTopology.isTopologicalAddGroup A (M ⊗[A] U)
  haveI := isModuleTopology_indV σ hH hS
  haveI := Module.Finite.equiv (indVEquivPi σ hH hS).symm.toLinearEquiv
  haveI := isModuleTopology_indV
    ((ρ.res (ContinuousMonoidHom.subgroupSubtype H)).tprod σ) hH hS
  Iso.ofEquiv (Representation.Equiv.mk (tprodIndLinearEquiv hH hS ρ σ) fun g ↦
    TensorProduct.ext' fun m f ↦ Subtype.ext (ContinuousMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
        tprod_apply_tmul,
        tprodIndLinearEquiv_tmul_apply, ind_apply_apply, map_mul, mul_apply_eq_comp]))

/-- `tprodIndIso` on pure tensors: `m ⊗ f ↦ (x ↦ ρ(x) m ⊗ f(x))`. -/
@[simp]
theorem tprodIndIso_tmul_apply [LocallyCompactSpace Γ] [TopologicalSpace (M ⊗[A] indV H σ)]
    [IsModuleTopology A (M ⊗[A] indV H σ)] (m : M) (f : indV H σ) (x : Γ) :
    haveI := IsModuleTopology.isTopologicalAddGroup A (M ⊗[A] U)
    haveI := isModuleTopology_indV σ hH hS
    haveI := Module.Finite.equiv (indVEquivPi σ hH hS).symm.toLinearEquiv
    (tprodIndIso hH hS ρ σ (m ⊗ₜ f) : C(Γ, M ⊗[A] U)) x = ρ x m ⊗ₜ (f : C(Γ, U)) x := by
  have := isModuleTopology_indV
    ((ρ.res (ContinuousMonoidHom.subgroupSubtype H)).tprod σ) hH hS
  rw [tprodIndIso, Iso.ofEquiv_apply]
  exact tprodIndLinearEquiv_tmul_apply hH hS ρ σ m f x

section Twist

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [CommRing A] [TopologicalSpace A] [AddCommGroup U] [Module A U]
  [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul A U] {H : Subgroup Γ}

/-- **The projection formula for a character**: the twist of `Ind_H^Γ σ` by a continuous character
`χ` of `Γ` is induced from the twist of `σ` by the restriction of `χ` to `H`. A function `f`
corresponds to `x ↦ χ x • f x`. In contrast to `TauCeti.ContinuousRep.tprodIndIso`, neither the
index of `H` nor the module `U` has to be finite. -/
noncomputable def indTwistIso (σ : ContinuousRep H A U) (χ : Γ →ₜ* Aˣ) :
    Iso ((ind H σ).twist χ) (ind H (σ.twist (χ.comp (ContinuousMonoidHom.subgroupSubtype H)))) where
  toRepresentationEquiv := .mk
    { toFun f := ⟨⟨fun x ↦ (χ x : A) • (f : C(Γ, U)) x, by fun_prop⟩, (mem_indV _).2 fun h x ↦ by
        simp [(mem_indV _).1 f.property h x, mul_smul, smul_comm (χ x : A)]⟩
      map_add' f g := Subtype.ext (ContinuousMap.ext fun x ↦ smul_add _ _ _)
      map_smul' a f := Subtype.ext (ContinuousMap.ext fun x ↦ smul_comm _ _ _)
      invFun f := ⟨⟨fun x ↦ (↑(χ x)⁻¹ : A) • (f : C(Γ, U)) x, by fun_prop⟩,
        (mem_indV _).2 fun h x ↦ by
          simp [(mem_indV _).1 f.property h x, smul_smul, ← Units.val_mul]⟩
      left_inv f := Subtype.ext (ContinuousMap.ext fun x ↦ by
        simp [smul_smul, ← Units.val_mul])
      right_inv f := Subtype.ext (ContinuousMap.ext fun x ↦ by
        simp [smul_smul, ← Units.val_mul]) } fun g ↦
    LinearMap.ext fun f ↦ Subtype.ext (ContinuousMap.ext fun x ↦ by simp [mul_smul])
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (Units.continuous_val.comp (χ.continuous.comp continuous_snd)).smul
      ((continuous_subtypeVal.comp continuous_fst).eval continuous_snd)
  continuous_invFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (Units.continuous_val.comp (χ.continuous.inv.comp continuous_snd)).smul
      ((continuous_subtypeVal.comp continuous_fst).eval continuous_snd)

@[simp]
theorem indTwistIso_apply_apply (σ : ContinuousRep H A U) (χ : Γ →ₜ* Aˣ) (f : indV H σ) (x : Γ) :
    (indTwistIso σ χ f : C(Γ, U)) x = (χ x : A) • (f : C(Γ, U)) x :=
  (rfl)

@[simp]
theorem indTwistIso_symm_apply_apply (σ : ContinuousRep H A U) (χ : Γ →ₜ* Aˣ)
    (f : indV H (σ.twist (χ.comp (ContinuousMonoidHom.subgroupSubtype H)))) (x : Γ) :
    ((indTwistIso σ χ).symm f : C(Γ, U)) x = (↑(χ x)⁻¹ : A) • (f : C(Γ, U)) x := by
  obtain ⟨f, rfl⟩ := (indTwistIso σ χ).surjective f
  simp [smul_smul, ← Units.val_mul]

end Twist

end ContinuousRep

end TauCeti
