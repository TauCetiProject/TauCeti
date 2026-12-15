/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

/-!
# Duality for sheaves of modules on a scheme

The self-duality of a finite free sheaf of modules specializes to the symmetric monoidal category
`X.Modules` on a scheme. This is the local model for duality of finite locally free sheaves.
Gluing these local dualities, the dual-tensor comparison `𝓗om(M, 𝒪_X) ⊗ N ⟶ 𝓗om(M, N)` of a
locally free `𝒪_X`-module of finite type is an isomorphism, so `𝓗om(M, 𝒪_X)` is a left dual of `M`
by `TauCeti.exactPairingOfIsIsoDualTensorIhom`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.ihomObjEquiv_doubleDualMap_apply`: the double-dual map
  sends a section to evaluation at that section;
* `AlgebraicGeometry.Scheme.Modules.exactPairingFree`: a finite free `𝒪_X`-module is
  self-dual;
* `AlgebraicGeometry.Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree`: the dual-tensor
  comparison of a locally free `𝒪_X`-module of finite type is an isomorphism;
* `AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv`: for such a module `M`, linear functionals
  `𝓗om(M, 𝒪_X) ⟶ 𝒪_X` on the dual are global sections `𝒪_X ⟶ M`, a section corresponding to
  evaluation at it.
-/

public section

open CategoryTheory MonoidalCategory Opposite

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u})

/-- The monoidal structure of `X.Modules`, stated for the unfolded type
`SheafOfModules X.ringCatSheaf`, which typeclass search does not see through the definition of
`Scheme.Modules`. -/
local instance monoidalCategorySheafOfModules : MonoidalCategory
    (_root_.SheafOfModules X.ringCatSheaf) :=
  _root_.AlgebraicGeometry.Scheme.Modules.instMonoidalCategory X

/-- The free `𝒪_X`-module on a finite type is self-dual. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.exactPairingFree
    (I : Type u) [Finite I] :
    ExactPairing
      (_root_.SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules)
      (_root_.SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) :=
  @TauCeti.SheafOfModules.exactPairingFree _ _ _ _ _ _ X.sheaf I _

/-- The dual-tensor comparison `𝓗om(M, 𝒪_X) ⊗ N ⟶ 𝓗om(M, N)` of a locally free `𝒪_X`-module of
finite type is an isomorphism. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree
    {X : Scheme.{u}} (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType] :
    IsIso (dualTensorIhom M) :=
  _root_.SheafOfModules.isIso_dualTensorIhom_of_isLocallyFree (R := X.sheaf) M

open MonoidalClosed in
/-- On sections over an open `W`, the double-dual map sends `m` to evaluation at `m`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.ihomObjEquiv_doubleDualMap_apply
    {X : Scheme.{u}} (M : X.Modules) (W : X.Opens)
    (m₁ : Γ(M, W)) (φ₁ : Γ((ihom M).obj (𝟙_ X.Modules), W)) :
    ((((ihom M).obj (𝟙_ X.Modules)).ihomObjEquiv (𝟙_ X.Modules) W
      ((doubleDualMap M).app W m₁)).val.app (op (Over.mk (𝟙 W)))) φ₁ =
      ((M.ihomObjEquiv (𝟙_ X.Modules) W φ₁).val.app (op (Over.mk (𝟙 W)))) m₁ := by
  let M' : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
  let D' := (ihom M').obj (𝟙_ _)
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  let : F.LaxBraided := TauCeti.SheafOfModules.forgetLaxBraided X.sheaf
  let μ := Functor.LaxMonoidal.μ F
  have h1 := (SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) D' (𝟙_ _) W φ₁
    ((doubleDualMap M').val.app (op W) m₁)).symm
  have h2 := (SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) M' (𝟙_ _) W m₁ φ₁).symm
  have hw := congrArg (fun α : D' ⊗ M' ⟶ 𝟙_ _ ↦ α.val.app (op W))
    (whiskerLeft_doubleDualMap_comp_ev M')
  have hμw := congrArg (fun k ↦ k.app (op W))
    (Functor.LaxMonoidal.μ_natural_right F D' (doubleDualMap M'))
  have hμb := congrArg (fun k ↦ k.app (op W)) (Functor.LaxBraided.braided (F := F) D' M')
  simp only [PresheafOfModules.comp_app] at hμw hμb
  let m₁' : ↑(M'.val.obj (op W)) := m₁; let φ₁' : ↑(D'.val.obj (op W)) := φ₁
  have hwl : (D'.val ◁ (doubleDualMap M').val).app (op W)
      (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁') =
      φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] ((doubleDualMap M').val.app (op W) m₁') :=
    ModuleCat.MonoidalCategory.whiskerLeft_apply (R := X.sheaf.obj.obj (op W))
      (D'.val.obj (op W)) ((doubleDualMap M').val.app (op W)) φ₁' m₁'
  have hbr : ((β_ (F.obj D') (F.obj M')).hom.app (op W))
      (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁') = m₁' ⊗ₜ[X.sheaf.obj.obj (op W)] φ₁' := by
    -- The presheaf braiding at `op W` reduces definitionally to `ModuleCat`'s swap on pure tensors.
    rfl
  have hL := (congrArg (((ihom.ev D').app (𝟙_ _)).val.app (op W) ∘
      (μ D' ((ihom D').obj (𝟙_ _))).app (op W)) hwl.symm).trans
    (congrArg (((ihom.ev D').app (𝟙_ _)).val.app (op W))
      (congrArg (fun k ↦ k (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁')) hμw))
  have hR := (congrArg (((ihom.ev M').app (𝟙_ _)).val.app (op W) ∘
      (μ M' D').app (op W)) hbr.symm).trans
    (congrArg (((ihom.ev M').app (𝟙_ _)).val.app (op W))
      (congrArg (fun k ↦ k (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁')) hμb).symm)
  -- Chain the five steps:
  -- 1. `h1`: unfold `ihomObjEquiv` on the double dual via `ihom_ev_app_tmul`.
  -- 2. `hL`: pull `doubleDualMap M'` through `μ` by `μ_natural_right`.
  -- 3. `hw`: replace `D' ◁ doubleDualMap M' ≫ ev` with `(β_ D' M').hom ≫ ev`
  --    (`whiskerLeft_doubleDualMap_comp_ev`).
  -- 4. `hR.symm`: push `(β_ D' M').hom` through `μ` (`LaxBraided.braided`) and evaluate on `tmul`.
  -- 5. `h2.symm`: fold back into `M.ihomObjEquiv` via `ihom_ev_app_tmul`.
  exact h1.trans (hL.trans ((congrArg (fun k ↦
    k ((μ D' M').app (op W) (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁'))) hw).trans
    (hR.symm.trans h2.symm)))

section DualHomUnitEquiv

open MonoidalClosed

variable {X} (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType]

/-- Linear functionals on the dual of a locally free `𝒪_X`-module `M` of finite type are global
sections of `M`: `(𝓗om(M, 𝒪_X) ⟶ 𝒪_X) ≃ (𝒪_X ⟶ M)`. A global section `s` corresponds to
evaluation of functionals at `s` (`Scheme.Modules.dualHomUnitEquiv_symm_apply`). This is
`TauCeti.ExactPairing.homUnitEquiv` for the exact pairing of `𝓗om(M, 𝒪_X)` with `M`. -/
def _root_.AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv :
    ((ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) ≃ (𝟙_ X.Modules ⟶ M) :=
  letI : ExactPairing ((ihom M).obj (𝟙_ X.Modules)) M := exactPairingOfIsIsoDualTensorIhom
  ExactPairing.homUnitEquiv ((ihom M).obj (𝟙_ X.Modules)) M

/-- The global section of a functional `φ` on the dual of `M` applies `φ` after the
coevaluation `𝒪_X ⟶ 𝓗om(M, 𝒪_X) ⊗ M`, the preimage of the identity of `M` under the dual-tensor
comparison. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv_apply
    (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) :
    Scheme.Modules.dualHomUnitEquiv M φ =
      (MonoidalClosed.id M ≫ inv ((dualTensorIhom M).app M)) ≫ φ ▷ M ≫ (λ_ M).hom := by
  let : ExactPairing ((ihom M).obj (𝟙_ X.Modules)) M := exactPairingOfIsIsoDualTensorIhom
  rw [Scheme.Modules.dualHomUnitEquiv, ExactPairing.homUnitEquiv_apply,
    exactPairingOfIsIsoDualTensorIhom_coevaluation]

/-- The zero functional on the dual corresponds to the zero section of `M`. -/
@[simp high]
theorem _root_.AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv_zero :
    Scheme.Modules.dualHomUnitEquiv M 0 = 0 := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  simp only [Scheme.Modules.dualHomUnitEquiv_apply, MonoidalPreadditive.zero_whiskerRight,
    Limits.comp_zero, Limits.zero_comp]

/-- The functional on the dual of `M` of a global section `s` is evaluation at `s`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv_symm_apply
    (s : 𝟙_ X.Modules ⟶ M) :
    (Scheme.Modules.dualHomUnitEquiv M).symm s =
      (λ_ _).inv ≫ s ▷ (ihom M).obj (𝟙_ X.Modules) ≫ (ihom.ev M).app (𝟙_ X.Modules) := by
  let : ExactPairing ((ihom M).obj (𝟙_ X.Modules)) M := exactPairingOfIsIsoDualTensorIhom
  rw [Scheme.Modules.dualHomUnitEquiv, ExactPairing.homUnitEquiv_symm_apply,
    exactPairingOfIsIsoDualTensorIhom_evaluation]

variable {M} {N : X.Modules} [N.IsLocallyFree] [N.IsFiniteType]

/-- Evaluation at a section is natural: evaluating at the image `s ≫ b` of a section under
`b : M ⟶ N` is evaluating at `s` after precomposition with `b`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv_symm_comp
    (s : 𝟙_ X.Modules ⟶ M) (b : M ⟶ N) :
    (Scheme.Modules.dualHomUnitEquiv N).symm (s ≫ b) =
      (pre b).app (𝟙_ X.Modules) ≫ (Scheme.Modules.dualHomUnitEquiv M).symm s := by
  simp [← id_tensor_pre_app_comp_ev, ← whisker_exchange_assoc]

/-- Evaluating the functional `M ⟶ 𝒪_X` of a global section `D` of the dual of `M` at a section
`s` of `M` is evaluating the functional `(dualHomUnitEquiv M).symm s` of `s` at `D`: both are
`D(s)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.comp_uncurry'_eq_comp_dualHomUnitEquiv_symm
    (s : 𝟙_ X.Modules ⟶ M) (D : 𝟙_ X.Modules ⟶ (ihom M).obj (𝟙_ X.Modules)) :
    s ≫ uncurry' D = D ≫ (Scheme.Modules.dualHomUnitEquiv M).symm s := by
  rw [Scheme.Modules.dualHomUnitEquiv_symm_apply, uncurry', uncurry_eq,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp [unitors_equal]

/-- The section of a functional precomposed with the dual of `b : M ⟶ N` is the image under `b`
of the section of the functional. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv_pre_comp
    (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) (b : M ⟶ N) :
    Scheme.Modules.dualHomUnitEquiv N ((pre b).app (𝟙_ X.Modules) ≫ φ) =
      Scheme.Modules.dualHomUnitEquiv M φ ≫ b := by
  rw [← Equiv.eq_symm_apply, Scheme.Modules.dualHomUnitEquiv_symm_comp, Equiv.symm_apply_apply]

/-- Multiplication of a functional on the dual by a global function corresponds to
multiplication of its associated section by that function. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv_comp_globalSectionsSmul
    (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType]
    (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) (c : Γ(X, ⊤)) :
    Scheme.Modules.dualHomUnitEquiv M (φ ≫ Scheme.Modules.globalSectionsSmul _ c) =
      Scheme.Modules.dualHomUnitEquiv M φ ≫ Scheme.Modules.globalSectionsSmul M c := by
  have h : (pre (Scheme.Modules.globalSectionsSmul M c)).app (𝟙_ X.Modules) ≫ φ =
      φ ≫ Scheme.Modules.globalSectionsSmul _ c := by
    rw [Scheme.Modules.pre_globalSectionsSmul, Scheme.Modules.ihom_map_globalSectionsSmul]
    exact Scheme.Modules.globalSectionsSmul_naturality φ c
  exact (congrArg (Scheme.Modules.dualHomUnitEquiv M) h.symm).trans
    (Scheme.Modules.dualHomUnitEquiv_pre_comp φ (Scheme.Modules.globalSectionsSmul M c))

end DualHomUnitEquiv

end


end AlgebraicGeometry

end TauCeti
