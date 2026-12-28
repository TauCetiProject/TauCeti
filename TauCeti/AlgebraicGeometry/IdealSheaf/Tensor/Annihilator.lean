/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.SquareZeroLift
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt

/-!
# Modules annihilated by an ideal sheaf

Let `I` be an ideal sheaf on a scheme `X` and `M` an `𝒪_X`-module. The multiplication
`M ⊗ I ⟶ M` sends a pure tensor `m ⊗ r` to `r m`, so it vanishes exactly when `I` annihilates the
sections of `M` over the affine opens. In particular the multiplication `I ⊗ I ⟶ I` vanishes when
`I ^ 2 = ⊥`. The multiplications are the components of a natural transformation from `- ⊗ I` to the
identity, which is then square-zero in the sense of `CategoryTheory.NatTrans.IsSquareZero`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafιNatTrans`: the multiplication as a natural
  transformation.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_app_tmulRight`: the multiplication
  `M ⊗ I ⟶ M` on pure tensors of sections.
* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_eq_zero_iff`: the multiplication
  `M ⊗ I ⟶ M` is zero if and only if `I` annihilates `M`.
* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_sheaf_eq_zero`: the multiplication
  `I ⊗ I ⟶ I` is zero if `I ^ 2 = ⊥`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isSquareZero_tensorSheafιNatTrans`: the natural
  transformation is square-zero if `I ^ 2 = ⊥`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The multiplication `M ⊗ I ⟶ M` sends the pure tensor `m ⊗ r` to `r • m`. -/
@[simp]
theorem tensorSheafι_app_tmulRight (M : X.Modules) {U : X.Opens} (r : Γ(I.sheaf, U))
    (m : Γ(M, U)) :
    (I.tensorSheafι M).app U (tmulRight M r m) = (I.sheafSectionsEquiv U r : Γ(X, U)) • m := by
  have hr : I.sheafιUnit.app U r = (I.sheafSectionsEquiv U r : Γ(X, U)) := by
    rw [coe_sheafSectionsEquiv_apply, sheafιUnit_def]
  rw [tensorSheafι_eq_whiskerLeft_sheafιUnit, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, whiskerLeft_app_tmulRight, hr]
  exact rightUnitor_hom_app_tmulRight M (I.sheafSectionsEquiv U r : Γ(X, U)) m

/-- The multiplication `M ⊗ I ⟶ M` is zero if and only if `I` annihilates the sections of `M` over
every affine open. -/
theorem tensorSheafι_eq_zero_iff (M : X.Modules) :
    I.tensorSheafι M = 0 ↔
      ∀ U : X.affineOpens, I.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U) := by
  refine ⟨fun h U r hr ↦ Module.mem_annihilator.2 fun m ↦ ?_, fun h ↦
    tensor_hom_ext_of_isAffineOpen fun U hU m r ↦ ?_⟩
  · rw [← I.sections_eq_ideal] at hr
    have := I.tensorSheafι_app_tmulRight M ((I.sheafSectionsEquiv U).symm ⟨r, hr⟩) m
    rw [h, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  · have hr : (I.sheafSectionsEquiv U r : Γ(X, U)) ∈ I.ideal ⟨U, hU⟩ :=
      (I.sections_eq_ideal ⟨U, hU⟩).le (I.sheafSectionsEquiv U r).property
    exact (I.tensorSheafι_app_tmulRight M r m).trans (Module.mem_annihilator.1 (h ⟨U, hU⟩ hr) m)

variable {I}

/-- If the multiplication `N ⊗ I ⟶ N` is zero, so is `(M ⊗ N) ⊗ I ⟶ M ⊗ N`. -/
theorem tensorSheafι_tensor_eq_zero_right (M : X.Modules) {N : X.Modules}
    (h : I.tensorSheafι N = 0) : I.tensorSheafι (M ⊗ N) = 0 := by
  rw [tensorSheafι_tensor, h, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- If the multiplication `M ⊗ I ⟶ M` is zero, so is `(M ⊗ N) ⊗ I ⟶ M ⊗ N`. -/
theorem tensorSheafι_tensor_eq_zero_left {M : X.Modules} (h : I.tensorSheafι M = 0)
    (N : X.Modules) : I.tensorSheafι (M ⊗ N) = 0 := by
  rw [← cancel_mono (β_ M N).hom, ← tensorSheafι_naturality,
    tensorSheafι_tensor_eq_zero_right N h, Limits.comp_zero, Limits.zero_comp]

/-- If `I ^ 2 = ⊥`, the multiplication `I ⊗ I ⟶ I` is zero. -/
theorem tensorSheafι_sheaf_eq_zero (hI : I ^ 2 = ⊥) : I.tensorSheafι I.sheaf = 0 := by
  refine (I.tensorSheafι_eq_zero_iff _).2 fun U r hr ↦ Module.mem_annihilator.2 fun t ↦ ?_
  have ht : (I.sheafSectionsEquiv U t : Γ(X, U)) ∈ I.ideal U :=
    (I.sections_eq_ideal U).le (I.sheafSectionsEquiv U t).property
  have h : r * (I.sheafSectionsEquiv U t : Γ(X, U)) ∈ (I ^ 2).ideal U := by
    rw [ideal_pow, Pi.pow_apply, sq]
    exact Ideal.mul_mem_mul hr ht
  rw [hI, ideal_bot, Pi.bot_apply, Ideal.mem_bot] at h
  exact (I.sheafSectionsEquiv U).injective (Subtype.ext (by
    rw [_root_.map_smul, Submodule.coe_smul, smul_eq_mul, h, _root_.map_zero, Submodule.coe_zero]))

/-- If `I ^ 2 = ⊥`, the multiplication `M ⊗ I ⟶ M` becomes zero after tensoring with `I`. -/
theorem tensorSheafι_whiskerRight_sheaf_eq_zero (hI : I ^ 2 = ⊥) (M : X.Modules) :
    I.tensorSheafι M ▷ I.sheaf = 0 := by
  have h : I.sheafιUnit ▷ I.sheaf ≫ (λ_ I.sheaf).hom =
      (β_ I.sheaf I.sheaf).hom ≫ I.tensorSheafι I.sheaf := by
    rw [tensorSheafι_eq_whiskerLeft_sheafιUnit,
      ← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]
  calc I.tensorSheafι M ▷ I.sheaf
      = (α_ _ _ _).hom ≫ M ◁ (I.sheafιUnit ▷ I.sheaf ≫ (λ_ I.sheaf).hom) := by
        simp [tensorSheafι_eq_whiskerLeft_sheafιUnit]
    _ = 0 := by
        rw [h, tensorSheafι_sheaf_eq_zero hI, Limits.comp_zero,
          MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

variable (I) in
/-- The multiplications `M ⊗ I ⟶ M` by an ideal sheaf `I`, as a natural transformation. -/
noncomputable def tensorSheafιNatTrans : tensorRight I.sheaf ⟶ 𝟭 X.Modules where
  app := I.tensorSheafι
  naturality _ _ f := I.tensorSheafι_naturality f

variable (I) in
/-- The component at `M` is the multiplication `M ⊗ I ⟶ M`. -/
@[simp]
theorem tensorSheafιNatTrans_app (M : X.Modules) :
    I.tensorSheafιNatTrans.app M = I.tensorSheafι M :=
  (rfl)

/-- If `I ^ 2 = ⊥`, multiplication by `I` is a square-zero natural transformation. -/
theorem isSquareZero_tensorSheafιNatTrans (hI : I ^ 2 = ⊥) :
    I.tensorSheafιNatTrans.IsSquareZero where
  map_app M := by
    simpa using tensorSheafι_whiskerRight_sheaf_eq_zero hI M
  app_obj M := by
    simpa using tensorSheafι_tensor_eq_zero_right M (tensorSheafι_sheaf_eq_zero hI)

end AlgebraicGeometry.Scheme.IdealSheafData
