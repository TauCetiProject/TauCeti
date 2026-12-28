/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.SquareZeroLift
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Vanishing

/-!
# Multiplication by a square-zero ideal sheaf

Let `I` be an ideal sheaf on a scheme `X`. The multiplications `M ⊗ I ⟶ M` define a natural
transformation from `- ⊗ I` to the identity. If `I ^ 2 = ⊥`, this natural transformation is
square-zero in the sense of `CategoryTheory.NatTrans.IsSquareZero`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafιNatTrans`: the multiplication as a natural
  transformation.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_sheaf_eq_zero`: the multiplication
  `I ⊗ I ⟶ I` is zero if `I ^ 2 = ⊥`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isSquareZero_tensorSheafιNatTrans`: the natural
  transformation is square-zero if `I ^ 2 = ⊥`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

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
    simpa using I.tensorSheafι_tensor_eq_zero_right M (tensorSheafι_sheaf_eq_zero hI)

end AlgebraicGeometry.Scheme.IdealSheafData
