/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt

/-!
# Vanishing of multiplication by an ideal sheaf

Let `I` be an ideal sheaf on a scheme `X` and `M` an `𝒪_X`-module. The multiplication
`M ⊗ I ⟶ M` sends a pure tensor `m ⊗ r` to `r m`, so it vanishes exactly when `I` annihilates the
sections of `M` over the affine opens.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_app_tmulRight`: the multiplication
  `M ⊗ I ⟶ M` on pure tensors of sections.
* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_eq_zero_iff`: the multiplication
  `M ⊗ I ⟶ M` is zero if and only if `I` annihilates `M`.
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
    simp only [Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply] at this
    exact this.symm
  · have hr : (I.sheafSectionsEquiv U r : Γ(X, U)) ∈ I.ideal ⟨U, hU⟩ :=
      (I.sections_eq_ideal ⟨U, hU⟩).le (I.sheafSectionsEquiv U r).property
    simp only [Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply]
    exact (I.tensorSheafι_app_tmulRight M r m).trans (Module.mem_annihilator.1 (h ⟨U, hU⟩ hr) m)

end AlgebraicGeometry.Scheme.IdealSheafData
