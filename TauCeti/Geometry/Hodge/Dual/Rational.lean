/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.Dual.Basic

/-!
# The rational form of the dual of a Hodge structure

The dual of an integral Hodge structure on a lattice `V` is a Hodge structure on `Hom(V, ℤ)`, whose
complexification is `Hom(Vℂ, ℂ)`. This file supplies its rational form: the dual `Hom(Vℚ, ℚ)` of a
rationalification of `V` is a rationalification of the dual lattice, and the canonical map
`Hom(Vℚ, ℚ) → Hom(Vℂ, ℂ)` extends a functional complex-linearly. So the basis of `Hom(Vℂ, ℂ)`
induced by the dual of a rational basis is the dual of the induced basis.

## Main declarations

* `TauCeti.Hodge.rationalDualLatticeMap` and
  `TauCeti.Hodge.isBaseChange_rationalDualLatticeMap`: the rationalification
  `Hom(V, ℤ) → Hom(Vℚ, ℚ)` of the dual lattice.
* `TauCeti.Hodge.rationalToComplexMap_dual_apply`: the map `Hom(Vℚ, ℚ) → Hom(Vℂ, ℂ)`.
* `TauCeti.Hodge.rationalBasis_dualBasis`: the induced basis of a dual basis.
-/

public section

open scoped TensorProduct

namespace TauCeti.Hodge

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}

/-- The integral structure map `f ↦ (ιℚ v ↦ f v)` of the rational dual of a rationalification. It is
Mathlib's `IsBaseChange.toDual`, restated through `AddMonoidHom.toIntLinearMap` so that the dual
space carries its canonical `ℤ`-module structure, as for `TauCeti.Hodge.dualLatticeMap`. -/
noncomputable def rationalDualLatticeMap : Module.Dual ℤ Vℤ →ₗ[ℤ] Module.Dual ℚ Vℚ :=
  hℚ.toDual.toAddMonoidHom.toIntLinearMap

/-- The rational extension of an integral functional takes the given integer values on integral
vectors. -/
@[simp]
theorem rationalDualLatticeMap_apply_ι (f : Module.Dual ℤ Vℤ) (v : Vℤ) :
    rationalDualLatticeMap hℚ f (ιℚ v) = (f v : ℚ) := by
  simp [rationalDualLatticeMap, IsBaseChange.toDual_comp_apply]

/-- The rational dual of a rationalification of a finite free lattice is a rationalification of the
dual lattice. -/
theorem isBaseChange_rationalDualLatticeMap [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ] :
    IsBaseChange ℚ (rationalDualLatticeMap hℚ) :=
  hℚ.dual

/-- The rational-to-complex map is compatible with rational scalars. -/
theorem rationalToComplexMap_smul {V V₀ V₁ : Type*} [AddCommGroup V] [AddCommGroup V₀]
    [Module ℚ V₀] [AddCommGroup V₁] [Module ℂ V₁] {ι₀ : V →ₗ[ℤ] V₀} {ι₁ : V →ₗ[ℤ] V₁}
    (h₀ : IsBaseChange ℚ ι₀) (h₁ : IsBaseChange ℂ ι₁) (q : ℚ) (x : V₀) :
    rationalToComplexMap h₀ ι₁ (q • x) = algebraMap ℚ ℂ q • rationalToComplexMap h₀ ι₁ x := by
  rw [← rationalToComplexLinearEquiv_one_tmul h₀ h₁, ← rationalToComplexLinearEquiv_one_tmul h₀ h₁,
    TensorProduct.tmul_smul, ← algebraMap_smul ℂ, map_smul]

variable [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ]

/-- The rational-to-complex map of the dual lattice extends a rational functional complex-linearly:
it takes the same rational values on rational vectors. -/
@[simp]
theorem rationalToComplexMap_dual_apply (φ : Module.Dual ℚ Vℚ) (x : Vℚ) :
    rationalToComplexMap (isBaseChange_rationalDualLatticeMap hℚ) (dualLatticeMap hℂ) φ
        (rationalToComplexMap hℚ ιℂ x) =
      algebraMap ℚ ℂ (φ x) := by
  induction φ using (isBaseChange_rationalDualLatticeMap hℚ).inductionOn with
  | tmul f =>
    induction x using hℚ.inductionOn with
    | tmul v => simp
    | smul q x hx =>
      rw [rationalToComplexMap_smul hℚ hℂ, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul,
        map_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | smul q φ hφ =>
    rw [rationalToComplexMap_smul (isBaseChange_rationalDualLatticeMap hℚ)
      (isBaseChange_dualLatticeMap hℂ), LinearMap.smul_apply, LinearMap.smul_apply, hφ,
      smul_eq_mul, smul_eq_mul, map_mul]
  | add φ ψ hφ hψ => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hφ, hψ, map_add]

/-- The basis of the complex dual induced by the dual of a rational basis is the dual of the
induced basis. -/
theorem rationalBasis_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ Vℚ) (i : ι) :
    rationalBasis (isBaseChange_rationalDualLatticeMap hℚ) (isBaseChange_dualLatticeMap hℂ)
        b.dualBasis i =
      (rationalBasis hℚ hℂ b).dualBasis i := by
  refine (rationalBasis hℚ hℂ b).ext fun j ↦ ?_
  rw [rationalBasis_apply, Module.Basis.dualBasis_apply_self, rationalBasis_apply,
    rationalToComplexMap_dual_apply, Module.Basis.dualBasis_apply_self]
  split_ifs <;> simp

end TauCeti.Hodge
