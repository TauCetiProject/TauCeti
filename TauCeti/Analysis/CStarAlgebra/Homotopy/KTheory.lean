/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Homotopy.Basic
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Homotopy
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# Homotopy invariance of `K₀` and `K₁` for homotopies of star homomorphisms

For C⋆-algebras `A` and `B`, possibly without unit, homotopic star homomorphisms
`φ₀, φ₁ : A →⋆ₙₐ[ℂ] B` (`NonUnitalStarAlgHom.Homotopic`) induce the same homomorphisms on the
nonunital groups `K₀` (`TauCeti.UnitizationKZero`) and `K₁` (`TauCeti.UnitizationKOne`). This is
the pointwise homotopy invariance `TauCeti.UnitizationKZero.map_eq_of_continuous` and
`TauCeti.UnitizationKOne.map_eq_of_continuous` restated for bundled homotopies. Consequently:

* a homotopy equivalence of C⋆-algebras (`TauCeti.StarHomotopyEquiv`) induces isomorphisms
  `K₀(A) ≃+ K₀(B)` and `K₁(A) ≃* K₁(B)`;
* a contractible C⋆-algebra (`TauCeti.IsContractibleCStarAlgebra`) has `K₀ = 0` and `K₁ = 0`, and
  every star homomorphism homotopic to `0` induces the zero map.

These are the homotopy-invariance clause of OperatorKTheory §2.2 and the input "cone
contractibility" of §2.3 for the cone of CStarAlgebras §5.5.
-/

public section

open scoped CStarAlgebra

namespace NonUnitalStarAlgHom.Homotopic

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}

/-- **Homotopic star homomorphisms induce the same map on `K₀`.** -/
theorem unitizationKZero_map_eq (h : Homotopic φ₀ φ₁) :
    TauCeti.UnitizationKZero.map φ₀ = TauCeti.UnitizationKZero.map φ₁ := by
  obtain ⟨H⟩ := h
  simpa using TauCeti.UnitizationKZero.map_eq_of_continuous (φ := H.eval)
    H.continuous_eval_apply 0 1

/-- **Homotopic star homomorphisms induce the same map on `K₁`.** -/
theorem unitizationKOne_map_eq (h : Homotopic φ₀ φ₁) :
    TauCeti.UnitizationKOne.map φ₀ = TauCeti.UnitizationKOne.map φ₁ := by
  obtain ⟨H⟩ := h
  simpa using TauCeti.UnitizationKOne.map_eq_of_continuous (φ := H.eval) H.continuous_eval_apply

/-- A star homomorphism homotopic to `0` induces the zero map on `K₀`. -/
theorem unitizationKZero_map_eq_zero (h : Homotopic φ₀ 0) : TauCeti.UnitizationKZero.map φ₀ = 0 :=
  h.unitizationKZero_map_eq.trans TauCeti.UnitizationKZero.map_zero

/-- A star homomorphism homotopic to `0` induces the trivial map on `K₁`. -/
theorem unitizationKOne_map_eq_one (h : Homotopic φ₀ 0) : TauCeti.UnitizationKOne.map φ₀ = 1 :=
  h.unitizationKOne_map_eq.trans TauCeti.UnitizationKOne.map_zero_eq_one

end NonUnitalStarAlgHom.Homotopic

namespace TauCeti

namespace StarHomotopyEquiv

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A homotopy equivalence of C⋆-algebras induces an isomorphism of `K₀`-groups. -/
noncomputable def unitizationKZeroEquiv (e : StarHomotopyEquiv A B) :
    UnitizationKZero ℂ A ≃+ UnitizationKZero ℂ B :=
  AddMonoidHom.toAddEquiv (UnitizationKZero.map e.toFun) (UnitizationKZero.map e.invFun)
    (by rw [← UnitizationKZero.map_comp, e.left_inv.unitizationKZero_map_eq,
      UnitizationKZero.map_id])
    (by rw [← UnitizationKZero.map_comp, e.right_inv.unitizationKZero_map_eq,
      UnitizationKZero.map_id])

@[simp]
theorem unitizationKZeroEquiv_apply (e : StarHomotopyEquiv A B) (x : UnitizationKZero ℂ A) :
    e.unitizationKZeroEquiv x = UnitizationKZero.map e.toFun x :=
  (rfl)

@[simp]
theorem unitizationKZeroEquiv_symm_apply (e : StarHomotopyEquiv A B)
    (x : UnitizationKZero ℂ B) :
    e.unitizationKZeroEquiv.symm x = UnitizationKZero.map e.invFun x :=
  (rfl)

/-- A homotopy equivalence of C⋆-algebras induces an isomorphism of `K₁`-groups. -/
noncomputable def unitizationKOneEquiv (e : StarHomotopyEquiv A B) :
    UnitizationKOne ℂ A ≃* UnitizationKOne ℂ B :=
  MonoidHom.toMulEquiv (UnitizationKOne.map e.toFun) (UnitizationKOne.map e.invFun)
    (by rw [← UnitizationKOne.map_comp, e.left_inv.unitizationKOne_map_eq,
      UnitizationKOne.map_id])
    (by rw [← UnitizationKOne.map_comp, e.right_inv.unitizationKOne_map_eq,
      UnitizationKOne.map_id])

@[simp]
theorem unitizationKOneEquiv_apply (e : StarHomotopyEquiv A B) (x : UnitizationKOne ℂ A) :
    e.unitizationKOneEquiv x = UnitizationKOne.map e.toFun x :=
  (rfl)

@[simp]
theorem unitizationKOneEquiv_symm_apply (e : StarHomotopyEquiv A B) (x : UnitizationKOne ℂ B) :
    e.unitizationKOneEquiv.symm x = UnitizationKOne.map e.invFun x :=
  (rfl)

end StarHomotopyEquiv

namespace IsContractibleCStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- **A contractible C⋆-algebra has `K₀ = 0`.** -/
theorem subsingleton_unitizationKZero (hA : IsContractibleCStarAlgebra A) :
    Subsingleton (UnitizationKZero ℂ A) := by
  refine ⟨fun x y ↦ ?_⟩
  have h := hA.unitizationKZero_map_eq_zero
  rw [UnitizationKZero.map_id] at h
  rw [← AddMonoidHom.id_apply (M := UnitizationKZero ℂ A) x,
    ← AddMonoidHom.id_apply (M := UnitizationKZero ℂ A) y, h, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply]

/-- **A contractible C⋆-algebra has `K₁ = 0`.** -/
theorem subsingleton_unitizationKOne (hA : IsContractibleCStarAlgebra A) :
    Subsingleton (UnitizationKOne ℂ A) := by
  refine ⟨fun x y ↦ ?_⟩
  have h := hA.unitizationKOne_map_eq_one
  rw [UnitizationKOne.map_id] at h
  rw [← MonoidHom.id_apply (UnitizationKOne ℂ A) x, ← MonoidHom.id_apply (UnitizationKOne ℂ A) y,
    h, MonoidHom.one_apply, MonoidHom.one_apply]

end IsContractibleCStarAlgebra

end TauCeti
