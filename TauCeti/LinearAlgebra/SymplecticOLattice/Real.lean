/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic

/-!
# Real symplectic forms of order-lattices

The rational pairing of a symplectic order-lattice extends to a symplectic form on the
real vector space. This supplies the form for the compatibility condition on a real
complex structure.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]

/-- The real scalar extension of the rational pairing of a symplectic order-lattice. -/
def realSymplecticForm (L : SymplecticOLattice O V) : SymplecticForm (ℝ ⊗[ℚ] V) where
  toBilinForm := L.pairing.baseChange ℝ
  isAlt := L.isAlt.baseChange
  nondegenerate := by
    have := Module.Finite.of_isFullLattice (A := ℚ) L.lattice
    exact (L.pairing.nondegenerate_baseChange_iff (A := ℝ)
      (Module.Free.chooseBasis ℚ V)).2 L.nondegenerate

/-- The underlying form is the scalar extension of the rational pairing. -/
@[simp]
theorem realSymplecticForm_toBilinForm (L : SymplecticOLattice O V) :
    L.realSymplecticForm.toBilinForm = L.pairing.baseChange ℝ := (rfl)

/-- Extending the integral lattice directly to the reals agrees with extending its rational
ambient space to the reals. -/
def realificationEquiv (L : SymplecticOLattice O V) :
    ℝ ⊗[ℤ] L.lattice ≃ₗ[ℝ] ℝ ⊗[ℚ] V :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ L.lattice).symm.trans
    (LinearEquiv.baseChange ℚ ℝ _ _ (Submodule.rationalizationEquiv L.lattice))

/-- The realification equivalence extends the inclusion of the lattice. -/
@[simp]
theorem realificationEquiv_tmul (L : SymplecticOLattice O V) (r : ℝ) (x : L.lattice) :
    L.realificationEquiv (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℚ] (x : V) := by
  simp [realificationEquiv]

/-- The two constructions of the real pairing agree under the canonical equivalence. -/
theorem realSymplecticForm_realificationEquiv (L : SymplecticOLattice O V)
    (x y : ℝ ⊗[ℤ] L.lattice) :
    L.realSymplecticForm (L.realificationEquiv x) (L.realificationEquiv y) =
      L.baseChange ℝ x y := by
  let f : L.lattice →ₗ[ℤ] ℝ ⊗[ℚ] V :=
    (TensorProduct.mk ℚ ℝ V 1).restrictScalars ℤ ∘ₗ L.lattice.subtype
  have he : f.liftBaseChange ℝ = L.realificationEquiv.toLinearMap := by
    ext x
    simp [f]
  have hB (u v : L.lattice) :
      L.pairing.baseChange ℝ (f u) (f v) = algebraMap ℤ ℝ (L.integralPairing u v) := by
    simp only [f, LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
      Submodule.subtype_apply, LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def]
    rw [← L.integralPairing_spec u v]
    exact (IsScalarTower.algebraMap_apply ℤ ℚ ℝ _).symm
  -- The evaluation lemma for a base-changed bilinear form uses the unbundled form.
  change L.realSymplecticForm.toBilinForm (L.realificationEquiv x) (L.realificationEquiv y) = _
  simpa only [he, LinearEquiv.coe_toLinearMap, realSymplecticForm_toBilinForm, baseChange_eq] using
    L.integralPairing.liftBaseChange (L.pairing.baseChange ℝ) hB x y

/-- The realification equivalence intertwines the extensions of the two order actions. -/
theorem realificationEquiv_orderAction (L : SymplecticOLattice O V) (a : O)
    (x : ℝ ⊗[ℤ] L.lattice) :
    L.realificationEquiv (baseChangeToModuleEnd ℤ ℝ O L.lattice a x) =
      baseChangeToModuleEnd ℚ ℝ O V a (L.realificationEquiv x) := by
  have h : L.realificationEquiv.toLinearMap ∘ₗ baseChangeToModuleEnd ℤ ℝ O L.lattice a =
      baseChangeToModuleEnd ℚ ℝ O V a ∘ₗ L.realificationEquiv.toLinearMap := by
    ext v
    simp
  exact LinearMap.congr_fun h x

end TauCeti.SymplecticOLattice
