/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.OrthSum
public import TauCeti.Algebra.Module.ZLattice.RationalModel
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Rational models of orthogonal sums

The rational model of an orthogonal sum is canonically isometric to the orthogonal sum of its
rational models. The isometry distributes scalar extension over the product of the two carriers,
using Mathlib's `TensorProduct.prodRight`. On discriminant classes it identifies the real
orthogonal-sum decomposition with the rational one. In particular, the rational discriminant
pairing and, for even lattices, the discriminant quadratic form can be decomposed using the real
lattice coordinates.
-/

public section

open TensorProduct
open scoped RealInnerProductSpace

namespace ZLattice

private noncomputable def ratModelOrthSumEquiv {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (L : Submodule ℤ E) (M : Submodule ℤ F) :
    (ℚ ⊗[ℤ] orthSum L M) ≃ₗ[ℚ] (ℚ ⊗[ℤ] L) × (ℚ ⊗[ℤ] M) :=
  ((orthSumEquivProd L M).baseChange ℤ ℚ _ _).trans (TensorProduct.prodRight ℤ ℚ ℚ L M)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {L : Submodule ℤ E} {M : Submodule ℤ F}

private theorem ratModelMap_orthSumEquiv (x : ℚ ⊗[ℤ] orthSum L M) :
    (ratModelMap L (ratModelOrthSumEquiv L M x).1,
      ratModelMap M (ratModelOrthSumEquiv L M x).2) =
      (ratModelMap (orthSum L M) x).ofLp := by
  induction x using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [ratModelOrthSumEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      TensorProduct.prodRight_tmul, ratModelMap_tmul, coe_orthSumEquivProd_apply_fst,
      coe_orthSumEquivProd_apply_snd, WithLp.ofLp_smul, ← Prod.smul_mk,
      ← WithLp.ofLp_fst, ← WithLp.ofLp_snd, Prod.eta]
  | add x y hx hy =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk, hx, hy, WithLp.ofLp_add]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]

open TauCeti.IntegralLattice

/-- The rational model of an orthogonal sum is isometric to the orthogonal sum of the rational
models. On a pure tensor the isometry tensors each coordinate of the lattice vector with the
same rational scalar. -/
noncomputable def ratModelOrthSumIsometry (hL : IsIntegral L) (hM : IsIntegral M) :
    Isometry (ratModel (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩))
      ((ratModel hL).orthogonalSum (ratModel hM)) where
  toLinearEquiv := ratModelOrthSumEquiv L M
  map_app' x y := by
    apply Rat.cast_injective (α := ℝ)
    simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply, Rat.cast_add, ratModel_form_cast,
      LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap]
    rw [WithLp.prod_inner_apply]
    exact congrArg₂ (fun a b : E × F ↦ ⟪a.1, b.1⟫ + ⟪a.2, b.2⟫)
      (ratModelMap_orthSumEquiv x) (ratModelMap_orthSumEquiv y)
  map_carrier := by
    ext y
    obtain ⟨x, rfl⟩ := (ratModelOrthSumEquiv L M).surjective y
    rw [Submodule.mem_map_equiv]
    -- The carrier map uses the same equivalence with scalars restricted to ℤ.
    change (ratModelOrthSumEquiv L M).symm (ratModelOrthSumEquiv L M x) ∈ _ ↔ _
    rw [LinearEquiv.symm_apply_apply, mem_ratModel_carrier_iff, orthogonalSum_carrier,
      Submodule.mem_prod, mem_ratModel_carrier_iff, mem_ratModel_carrier_iff, mem_orthSum]
    rw [← WithLp.ofLp_fst, ← WithLp.ofLp_snd, ← ratModelMap_orthSumEquiv]

private theorem ratModelOrthSumIsometry_apply (hL : IsIntegral L) (hM : IsIntegral M)
    (x : ℚ ⊗[ℤ] orthSum L M) :
    ratModelOrthSumIsometry hL hM x = ratModelOrthSumEquiv L M x :=
  rfl

/-- The rational-model isometry splits a pure tensor into the tensors of its two coordinates. -/
@[simp]
theorem ratModelOrthSumIsometry_tmul (hL : IsIntegral L) (hM : IsIntegral M) (q : ℚ)
    (v : orthSum L M) :
    ratModelOrthSumIsometry hL hM (q ⊗ₜ[ℤ] v) =
      (q ⊗ₜ[ℤ] (orthSumEquivProd L M v).1, q ⊗ₜ[ℤ] (orthSumEquivProd L M v).2) := by
  simp [ratModelOrthSumIsometry_apply, ratModelOrthSumEquiv]

private theorem dualCarrierEquiv_ratModelOrthSumIsometry (hL : IsIntegral L) (hM : IsIntegral M)
    (v : dual (orthSum L M)) :
    (ratModel hL).orthogonalSumDualCarrierEquiv (ratModel hM)
      ((ratModelOrthSumIsometry hL hM).dualCarrierEquiv
        (ratModelDualEquiv (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩) v)) =
      (ratModelDualEquiv hL (dualOrthSumEquiv L M v).1,
        ratModelDualEquiv hM (dualOrthSumEquiv L M v).2) := by
  have h := ratModelMap_orthSumEquiv (L := L) (M := M)
    (ratModelDualEquiv (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩) v : ℚ ⊗[ℤ] orthSum L M)
  rw [ratModelMap_ratModelDualEquiv] at h
  apply Prod.ext <;> apply Subtype.ext <;> apply ratModelMap_injective
  all_goals
    simp only [orthogonalSumDualCarrierEquiv_apply, Isometry.coe_dualCarrierEquiv_apply,
      ratModelOrthSumIsometry_apply, ratModelMap_ratModelDualEquiv,
      coe_dualOrthSumEquiv_apply_fst, coe_dualOrthSumEquiv_apply_snd]
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Splitting a real discriminant class and rationalizing both components agrees with first
rationalizing the class, transporting it along `ratModelOrthSumIsometry`, and then splitting it
in the rational discriminant group. -/
@[simp]
theorem discriminantGroupOrthogonalSumEquiv_ratModel (hL : IsIntegral L) (hM : IsIntegral M)
    (γ : DiscriminantGroup (orthSum L M)) :
    (ratModel hL).discriminantGroupOrthogonalSumEquiv (ratModel hM)
      ((ratModelOrthSumIsometry hL hM).discriminantGroupEquiv
        (ratModelDiscriminantGroupEquiv (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩) γ)) =
      (ratModelDiscriminantGroupEquiv hL (discriminantGroupOrthSumEquiv L M γ).1,
        ratModelDiscriminantGroupEquiv hM (discriminantGroupOrthSumEquiv L M γ).2) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  simp only [ratModelDiscriminantGroupEquiv_mk, Isometry.discriminantGroupEquiv_mk,
    discriminantGroupOrthogonalSumEquiv_mk, dualCarrierEquiv_ratModelOrthSumIsometry,
    discriminantGroupOrthSumEquiv_mk]

end ZLattice
