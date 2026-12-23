/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.QuadraticPoint
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ArithmeticValue
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Separation

/-!
# Regularized powers of Fricke functions

The Fricke functions have a common factor `E₄ E₆`, so all their values vanish at the elliptic
points. The quotients `f_a² / (j - 1728)` and `f_a³ / j`, interpreted as meromorphic functions,
remove the common zero at `j = 1728` and `j = 0`, respectively. Both quotients are holomorphic
on the upper half-plane. Their division-value formulas remain valid at these exceptional
points, where direct pointwise division of Fricke values would give `0 / 0`.

The same construction regularizes the products of two and of three Fricke functions:
`f_a f_b / (j - 1728)` (`TauCeti.frickePairFunction`, `TauCeti.frickePairModularFunction`) and
`f_a f_b f_c / j` (`TauCeti.frickeTripleFunction`, `TauCeti.frickeTripleModularFunction`), whose
diagonals are the regularized square and cube. Unlike the square and the cube, they keep the sign,
respectively the cube root of unity, of a division value relative to another one.

These functions belong to the arithmetic field `F_N`. The `GL₂(ℤ/Nℤ)` action permutes their
residue indices, and their values at imaginary quadratic points are algebraic. They provide
division values usable at the exceptional CM points as well as at ordinary points.
Multiplication matrices multiply the division points in their value formulas; reductions of
actual units fix their values by
`modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.1.
* S. Lang, *Elliptic Functions*, 2nd ed., Chapter 6, §§2–3 (Weber functions).
-/

public noncomputable section

open Asymptotics CongruenceSubgroup Filter MulOpposite UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Manifold Matrix MatrixGroups Real

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- The regularized square `f_a² / (j - 1728)`, given by its holomorphic division-value
formula even at points where `j = 1728`. -/
def frickeSquareFunction (a : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ModularForm.E₄ τ ^ 2 / _root_.ModularForm.discriminant τ *
    EisensteinSeries.weightedG2 (Pi.single a 1) τ ^ 2 / (2 * π * Complex.I) ^ 4

/-- The regularized cube `f_a³ / j`, given by its holomorphic division-value formula
even at points where `j = 0`. -/
def frickeCubeFunction (a : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 *
    EisensteinSeries.weightedG2 (Pi.single a 1) τ ^ 3 / (2 * π * Complex.I) ^ 6

/-- The division-value formula for the regularized square. -/
theorem frickeSquareFunction_def (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeSquareFunction a τ =
      ModularForm.E₄ τ ^ 2 / _root_.ModularForm.discriminant τ *
        EisensteinSeries.weightedG2 (Pi.single a 1) τ ^ 2 / (2 * π * Complex.I) ^ 4 :=
  (rfl)

/-- The division-value formula for the regularized cube. -/
theorem frickeCubeFunction_def (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeCubeFunction a τ =
      ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 *
        EisensteinSeries.weightedG2 (Pi.single a 1) τ ^ 3 / (2 * π * Complex.I) ^ 6 :=
  (rfl)

/-- The regularized square satisfies the Fricke square identity without excluding elliptic
points. -/
theorem frickeSquareFunction_mul_j_sub (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeSquareFunction a τ * (ModularForm.j τ - 1728) = frickeFunction a τ ^ 2 := by
  rw [frickeSquareFunction_def, ModularForm.j_sub_1728, frickeFunction_def]
  ring

/-- The regularized cube satisfies the Fricke cube identity without excluding elliptic
points. -/
theorem frickeCubeFunction_mul_j (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeCubeFunction a τ * ModularForm.j τ = frickeFunction a τ ^ 3 := by
  rw [frickeCubeFunction_def, ModularForm.j_apply, frickeFunction_def]
  ring

/-- The regularized squares are holomorphic throughout the upper half-plane. -/
theorem mdifferentiable_frickeSquareFunction (a : Fin 2 → ZMod N) :
    MDiff (frickeSquareFunction a) := by
  have h := (((ModularForm.E₄.holo'.pow 2).div CuspForm.discriminant.holo'
    _root_.ModularForm.discriminant_ne_zero).mul
      ((EisensteinSeries.weightedG2_mdifferentiable (Pi.single a 1)).pow 2)).mul
        (mdifferentiable_const (c := ((2 * π * Complex.I) ^ 4)⁻¹))
  convert h using 1
  ext τ
  simp [frickeSquareFunction, div_eq_mul_inv]

/-- The regularized cubes are holomorphic throughout the upper half-plane. -/
theorem mdifferentiable_frickeCubeFunction (a : Fin 2 → ZMod N) :
    MDiff (frickeCubeFunction a) := by
  have h := (((ModularForm.E₆.holo'.pow 3).div (CuspForm.discriminant.holo'.pow 2)
    (fun τ ↦ pow_ne_zero 2 (_root_.ModularForm.discriminant_ne_zero τ))).mul
      ((EisensteinSeries.weightedG2_mdifferentiable (Pi.single a 1)).pow 3)).mul
        (mdifferentiable_const (c := ((2 * π * Complex.I) ^ 6)⁻¹))
  convert h using 1
  ext τ
  simp [frickeCubeFunction, div_eq_mul_inv]

/-- Integral special linear matrices permute the regularized squares by right multiplication
on residue rows. -/
theorem frickeSquareFunction_smul (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    frickeSquareFunction a (γ • τ) =
      frickeSquareFunction (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
  have hd := denom_ne_zero γ τ
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := MonoidHom.mem_range.2 ⟨γ, rfl⟩
  have hG := congrFun (EisensteinSeries.weightedG2_single_slash a γ) τ
  rw [ModularForm.SL_slash_apply] at hG
  have h₄ : ModularForm.E₄ (γ • τ) = denom γ τ ^ (4 : ℤ) * ModularForm.E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' _ hγ τ
  have h₁₂ : _root_.ModularForm.discriminant (γ • τ) =
      denom γ τ ^ (12 : ℤ) * _root_.ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [frickeSquareFunction_def, frickeSquareFunction_def, ← hG, h₄, h₁₂]
  field_simp

/-- Integral special linear matrices permute the regularized cubes by right multiplication
on residue rows. -/
theorem frickeCubeFunction_smul (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    frickeCubeFunction a (γ • τ) =
      frickeCubeFunction (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
  have hd := denom_ne_zero γ τ
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := MonoidHom.mem_range.2 ⟨γ, rfl⟩
  have hG := congrFun (EisensteinSeries.weightedG2_single_slash a γ) τ
  rw [ModularForm.SL_slash_apply] at hG
  have h₆ : ModularForm.E₆ (γ • τ) = denom γ τ ^ (6 : ℤ) * ModularForm.E₆ τ :=
    SlashInvariantForm.slash_action_eqn'' _ hγ τ
  have h₁₂ : _root_.ModularForm.discriminant (γ • τ) =
      denom γ τ ^ (12 : ℤ) * _root_.ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [frickeCubeFunction_def, frickeCubeFunction_def, ← hG, h₆, h₁₂]
  field_simp

/-- The regularized squares are `O(exp(2π Im τ))` at infinity. -/
theorem isBigO_frickeSquareFunction_atImInfty (a : Fin 2 → ZMod N) :
    frickeSquareFunction a =O[atImInfty] fun τ ↦ Real.exp (2 * π * τ.im) := by
  have hΔ := _root_.ModularForm.exp_isBigO_discriminant.inv_rev
    (Eventually.of_forall fun τ h ↦ (Real.exp_ne_zero _ h).elim)
  have h := ((((EisensteinSeries.tendsto_E_atImInfty (k := 4)).isBigO_one ℝ).pow 2).mul
    ((EisensteinSeries.isBoundedAtImInfty_weightedG2 (Pi.single a (1 : ℂ))).pow 2)).mul hΔ
  refine (h.const_mul_left (((2 * π * Complex.I) ^ 4)⁻¹)).congr
    (fun τ ↦ ?_) (fun τ ↦ ?_)
  · simp [frickeSquareFunction, _root_.ModularForm.E₄, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]
  · simp [← Real.exp_neg]

/-- The regularized cubes are `O(exp(4π Im τ))` at infinity. -/
theorem isBigO_frickeCubeFunction_atImInfty (a : Fin 2 → ZMod N) :
    frickeCubeFunction a =O[atImInfty] fun τ ↦ Real.exp (4 * π * τ.im) := by
  have hΔ := _root_.ModularForm.exp_isBigO_discriminant.inv_rev
    (Eventually.of_forall fun τ h ↦ (Real.exp_ne_zero _ h).elim)
  have h := ((((EisensteinSeries.tendsto_E_atImInfty (k := 6)).isBigO_one ℝ).pow 3).mul
    ((EisensteinSeries.isBoundedAtImInfty_weightedG2 (Pi.single a (1 : ℂ))).pow 3)).mul (hΔ.pow 2)
  refine (h.const_mul_left (((2 * π * Complex.I) ^ 6)⁻¹)).congr
    (fun τ ↦ ?_) (fun τ ↦ ?_)
  · simp [frickeCubeFunction, _root_.ModularForm.E₆, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]
  · simp only [Pi.one_apply, one_pow, one_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    ring

/-- The regularized square as a meromorphic function on the compactified curve `X(N)`. -/
def frickeSquareMeromorphicFunction (a : Fin 2 → ZMod N) :
    MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (Gamma N).meromorphicFunctionOfInvariant (frickeSquareFunction a)
    (mdifferentiable_frickeSquareFunction a)
    (fun _ hγ τ ↦ by rw [frickeSquareFunction_smul]; simp [Gamma_mem'.mp hγ])
    (fun _ ↦ ⟨2 * π, by simpa only [frickeSquareFunction_smul] using
      isBigO_frickeSquareFunction_atImInfty _⟩)

/-- The regularized cube as a meromorphic function on the compactified curve `X(N)`. -/
def frickeCubeMeromorphicFunction (a : Fin 2 → ZMod N) :
    MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (Gamma N).meromorphicFunctionOfInvariant (frickeCubeFunction a)
    (mdifferentiable_frickeCubeFunction a)
    (fun _ hγ τ ↦ by rw [frickeCubeFunction_smul]; simp [Gamma_mem'.mp hγ])
    (fun _ ↦ ⟨4 * π, by simpa only [frickeCubeFunction_smul] using
      isBigO_frickeCubeFunction_atImInfty _⟩)

/-- The regularized square has the holomorphic division-value formula at every interior point,
including the zeros of `j - 1728`. -/
@[simp]
theorem frickeSquareMeromorphicFunction_ofQuotient_mk (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeSquareMeromorphicFunction a (ofQuotient (Quotient.mk _ τ)) =
      (frickeSquareFunction a τ : OnePoint ℂ) :=
  Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The regularized cube has the holomorphic division-value formula at every interior point,
including the zeros of `j`. -/
@[simp]
theorem frickeCubeMeromorphicFunction_ofQuotient_mk (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeCubeMeromorphicFunction a (ofQuotient (Quotient.mk _ τ)) =
      (frickeCubeFunction a τ : OnePoint ℂ) :=
  Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The regularized square, as an arithmetic modular function of level `N`. -/
def frickeSquareModularFunction (a : Fin 2 → ZMod N) : modularFunctionField N :=
  frickeModularFunction a ^ 2 /
    (modularFunctionFieldMapOfLevelOne N
      ⟨ModularGroup.jMeromorphicFunction,
        ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩ - 1728)

/-- The regularized cube, as an arithmetic modular function of level `N`. -/
def frickeCubeModularFunction (a : Fin 2 → ZMod N) : modularFunctionField N :=
  frickeModularFunction a ^ 3 /
    modularFunctionFieldMapOfLevelOne N
      ⟨ModularGroup.jMeromorphicFunction,
        ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩

/-- The arithmetic quotient defining the regularized square agrees with its holomorphic
construction on the modular curve, including above `j = 1728`. -/
@[simp]
theorem coe_frickeSquareModularFunction (a : Fin 2 → ZMod N) :
    (frickeSquareModularFunction a :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
        frickeSquareMeromorphicFunction a := by
  let J := Subgroup.compactifiedQuotientComap
    (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R ModularGroup.jMeromorphicFunction
  have hJ (τ : ℍ) : J (ofQuotient (Quotient.mk _ τ)) = (ModularForm.j τ : OnePoint ℂ) := by
    simp [J, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
  have hne : J - 1728 ≠ 0 := by
    intro h
    have hv := congrArg (fun F : MeromorphicFunction
      ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient ↦ F (ofQuotient (Quotient.mk _ ρ)))
      (sub_eq_zero.mp h)
    rw [hJ, ← map_ofNat (algebraMap ℂ _) 1728, MeromorphicFunction.coe_algebraMap] at hv
    simp [ModularForm.j_ρ] at hv
  simp only [frickeSquareModularFunction, Subfield.coe_div, SubmonoidClass.coe_pow,
    Subfield.coe_sub, coe_frickeModularFunction,
    coe_modularFunctionFieldMapOfLevelOne_apply]
  apply (div_eq_iff hne).mpr
  apply meromorphicFunction_ext
  intro τ
  rw [MeromorphicFunction.pow_apply_of_eq_coe (frickeMeromorphicFunction_ofQuotient_mk a τ),
    MeromorphicFunction.mul_apply_of_eq_coe (frickeSquareMeromorphicFunction_ofQuotient_mk a τ)
      (MeromorphicFunction.sub_apply_of_eq_coe (hJ τ) (by
        rw [← map_ofNat (algebraMap ℂ _) 1728, MeromorphicFunction.coe_algebraMap]))]
  exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) (frickeSquareFunction_mul_j_sub a τ).symm

/-- The arithmetic quotient defining the regularized cube agrees with its holomorphic
construction on the modular curve, including above `j = 0`. -/
@[simp]
theorem coe_frickeCubeModularFunction (a : Fin 2 → ZMod N) :
    (frickeCubeModularFunction a :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
        frickeCubeMeromorphicFunction a := by
  let J := Subgroup.compactifiedQuotientComap
    (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R ModularGroup.jMeromorphicFunction
  have hJ (τ : ℍ) : J (ofQuotient (Quotient.mk _ τ)) = (ModularForm.j τ : OnePoint ℂ) := by
    simp [J, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
  have hne : J ≠ 0 := by
    intro h
    have hv := congrArg (fun F : MeromorphicFunction
      ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient ↦
        F (ofQuotient (Quotient.mk _ UpperHalfPlane.I))) h
    simp [hJ, ModularForm.j_I] at hv
  simp only [frickeCubeModularFunction, Subfield.coe_div, SubmonoidClass.coe_pow,
    coe_frickeModularFunction, coe_modularFunctionFieldMapOfLevelOne_apply]
  apply (div_eq_iff hne).mpr
  apply meromorphicFunction_ext
  intro τ
  rw [MeromorphicFunction.pow_apply_of_eq_coe (frickeMeromorphicFunction_ofQuotient_mk a τ),
    MeromorphicFunction.mul_apply_of_eq_coe
      (frickeCubeMeromorphicFunction_ofQuotient_mk a τ) (hJ τ)]
  exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) (frickeCubeFunction_mul_j a τ).symm

/-- The general linear action permutes the arithmetic regularized squares by right
multiplication on residue rows. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_frickeSquareModularFunction
    (γ : GL (Fin 2) (ZMod N)) (a : Fin 2 → ZMod N) :
    unop (modularFunctionFieldGLAction N γ) (frickeSquareModularFunction a) =
      frickeSquareModularFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  simp [frickeSquareModularFunction, map_ofNat]

/-- The general linear action permutes the arithmetic regularized cubes by right
multiplication on residue rows. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_frickeCubeModularFunction
    (γ : GL (Fin 2) (ZMod N)) (a : Fin 2 → ZMod N) :
    unop (modularFunctionFieldGLAction N γ) (frickeCubeModularFunction a) =
      frickeCubeModularFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  simp [frickeCubeModularFunction]

/-- Opposite residue vectors give the same arithmetic regularized square. -/
@[simp]
theorem frickeSquareModularFunction_neg (a : Fin 2 → ZMod N) :
    frickeSquareModularFunction (-a) = frickeSquareModularFunction a := by
  simp [frickeSquareModularFunction]

/-- Opposite residue vectors give the same arithmetic regularized cube. -/
@[simp]
theorem frickeCubeModularFunction_neg (a : Fin 2 → ZMod N) :
    frickeCubeModularFunction (-a) = frickeCubeModularFunction a := by
  simp [frickeCubeModularFunction]

/-- The regularized square vanishes precisely at the zeros of `E₄` and of its division value.
In particular vanishing of `E₆` causes no additional zeros. -/
@[simp]
theorem frickeSquareFunction_eq_zero_iff (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeSquareFunction a τ = 0 ↔ ModularForm.E₄ τ = 0 ∨
      EisensteinSeries.weightedG2 (Pi.single a 1) τ = 0 := by
  simp [frickeSquareFunction, _root_.ModularForm.discriminant_ne_zero, Real.pi_ne_zero]

/-- The regularized cube vanishes precisely at the zeros of `E₆` and of its division value.
In particular vanishing of `E₄` causes no additional zeros. -/
@[simp]
theorem frickeCubeFunction_eq_zero_iff (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeCubeFunction a τ = 0 ↔ ModularForm.E₆ τ = 0 ∨
      EisensteinSeries.weightedG2 (Pi.single a 1) τ = 0 := by
  simp [frickeCubeFunction, _root_.ModularForm.discriminant_ne_zero, Real.pi_ne_zero]

/-- Regularized square values at imaginary quadratic points are algebraic, including the
nonvanishing values at `j = 1728`. No maximal-order hypothesis is required. -/
theorem isAlgebraic_frickeSquareFunction_of_quadratic (r : Fin 2 → ZMod N) {τ : ℍ}
    {a b c : ℤ} (ha : a ≠ 0) (hτ : (a : ℂ) * τ ^ 2 + b * τ + c = 0) :
    IsAlgebraic ℚ (frickeSquareFunction r τ) :=
  isAlgebraic_of_mem_modularFunctionField_of_quadratic
    (frickeSquareModularFunction r).property ha hτ (by simp)

/-- Regularized cube values at imaginary quadratic points are algebraic, including the
nonvanishing values at `j = 0`. No maximal-order hypothesis is required. -/
theorem isAlgebraic_frickeCubeFunction_of_quadratic (r : Fin 2 → ZMod N) {τ : ℍ}
    {a b c : ℤ} (ha : a ≠ 0) (hτ : (a : ℂ) * τ ^ 2 + b * τ + c = 0) :
    IsAlgebraic ℚ (frickeCubeFunction r τ) :=
  isAlgebraic_of_mem_modularFunctionField_of_quadratic
    (frickeCubeModularFunction r).property ha hτ (by simp)

/-- At every level `N > 1`, some regularized square has a nonzero value at the Gaussian CM
point, where every ordinary Fricke value is zero. -/
theorem exists_frickeSquareFunction_I_ne_zero (hN : N ≠ 1) :
    ∃ a : Fin 2 → ZMod N, a ≠ 0 ∧ frickeSquareFunction a UpperHalfPlane.I ≠ 0 := by
  obtain ⟨a, ha, hv⟩ := EisensteinSeries.exists_weightedG2_single_ne_zero hN UpperHalfPlane.I
  exact ⟨a, ha, by simpa [ModularForm.E₄_I_ne_zero] using hv⟩

/-- At every level `N > 1`, some regularized cube has a nonzero value at the Eisenstein CM
point, where every ordinary Fricke value is zero. -/
theorem exists_frickeCubeFunction_ρ_ne_zero (hN : N ≠ 1) :
    ∃ a : Fin 2 → ZMod N, a ≠ 0 ∧ frickeCubeFunction a ρ ≠ 0 := by
  obtain ⟨a, ha, hv⟩ := EisensteinSeries.exists_weightedG2_single_ne_zero hN ρ
  exact ⟨a, ha, by simpa [ModularForm.E₆_ρ_ne_zero] using hv⟩

open PeriodPair in
/-- A multiplication matrix acts on a regularized square value by multiplying its division
point. The formula is valid at `j = 1728`, where the ordinary Fricke values all vanish. -/
theorem unop_modularFunctionFieldGLAction_frickeSquareModularFunction_apply_of_quadratic
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    (z : QuadraticAlgebra ℤ (-C) (-B)) {M : GL (Fin 2) (ZMod N)}
    (hM : (M : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      z.periodMulMatrix.map (Int.castRingHom (ZMod N))) (a : Fin 2 → ZMod N) :
    (unop (modularFunctionFieldGLAction N M) (frickeSquareModularFunction a) :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      ((ModularForm.E₄ τ ^ 2 / _root_.ModularForm.discriminant τ *
        ((((N : ℂ) ^ 2)⁻¹ * ℘[τ.periodPair]
          ((z.re + z.im * τ) * (((a 0).val * (τ : ℂ) + (a 1).val) / N))) ^ 2) /
        (2 * π * Complex.I) ^ 4 : ℂ) : OnePoint ℂ) := by
  rw [unop_modularFunctionFieldGLAction_frickeSquareModularFunction,
    coe_frickeSquareModularFunction, frickeSquareMeromorphicFunction_ofQuotient_mk,
    frickeSquareFunction_def, hM,
    EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply hτ]

open PeriodPair in
/-- A multiplication matrix acts on a regularized cube value by multiplying its division
point. The formula is valid at `j = 0`, where the ordinary Fricke values all vanish. -/
theorem unop_modularFunctionFieldGLAction_frickeCubeModularFunction_apply_of_quadratic
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    (z : QuadraticAlgebra ℤ (-C) (-B)) {M : GL (Fin 2) (ZMod N)}
    (hM : (M : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      z.periodMulMatrix.map (Int.castRingHom (ZMod N))) (a : Fin 2 → ZMod N) :
    (unop (modularFunctionFieldGLAction N M) (frickeCubeModularFunction a) :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      ((ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 *
        ((((N : ℂ) ^ 2)⁻¹ * ℘[τ.periodPair]
          ((z.re + z.im * τ) * (((a 0).val * (τ : ℂ) + (a 1).val) / N))) ^ 3) /
        (2 * π * Complex.I) ^ 6 : ℂ) : OnePoint ℂ) := by
  rw [unop_modularFunctionFieldGLAction_frickeCubeModularFunction,
    coe_frickeCubeModularFunction, frickeCubeMeromorphicFunction_ofQuotient_mk,
    frickeCubeFunction_def, hM,
    EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply hτ]

/-! ### Regularized products -/

/-- The regularized product `f_a f_b / (j - 1728)`, given by its holomorphic division-value
formula even at points where `j = 1728`. Its diagonal `a = b` is `frickeSquareFunction a`. -/
def frickePairFunction (a b : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ModularForm.E₄ τ ^ 2 / _root_.ModularForm.discriminant τ *
    (EisensteinSeries.weightedG2 (Pi.single a 1) τ *
      EisensteinSeries.weightedG2 (Pi.single b 1) τ) / (2 * π * Complex.I) ^ 4

/-- The regularized product `f_a f_b f_c / j`, given by its holomorphic division-value formula
even at points where `j = 0`. Its diagonal `a = b = c` is `frickeCubeFunction a`. -/
def frickeTripleFunction (a b c : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 *
    (EisensteinSeries.weightedG2 (Pi.single a 1) τ *
      EisensteinSeries.weightedG2 (Pi.single b 1) τ *
        EisensteinSeries.weightedG2 (Pi.single c 1) τ) / (2 * π * Complex.I) ^ 6

/-- The division-value formula for the regularized product of two Fricke functions. -/
theorem frickePairFunction_def (a b : Fin 2 → ZMod N) (τ : ℍ) :
    frickePairFunction a b τ =
      ModularForm.E₄ τ ^ 2 / _root_.ModularForm.discriminant τ *
        (EisensteinSeries.weightedG2 (Pi.single a 1) τ *
          EisensteinSeries.weightedG2 (Pi.single b 1) τ) / (2 * π * Complex.I) ^ 4 :=
  (rfl)

/-- The division-value formula for the regularized product of three Fricke functions. -/
theorem frickeTripleFunction_def (a b c : Fin 2 → ZMod N) (τ : ℍ) :
    frickeTripleFunction a b c τ =
      ModularForm.E₆ τ ^ 3 / _root_.ModularForm.discriminant τ ^ 2 *
        (EisensteinSeries.weightedG2 (Pi.single a 1) τ *
          EisensteinSeries.weightedG2 (Pi.single b 1) τ *
            EisensteinSeries.weightedG2 (Pi.single c 1) τ) / (2 * π * Complex.I) ^ 6 :=
  (rfl)

/-- The regularized product of two Fricke functions times `j - 1728` is their product. -/
theorem frickePairFunction_mul_j_sub (a b : Fin 2 → ZMod N) (τ : ℍ) :
    frickePairFunction a b τ * (ModularForm.j τ - 1728) =
      frickeFunction a τ * frickeFunction b τ := by
  rw [frickePairFunction_def, ModularForm.j_sub_1728, frickeFunction_def, frickeFunction_def]
  ring

/-- The regularized product of three Fricke functions times `j` is their product. -/
theorem frickeTripleFunction_mul_j (a b c : Fin 2 → ZMod N) (τ : ℍ) :
    frickeTripleFunction a b c τ * ModularForm.j τ =
      frickeFunction a τ * frickeFunction b τ * frickeFunction c τ := by
  rw [frickeTripleFunction_def, ModularForm.j_apply, frickeFunction_def, frickeFunction_def,
    frickeFunction_def]
  ring

/-- The regularized products of two Fricke functions are holomorphic on the upper half-plane. -/
theorem mdifferentiable_frickePairFunction (a b : Fin 2 → ZMod N) :
    MDiff (frickePairFunction a b) := by
  have h := (((ModularForm.E₄.holo'.pow 2).div CuspForm.discriminant.holo'
    _root_.ModularForm.discriminant_ne_zero).mul
      ((EisensteinSeries.weightedG2_mdifferentiable (Pi.single a 1)).mul
        (EisensteinSeries.weightedG2_mdifferentiable (Pi.single b 1)))).mul
          (mdifferentiable_const (c := ((2 * π * Complex.I) ^ 4)⁻¹))
  convert h using 1
  ext τ
  simp [frickePairFunction, div_eq_mul_inv]

/-- The regularized products of three Fricke functions are holomorphic on the upper
half-plane. -/
theorem mdifferentiable_frickeTripleFunction (a b c : Fin 2 → ZMod N) :
    MDiff (frickeTripleFunction a b c) := by
  have h := (((ModularForm.E₆.holo'.pow 3).div (CuspForm.discriminant.holo'.pow 2)
    (fun τ ↦ pow_ne_zero 2 (_root_.ModularForm.discriminant_ne_zero τ))).mul
      (((EisensteinSeries.weightedG2_mdifferentiable (Pi.single a 1)).mul
        (EisensteinSeries.weightedG2_mdifferentiable (Pi.single b 1))).mul
          (EisensteinSeries.weightedG2_mdifferentiable (Pi.single c 1)))).mul
            (mdifferentiable_const (c := ((2 * π * Complex.I) ^ 6)⁻¹))
  convert h using 1
  ext τ
  simp [frickeTripleFunction, div_eq_mul_inv]

/-- Integral special linear matrices act on the regularized products of two Fricke functions by
right multiplication on both residue rows. -/
theorem frickePairFunction_smul (a b : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    frickePairFunction a b (γ • τ) =
      frickePairFunction (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
        (b ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
  have hd := denom_ne_zero γ τ
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := MonoidHom.mem_range.2 ⟨γ, rfl⟩
  have ha := congrFun (EisensteinSeries.weightedG2_single_slash a γ) τ
  have hb := congrFun (EisensteinSeries.weightedG2_single_slash b γ) τ
  rw [ModularForm.SL_slash_apply] at ha hb
  have h₄ : ModularForm.E₄ (γ • τ) = denom γ τ ^ (4 : ℤ) * ModularForm.E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' _ hγ τ
  have h₁₂ : _root_.ModularForm.discriminant (γ • τ) =
      denom γ τ ^ (12 : ℤ) * _root_.ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [frickePairFunction_def, frickePairFunction_def, ← ha, ← hb, h₄, h₁₂]
  field_simp

/-- Integral special linear matrices act on the regularized products of three Fricke functions
by right multiplication on all three residue rows. -/
theorem frickeTripleFunction_smul (a b c : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    frickeTripleFunction a b c (γ • τ) =
      frickeTripleFunction (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
        (b ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
        (c ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
  have hd := denom_ne_zero γ τ
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := MonoidHom.mem_range.2 ⟨γ, rfl⟩
  have ha := congrFun (EisensteinSeries.weightedG2_single_slash a γ) τ
  have hb := congrFun (EisensteinSeries.weightedG2_single_slash b γ) τ
  have hc := congrFun (EisensteinSeries.weightedG2_single_slash c γ) τ
  rw [ModularForm.SL_slash_apply] at ha hb hc
  have h₆ : ModularForm.E₆ (γ • τ) = denom γ τ ^ (6 : ℤ) * ModularForm.E₆ τ :=
    SlashInvariantForm.slash_action_eqn'' _ hγ τ
  have h₁₂ : _root_.ModularForm.discriminant (γ • τ) =
      denom γ τ ^ (12 : ℤ) * _root_.ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [frickeTripleFunction_def, frickeTripleFunction_def, ← ha, ← hb, ← hc, h₆, h₁₂]
  field_simp

/-- The regularized products of two Fricke functions are `O(exp(2π Im τ))` at infinity. -/
theorem isBigO_frickePairFunction_atImInfty (a b : Fin 2 → ZMod N) :
    frickePairFunction a b =O[atImInfty] fun τ ↦ Real.exp (2 * π * τ.im) := by
  have hΔ := _root_.ModularForm.exp_isBigO_discriminant.inv_rev
    (Eventually.of_forall fun τ h ↦ (Real.exp_ne_zero _ h).elim)
  have h := ((((EisensteinSeries.tendsto_E_atImInfty (k := 4)).isBigO_one ℝ).pow 2).mul
    ((EisensteinSeries.isBoundedAtImInfty_weightedG2 (Pi.single a (1 : ℂ))).mul
      (EisensteinSeries.isBoundedAtImInfty_weightedG2 (Pi.single b (1 : ℂ))))).mul hΔ
  refine (h.const_mul_left (((2 * π * Complex.I) ^ 4)⁻¹)).congr
    (fun τ ↦ ?_) (fun τ ↦ ?_)
  · simp [frickePairFunction, _root_.ModularForm.E₄, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]
  · simp [← Real.exp_neg]

/-- The regularized products of three Fricke functions are `O(exp(4π Im τ))` at infinity. -/
theorem isBigO_frickeTripleFunction_atImInfty (a b c : Fin 2 → ZMod N) :
    frickeTripleFunction a b c =O[atImInfty] fun τ ↦ Real.exp (4 * π * τ.im) := by
  have hΔ := _root_.ModularForm.exp_isBigO_discriminant.inv_rev
    (Eventually.of_forall fun τ h ↦ (Real.exp_ne_zero _ h).elim)
  have h := ((((EisensteinSeries.tendsto_E_atImInfty (k := 6)).isBigO_one ℝ).pow 3).mul
    (((EisensteinSeries.isBoundedAtImInfty_weightedG2 (Pi.single a (1 : ℂ))).mul
      (EisensteinSeries.isBoundedAtImInfty_weightedG2 (Pi.single b (1 : ℂ)))).mul
        (EisensteinSeries.isBoundedAtImInfty_weightedG2 (Pi.single c (1 : ℂ))))).mul (hΔ.pow 2)
  refine (h.const_mul_left (((2 * π * Complex.I) ^ 6)⁻¹)).congr
    (fun τ ↦ ?_) (fun τ ↦ ?_)
  · simp [frickeTripleFunction, _root_.ModularForm.E₆, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]
  · simp only [Pi.one_apply, one_pow, one_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    ring

/-- The regularized product of two Fricke functions as a meromorphic function on `X(N)`. -/
def frickePairMeromorphicFunction (a b : Fin 2 → ZMod N) :
    MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (Gamma N).meromorphicFunctionOfInvariant (frickePairFunction a b)
    (mdifferentiable_frickePairFunction a b)
    (fun _ hγ τ ↦ by rw [frickePairFunction_smul]; simp [Gamma_mem'.mp hγ])
    (fun _ ↦ ⟨2 * π, by simpa only [frickePairFunction_smul] using
      isBigO_frickePairFunction_atImInfty _ _⟩)

/-- The regularized product of three Fricke functions as a meromorphic function on `X(N)`. -/
def frickeTripleMeromorphicFunction (a b c : Fin 2 → ZMod N) :
    MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (Gamma N).meromorphicFunctionOfInvariant (frickeTripleFunction a b c)
    (mdifferentiable_frickeTripleFunction a b c)
    (fun _ hγ τ ↦ by rw [frickeTripleFunction_smul]; simp [Gamma_mem'.mp hγ])
    (fun _ ↦ ⟨4 * π, by simpa only [frickeTripleFunction_smul] using
      isBigO_frickeTripleFunction_atImInfty _ _ _⟩)

/-- The regularized product of two Fricke functions has its holomorphic division-value formula
at every interior point, including the zeros of `j - 1728`. -/
@[simp]
theorem frickePairMeromorphicFunction_ofQuotient_mk (a b : Fin 2 → ZMod N) (τ : ℍ) :
    frickePairMeromorphicFunction a b (ofQuotient (Quotient.mk _ τ)) =
      (frickePairFunction a b τ : OnePoint ℂ) :=
  Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The regularized product of three Fricke functions has its holomorphic division-value
formula at every interior point, including the zeros of `j`. -/
@[simp]
theorem frickeTripleMeromorphicFunction_ofQuotient_mk (a b c : Fin 2 → ZMod N) (τ : ℍ) :
    frickeTripleMeromorphicFunction a b c (ofQuotient (Quotient.mk _ τ)) =
      (frickeTripleFunction a b c τ : OnePoint ℂ) :=
  Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The regularized product `f_a f_b / (j - 1728)`, as an arithmetic modular function of
level `N`. -/
def frickePairModularFunction (a b : Fin 2 → ZMod N) : modularFunctionField N :=
  frickeModularFunction a * frickeModularFunction b /
    (modularFunctionFieldMapOfLevelOne N
      ⟨ModularGroup.jMeromorphicFunction,
        ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩ - 1728)

/-- The regularized product `f_a f_b f_c / j`, as an arithmetic modular function of level `N`. -/
def frickeTripleModularFunction (a b c : Fin 2 → ZMod N) : modularFunctionField N :=
  frickeModularFunction a * frickeModularFunction b * frickeModularFunction c /
    modularFunctionFieldMapOfLevelOne N
      ⟨ModularGroup.jMeromorphicFunction,
        ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩

/-- The arithmetic quotient `f_a f_b / (j - 1728)` agrees with its holomorphic construction on
the modular curve, including above `j = 1728`. -/
@[simp]
theorem coe_frickePairModularFunction (a b : Fin 2 → ZMod N) :
    (frickePairModularFunction a b :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
        frickePairMeromorphicFunction a b := by
  let J := Subgroup.compactifiedQuotientComap
    (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R ModularGroup.jMeromorphicFunction
  have hJ (τ : ℍ) : J (ofQuotient (Quotient.mk _ τ)) = (ModularForm.j τ : OnePoint ℂ) := by
    simp [J, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
  have hne : J - 1728 ≠ 0 := by
    intro h
    have hv := congrArg (fun F : MeromorphicFunction
      ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient ↦ F (ofQuotient (Quotient.mk _ ρ)))
      (sub_eq_zero.mp h)
    rw [hJ, ← map_ofNat (algebraMap ℂ _) 1728, MeromorphicFunction.coe_algebraMap] at hv
    simp [ModularForm.j_ρ] at hv
  simp only [frickePairModularFunction, Subfield.coe_div, Subfield.coe_mul,
    Subfield.coe_sub, coe_frickeModularFunction,
    coe_modularFunctionFieldMapOfLevelOne_apply]
  apply (div_eq_iff hne).mpr
  apply meromorphicFunction_ext
  intro τ
  rw [MeromorphicFunction.mul_apply_of_eq_coe (frickeMeromorphicFunction_ofQuotient_mk a τ)
      (frickeMeromorphicFunction_ofQuotient_mk b τ),
    MeromorphicFunction.mul_apply_of_eq_coe (frickePairMeromorphicFunction_ofQuotient_mk a b τ)
      (MeromorphicFunction.sub_apply_of_eq_coe (hJ τ) (by
        rw [← map_ofNat (algebraMap ℂ _) 1728, MeromorphicFunction.coe_algebraMap]))]
  exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) (frickePairFunction_mul_j_sub a b τ).symm

/-- The arithmetic quotient `f_a f_b f_c / j` agrees with its holomorphic construction on the
modular curve, including above `j = 0`. -/
@[simp]
theorem coe_frickeTripleModularFunction (a b c : Fin 2 → ZMod N) :
    (frickeTripleModularFunction a b c :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
        frickeTripleMeromorphicFunction a b c := by
  let J := Subgroup.compactifiedQuotientComap
    (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R ModularGroup.jMeromorphicFunction
  have hJ (τ : ℍ) : J (ofQuotient (Quotient.mk _ τ)) = (ModularForm.j τ : OnePoint ℂ) := by
    simp [J, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
  have hne : J ≠ 0 := by
    intro h
    have hv := congrArg (fun F : MeromorphicFunction
      ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient ↦
        F (ofQuotient (Quotient.mk _ UpperHalfPlane.I))) h
    simp [hJ, ModularForm.j_I] at hv
  simp only [frickeTripleModularFunction, Subfield.coe_div, Subfield.coe_mul,
    coe_frickeModularFunction, coe_modularFunctionFieldMapOfLevelOne_apply]
  apply (div_eq_iff hne).mpr
  apply meromorphicFunction_ext
  intro τ
  rw [MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe
      (frickeMeromorphicFunction_ofQuotient_mk a τ) (frickeMeromorphicFunction_ofQuotient_mk b τ))
      (frickeMeromorphicFunction_ofQuotient_mk c τ),
    MeromorphicFunction.mul_apply_of_eq_coe
      (frickeTripleMeromorphicFunction_ofQuotient_mk a b c τ) (hJ τ)]
  exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) (frickeTripleFunction_mul_j a b c τ).symm

/-- The general linear action on the regularized products of two Fricke functions multiplies
both residue rows. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_frickePairModularFunction
    (γ : GL (Fin 2) (ZMod N)) (a b : Fin 2 → ZMod N) :
    unop (modularFunctionFieldGLAction N γ) (frickePairModularFunction a b) =
      frickePairModularFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N)))
        (b ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  simp [frickePairModularFunction, map_ofNat]

/-- The general linear action on the regularized products of three Fricke functions multiplies
all three residue rows. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_frickeTripleModularFunction
    (γ : GL (Fin 2) (ZMod N)) (a b c : Fin 2 → ZMod N) :
    unop (modularFunctionFieldGLAction N γ) (frickeTripleModularFunction a b c) =
      frickeTripleModularFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N)))
        (b ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N)))
        (c ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  simp [frickeTripleModularFunction]

end TauCeti
