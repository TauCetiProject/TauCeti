/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Map
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Conj
public import TauCeti.Analysis.Complex.Fuchsian.Descent
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
public import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GammaTwo
public import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import TauCeti.RingTheory.PowerSeries.Order
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# The modular lambda uniformization

This file identifies the eta-quotient `TauCeti.ModularForm.modularLambda` with the universal
covering of the twice-punctured plane.  The acting group is always its effective image in
`PSL(2, ℝ)`; in particular, the central pair `±1` is not counted twice.

The first part fixes the effective group and the two punctured targets and descends lambda to the
ordinary orbit quotient.  Keeping this elementary layer separate makes the later compactification
argument insensitive to representatives in `SL(2, ℤ)`.

This is the implementation of §2.2 of the plan accepted in TauCetiRoadmap PR #2434.  The precise
accepted-files packet is
`07af49ecab9ff5439b071c6110b8e71961f2cce15d0c77798e01f11d82065e32`.
-/

public noncomputable section

open Complex Filter MulAction OnePoint Set Subgroup Topology UpperHalfPlane
open TauCeti.RiemannSurface
open scoped ContDiff Manifold MatrixGroups

namespace TauCeti.ModularForm

/-- The effective level-two modular group acting on the upper half-plane.  Mapping to
`PSL(2, ℝ)` divides out exactly the scalar kernel `±1`. -/
abbrev GammaTwoEffective : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma 2).map sl2zToPSL2R

instance : DiscreteTopology GammaTwoEffective :=
  Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2)

private theorem conjugate_S_not_mem_Gamma_two (γ : SL(2, ℤ)) :
    γ * ModularGroup.S * γ⁻¹ ∉ CongruenceSubgroup.Gamma 2 := by
  intro h
  have hS : ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
    simpa [mul_assoc] using
      (CongruenceSubgroup.Gamma_normal 2).conj_mem _ h γ⁻¹
  norm_num [CongruenceSubgroup.Gamma_mem] at hS

private theorem conjugate_T_inv_S_not_mem_Gamma_two (γ : SL(2, ℤ)) :
    γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹ ∉
      CongruenceSubgroup.Gamma 2 := by
  intro h
  have hTS : ModularGroup.T⁻¹ * ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
    simpa [mul_assoc] using
      (CongruenceSubgroup.Gamma_normal 2).conj_mem _ h γ⁻¹
  norm_num [CongruenceSubgroup.Gamma_mem, ModularGroup.coe_T,
    ModularGroup.coe_S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hTS

/-- The effective action of `Γ(2)/{±I}` has no elliptic stabilizers. -/
theorem stabilizer_gammaTwoEffective_eq_bot (τ : ℍ) :
    MulAction.stabilizer GammaTwoEffective τ = ⊥ := by
  rw [← Subgroup.card_eq_one]
  by_contra h
  rcases (CongruenceSubgroup.Gamma 2).exists_smul_eq_of_card_stabilizer_ne_one h with
    ⟨γ, rfl, -⟩ | ⟨γ, rfl, -⟩
  · exact h (by simpa [conjugate_S_not_mem_Gamma_two γ] using
      (CongruenceSubgroup.Gamma 2).card_stabilizer_map_smul_I γ)
  · exact h (by simpa [conjugate_T_inv_S_not_mem_Gamma_two γ] using
      (CongruenceSubgroup.Gamma 2).card_stabilizer_map_smul_ρ γ)

/-- Equivalently, `Γ(2)/{±I}` acts freely on the upper half-plane. -/
instance : IsCancelSMul GammaTwoEffective ℍ :=
  isCancelSMul_iff_stabilizer_eq_bot.mpr stabilizer_gammaTwoEffective_eq_bot

/-- The compactification has exactly the three cusp orbits represented by `∞`, `0` and `1`;
there is no fourth puncture hidden by passing to the effective image. -/
theorem natCard_cuspOrbit_gammaTwoEffective : Nat.card GammaTwoEffective.CuspOrbit = 3 :=
  TauCeti.card_cuspOrbit_Gamma_two

/-! ### The three normalized cusp data -/

/-- The normalized width-two datum at the cusp `∞` of `Γ(2)`. -/
abbrev gammaTwoCuspDatumInfty : GammaTwoEffective.CuspDatum :=
  TauCeti.cuspDatumInftyGamma 2

/-- The width-two datum at the cusp `0`, transported from `∞` by `S`. -/
def gammaTwoCuspDatumZero : GammaTwoEffective.CuspDatum :=
  gammaTwoCuspDatumInfty.conj
    (TauCeti.conjAct_sl2zToPSL2R_smul_map_Gamma (N := 2) ModularGroup.S)

/-- The width-two datum at the cusp `1`, transported from `∞` by `T S`. -/
def gammaTwoCuspDatumOne : GammaTwoEffective.CuspDatum :=
  gammaTwoCuspDatumInfty.conj
    (TauCeti.conjAct_sl2zToPSL2R_smul_map_Gamma (N := 2)
      (ModularGroup.T * ModularGroup.S))

/-- The cusp coordinate of the normalized datum at `∞` is the native width-two parameter. -/
@[simp]
theorem coordinate_gammaTwoCuspDatumInfty (τ : ℍ) :
    TauCeti.Subgroup.CuspDatum.coordinate gammaTwoCuspDatumInfty τ =
      Function.Periodic.qParam 2 τ := by
  simp [TauCeti.Subgroup.CuspDatum.coordinate_apply]

/-- Reading an invariant function in the normalized datum at `∞` is its width-two cusp
function. -/
@[simp]
theorem cuspExtension_gammaTwoCuspDatumInfty (f : ℍ → ℂ) :
    TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumInfty f =
      UpperHalfPlane.cuspFunction 2 f := by
  simp [TauCeti.Subgroup.CuspDatum.cuspExtension_def]

/-- All three standard cusp data have width two. -/
@[simp]
theorem gammaTwoCuspDatumZero_width : gammaTwoCuspDatumZero.width = 2 := by
  simp [gammaTwoCuspDatumZero]

@[simp]
theorem gammaTwoCuspDatumOne_width : gammaTwoCuspDatumOne.width = 2 := by
  simp [gammaTwoCuspDatumOne]

/-- Conjugating the input by `S` identifies the coordinate at `0` with the coordinate at
`∞`. -/
theorem coordinate_gammaTwoCuspDatumZero (τ : ℍ) :
    TauCeti.Subgroup.CuspDatum.coordinate gammaTwoCuspDatumZero
        (sl2zToPSL2R ModularGroup.S • τ) =
      Function.Periodic.qParam 2 τ := by
  simpa [gammaTwoCuspDatumZero] using
    (TauCeti.Subgroup.CuspDatum.coordinate_conj_smul gammaTwoCuspDatumInfty
      (TauCeti.conjAct_sl2zToPSL2R_smul_map_Gamma (N := 2) ModularGroup.S) τ)

/-- Conjugating the input by `T S` identifies the coordinate at `1` with the coordinate at
`∞`. -/
theorem coordinate_gammaTwoCuspDatumOne (τ : ℍ) :
    TauCeti.Subgroup.CuspDatum.coordinate gammaTwoCuspDatumOne
        (sl2zToPSL2R (ModularGroup.T * ModularGroup.S) • τ) =
      Function.Periodic.qParam 2 τ := by
  simp [gammaTwoCuspDatumOne]

/-- The cusp extension at `0` is the width-two cusp function after applying `S`. -/
theorem cuspExtension_gammaTwoCuspDatumZero (f : ℍ → ℂ) :
    TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumZero f =
      UpperHalfPlane.cuspFunction 2
        (fun τ : ℍ ↦ f (sl2zToPSL2R ModularGroup.S • τ)) := by
  simp [gammaTwoCuspDatumZero, TauCeti.Subgroup.CuspDatum.cuspExtension_def]

/-- The cusp extension at `1` is the width-two cusp function after applying `T S`. -/
theorem cuspExtension_gammaTwoCuspDatumOne (f : ℍ → ℂ) :
    TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumOne f =
      UpperHalfPlane.cuspFunction 2
        (fun τ : ℍ ↦ f
          (sl2zToPSL2R (ModularGroup.T * ModularGroup.S) • τ)) := by
  simp [gammaTwoCuspDatumOne, TauCeti.Subgroup.CuspDatum.cuspExtension_def]

/-- At the cusp `0`, the normalized local parameter `(1 - λ) / 16` is exactly the same
width-two analytic germ as `λ / 16` at `∞`. -/
theorem cuspExtension_one_sub_modularLambda_div_sixteen_at_zero :
    TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumZero
        (fun τ : ℍ ↦ (1 - modularLambda τ) / 16) =
      UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16) := by
  rw [cuspExtension_gammaTwoCuspDatumZero
    (fun τ : ℍ ↦ (1 - modularLambda τ) / 16)]
  congr 1
  funext τ
  rw [sl2zToPSL2R_smul, ModularGroup.coe_S_smul,
    modularLambda_neg_one_div τ.im_pos]
  ring

/-- The local coordinate `(1 - λ) / 16` is analytic at the cusp `0`. -/
theorem analyticAt_cuspExtension_one_sub_modularLambda_div_sixteen_at_zero :
    AnalyticAt ℂ
      (TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumZero
        (fun τ : ℍ ↦ (1 - modularLambda τ) / 16)) 0 := by
  rw [cuspExtension_one_sub_modularLambda_div_sixteen_at_zero]
  exact analyticAt_cuspFunction_modularLambda_div_sixteen

/-- The exact transformed reciprocal at the cusp `1`.  Its right-hand side is the normalized
lambda coordinate multiplied by the analytic unit `(1 - λ)⁻¹`. -/
theorem neg_inv_modularLambda_TS_div_sixteen (τ : ℍ) :
    -((modularLambda
        (sl2zToPSL2R (ModularGroup.T * ModularGroup.S) • τ : ℍ))⁻¹) / 16 =
      (modularLambda τ / 16) / (1 - modularLambda τ) := by
  rw [sl2zToPSL2R_smul, mul_smul, ModularGroup.coe_T_smul,
    modularLambda_add_one (ModularGroup.S • τ).im_pos, ModularGroup.coe_S_smul,
    modularLambda_neg_one_div τ.im_pos]
  have h0 := modularLambda_ne_zero τ.im_pos
  have h1 := modularLambda_ne_one τ.im_pos
  field_simp [h0, h1]
  ring

/-- The cusp orbit represented by `∞`. -/
def gammaTwoCuspInfty : GammaTwoEffective.CuspOrbit :=
  gammaTwoCuspDatumInfty.cuspOrbit

/-- The cusp orbit represented by `0 = S ∞`. -/
def gammaTwoCuspZero : GammaTwoEffective.CuspOrbit :=
  gammaTwoCuspDatumZero.cuspOrbit

/-- The cusp orbit represented by `1 = T S ∞`. -/
def gammaTwoCuspOne : GammaTwoEffective.CuspOrbit :=
  gammaTwoCuspDatumOne.cuspOrbit

/-- The datum at `∞` agrees with the arithmetic cusp represented by the identity matrix. -/
theorem gammaTwoCuspInfty_eq_cuspOrbitOfSL2Z :
    gammaTwoCuspInfty = (CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z 1 := by
  apply Subtype.ext
  simp [gammaTwoCuspInfty, gammaTwoCuspDatumInfty,
    Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val]

private theorem cuspOrbitConjEquiv_cuspOrbitOfSL2Z (δ γ : SL(2, ℤ)) :
    Subgroup.cuspOrbitConjEquiv
        (TauCeti.conjAct_sl2zToPSL2R_smul_map_Gamma (N := 2) δ)
        ((CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z γ) =
      (CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z (δ * γ) := by
  let c : ((CongruenceSubgroup.Gamma 2).map sl2zToPSL2R).cuspPoints :=
    ⟨sl2zToPSL2R γ • (∞ : OnePoint ℝ), Subgroup.mem_cuspPoints.mpr
      ((CongruenceSubgroup.Gamma 2).isCuspPoint_map_sl2zToPSL2R_smul_infty γ)⟩
  have hc : (CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z γ =
      ((CongruenceSubgroup.Gamma 2).map sl2zToPSL2R).cuspOrbitMk c := by
    apply Subtype.ext
    simp [c]
  rw [hc, Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  apply Subtype.ext
  rw [Subgroup.cuspOrbitMk_val,
    Subgroup.cuspOrbitOfSL2Z_val (CongruenceSubgroup.Gamma 2)]
  simp [c, map_mul, mul_smul]

/-- The transported datum at `0` agrees with the arithmetic cusp represented by `S`. -/
theorem gammaTwoCuspZero_eq_cuspOrbitOfSL2Z :
    gammaTwoCuspZero =
      (CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z ModularGroup.S := by
  rw [gammaTwoCuspZero, gammaTwoCuspDatumZero,
    Subgroup.CuspDatum.cuspOrbit_conj]
  change Subgroup.cuspOrbitConjEquiv _ gammaTwoCuspInfty = _
  rw [gammaTwoCuspInfty_eq_cuspOrbitOfSL2Z]
  simpa only [mul_one] using
    cuspOrbitConjEquiv_cuspOrbitOfSL2Z ModularGroup.S 1

/-- The transported datum at `1` agrees with the arithmetic cusp represented by `T S`. -/
theorem gammaTwoCuspOne_eq_cuspOrbitOfSL2Z :
    gammaTwoCuspOne =
      (CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z
        (ModularGroup.T * ModularGroup.S) := by
  rw [gammaTwoCuspOne, gammaTwoCuspDatumOne,
    Subgroup.CuspDatum.cuspOrbit_conj]
  change Subgroup.cuspOrbitConjEquiv _ gammaTwoCuspInfty = _
  rw [gammaTwoCuspInfty_eq_cuspOrbitOfSL2Z]
  simpa only [mul_one] using cuspOrbitConjEquiv_cuspOrbitOfSL2Z
    (ModularGroup.T * ModularGroup.S) 1

/-- Every cusp of `Γ(2)` is represented by exactly one of the standard parity classes.  This
first theorem records exhaustiveness; pairwise distinctness below upgrades it to uniqueness. -/
theorem gammaTwoCuspOrbit_eq_infty_or_zero_or_one (C : GammaTwoEffective.CuspOrbit) :
    C = gammaTwoCuspInfty ∨ C = gammaTwoCuspZero ∨ C = gammaTwoCuspOne := by
  obtain ⟨g, rfl⟩ := (CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z_surjective C
  rcases Int.even_or_odd (g 1 0) with hc | hc
  · left
    rw [gammaTwoCuspInfty_eq_cuspOrbitOfSL2Z]
    obtain ⟨γ, hγ, m, rfl⟩ :=
      CongruenceSubgroup.exists_mem_Gamma_two_eq_mul_T_zpow hc
    apply ((CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z_eq_iff _ _).2
    refine ⟨γ, hγ, ?_⟩
    have hgroup : (γ * ModularGroup.T ^ m)⁻¹ * γ * 1 =
        (ModularGroup.T ^ m)⁻¹ := by group
    rw [hgroup]
    simp [ModularGroup.coe_T_zpow]
  · rcases Int.even_or_odd (g 0 0) with ha | ha
    · right; left
      rw [gammaTwoCuspZero_eq_cuspOrbitOfSL2Z]
      obtain ⟨γ, hγ, m, rfl⟩ :=
        CongruenceSubgroup.exists_mem_Gamma_two_eq_mul_S_mul_T_zpow ha
      apply ((CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z_eq_iff _ _).2
      refine ⟨γ, hγ, ?_⟩
      have hgroup : (γ * ModularGroup.S * ModularGroup.T ^ m)⁻¹ * γ * ModularGroup.S =
          (ModularGroup.T ^ m)⁻¹ := by group
      rw [hgroup]
      simp [ModularGroup.coe_T_zpow]
    · right; right
      rw [gammaTwoCuspOne_eq_cuspOrbitOfSL2Z]
      obtain ⟨γ, hγ, m, rfl⟩ :=
        CongruenceSubgroup.exists_mem_Gamma_two_eq_mul_T_mul_S_mul_T_zpow ha hc
      apply ((CongruenceSubgroup.Gamma 2).cuspOrbitOfSL2Z_eq_iff _ _).2
      refine ⟨γ, hγ, ?_⟩
      have hgroup :
          (γ * ModularGroup.T * ModularGroup.S * ModularGroup.T ^ m)⁻¹ * γ *
              (ModularGroup.T * ModularGroup.S) =
            (ModularGroup.T ^ m)⁻¹ := by group
      rw [hgroup]
      simp [ModularGroup.coe_T_zpow]

/-- The ordered list of the three standard cusp orbits. -/
def gammaTwoCuspOfFin : Fin 3 → GammaTwoEffective.CuspOrbit :=
  ![gammaTwoCuspInfty, gammaTwoCuspZero, gammaTwoCuspOne]

/-- The three standard representatives exhaust all cusp orbits. -/
theorem gammaTwoCuspOfFin_surjective : Function.Surjective gammaTwoCuspOfFin := by
  intro C
  rcases gammaTwoCuspOrbit_eq_infty_or_zero_or_one C with h | h | h
  · exact ⟨0, by simpa [gammaTwoCuspOfFin] using h.symm⟩
  · exact ⟨1, by simpa [gammaTwoCuspOfFin] using h.symm⟩
  · exact ⟨2, by simpa [gammaTwoCuspOfFin] using h.symm⟩

/-- Since `Γ(2)` has exactly three cusps, the exhaustive standard list is a bijection. -/
theorem gammaTwoCuspOfFin_bijective : Function.Bijective gammaTwoCuspOfFin := by
  apply (Nat.bijective_iff_surjective_and_card gammaTwoCuspOfFin).2
  exact ⟨gammaTwoCuspOfFin_surjective, by
    simp⟩

/-- The cusps represented by `∞` and `0` are distinct. -/
theorem gammaTwoCuspInfty_ne_zero : gammaTwoCuspInfty ≠ gammaTwoCuspZero := by
  intro h
  have hfin : (0 : Fin 3) = 1 := gammaTwoCuspOfFin_bijective.1 (by
    simpa [gammaTwoCuspOfFin] using h)
  norm_num at hfin

/-- The cusps represented by `∞` and `1` are distinct. -/
theorem gammaTwoCuspInfty_ne_one : gammaTwoCuspInfty ≠ gammaTwoCuspOne := by
  intro h
  have hfin : (0 : Fin 3) = 2 := gammaTwoCuspOfFin_bijective.1 (by
    simpa [gammaTwoCuspOfFin] using h)
  norm_num at hfin

/-- The cusps represented by `0` and `1` are distinct. -/
theorem gammaTwoCuspZero_ne_one : gammaTwoCuspZero ≠ gammaTwoCuspOne := by
  intro h
  have hfin : (1 : Fin 3) = 2 := gammaTwoCuspOfFin_bijective.1 (by
    simpa [gammaTwoCuspOfFin] using h)
  norm_num at hfin

/-- The punctured lambda plane as an open complex submanifold. -/
def lambdaPuncturedPlaneOpens : TopologicalSpace.Opens ℂ where
  carrier := {z | z ≠ 0 ∧ z ≠ 1}
  is_open' := isOpen_compl_singleton.inter isOpen_compl_singleton

/-- The natural target of the modular lambda function. -/
abbrev LambdaPuncturedPlane := lambdaPuncturedPlaneOpens

/-- The natural target of the integral coordinate `x = λ / 16`. -/
abbrev ScaledLambdaPuncturedPlane := {z : ℂ // z ≠ 0 ∧ z ≠ 1 / 16}

/-- Division by sixteen identifies the two punctured targets.  Packaging this as an equivalence
keeps every covering-space statement for `λ` and `x = λ / 16` literally interchangeable. -/
def lambdaPuncturedPlaneEquivScaled :
    LambdaPuncturedPlane ≃ ScaledLambdaPuncturedPlane where
  toFun z := by
    refine ⟨z / 16, div_ne_zero z.property.1 (by norm_num), ?_⟩
    intro h
    apply z.property.2
    calc
      (z : ℂ) = 16 * (z / 16) := by ring
      _ = 16 * ((1 : ℂ) / 16) := congrArg (fun w : ℂ ↦ 16 * w) h
      _ = 1 := by norm_num
  invFun z := by
    refine ⟨16 * z, mul_ne_zero (by norm_num) z.property.1, ?_⟩
    intro h
    apply z.property.2
    apply (eq_div_iff (by norm_num : (16 : ℂ) ≠ 0)).2
    simpa [mul_comm] using h
  left_inv z := by
    apply Subtype.ext
    change 16 * ((z : ℂ) / 16) = z
    ring
  right_inv z := by
    apply Subtype.ext
    change (16 * (z : ℂ)) / 16 = z
    ring

/-- The rescaling `λ ↦ λ / 16` is a homeomorphism of the two punctured targets. -/
def lambdaPuncturedPlaneHomeomorphScaled :
    LambdaPuncturedPlane ≃ₜ ScaledLambdaPuncturedPlane where
  toEquiv := lambdaPuncturedPlaneEquivScaled
  continuous_toFun :=
    (continuous_subtypeVal.div continuous_const (fun _ ↦ by norm_num)).subtype_mk _
  continuous_invFun :=
    (continuous_const.mul continuous_subtypeVal).subtype_mk _

/-- The native modular lambda function, with its two omitted values recorded in the codomain. -/
def modularLambdaToPuncturedPlane (τ : ℍ) : LambdaPuncturedPlane :=
  ⟨modularLambda τ, modularLambda_ne_zero τ.im_pos, modularLambda_ne_one τ.im_pos⟩

/-- Native lambda is holomorphic with its punctured codomain, not merely after coercion to `ℂ`. -/
theorem mdifferentiable_modularLambdaToPuncturedPlane :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) modularLambdaToPuncturedPlane := by
  apply ContMDiff.mdifferentiable (n := 1)
  · apply (TauCeti.ContMDiff.subtypeVal_comp_iff lambdaPuncturedPlaneOpens _).mp
    have hcomp : Subtype.val ∘ modularLambdaToPuncturedPlane =
        (fun τ : ℍ ↦ modularLambda τ) := by
      funext τ
      rfl
    rw [hcomp]
    exact mdifferentiable_modularLambda.contMDiff
  · exact one_ne_zero

@[simp]
theorem modularLambdaToPuncturedPlane_coe (τ : ℍ) :
    (modularLambdaToPuncturedPlane τ : ℂ) = modularLambda τ :=
  by simp [modularLambdaToPuncturedPlane]

/-- The normalized integral coordinate `x = λ / 16`, with its omitted values in the codomain. -/
def scaledModularLambdaToPuncturedPlane (τ : ℍ) : ScaledLambdaPuncturedPlane := by
  refine ⟨modularLambda τ / 16, ?_, ?_⟩
  · exact div_ne_zero (modularLambda_ne_zero τ.im_pos) (by norm_num)
  · intro h
    apply modularLambda_ne_one τ.im_pos
    calc
      modularLambda τ = 16 * (modularLambda τ / 16) := by ring
      _ = 16 * ((1 : ℂ) / 16) := congrArg (fun w : ℂ ↦ 16 * w) h
      _ = 1 := by norm_num

@[simp]
theorem scaledModularLambdaToPuncturedPlane_coe (τ : ℍ) :
    (scaledModularLambdaToPuncturedPlane τ : ℂ) = modularLambda τ / 16 :=
  by simp [scaledModularLambdaToPuncturedPlane]

@[simp]
theorem lambdaPuncturedPlaneEquivScaled_apply (τ : ℍ) :
    lambdaPuncturedPlaneEquivScaled (modularLambdaToPuncturedPlane τ) =
      scaledModularLambdaToPuncturedPlane τ :=
  by
    apply Subtype.ext
    simp [lambdaPuncturedPlaneEquivScaled, modularLambdaToPuncturedPlane,
      scaledModularLambdaToPuncturedPlane]

@[simp]
theorem lambdaPuncturedPlaneHomeomorphScaled_apply (τ : ℍ) :
    lambdaPuncturedPlaneHomeomorphScaled (modularLambdaToPuncturedPlane τ) =
      scaledModularLambdaToPuncturedPlane τ :=
  lambdaPuncturedPlaneEquivScaled_apply τ

@[simp]
theorem lambdaPuncturedPlaneEquivScaled_symm_apply (τ : ℍ) :
    lambdaPuncturedPlaneEquivScaled.symm (scaledModularLambdaToPuncturedPlane τ) =
      modularLambdaToPuncturedPlane τ := by
  rw [← lambdaPuncturedPlaneEquivScaled_apply]
  exact lambdaPuncturedPlaneEquivScaled.symm_apply_apply _

/-- Lambda is invariant under the effective image of `Γ(2)`. -/
theorem modularLambdaToPuncturedPlane_smul (g : GammaTwoEffective) (τ : ℍ) :
    modularLambdaToPuncturedPlane (g • τ) = modularLambdaToPuncturedPlane τ := by
  apply Subtype.ext
  obtain ⟨γ, hγ, hγg⟩ := g.property
  simp only [modularLambdaToPuncturedPlane_coe]
  have hact : sl2zToPSL2R γ • τ = g • τ :=
    congrArg (fun k : PSL(2, ℝ) ↦ k • τ) hγg
  rw [← hact]
  rw [UpperHalfPlane.sl2zToPSL2R_smul]
  exact modularLambda_smul hγ τ

/-- The normalized coordinate is invariant under the effective image of `Γ(2)`. -/
theorem scaledModularLambdaToPuncturedPlane_smul (g : GammaTwoEffective) (τ : ℍ) :
    scaledModularLambdaToPuncturedPlane (g • τ) = scaledModularLambdaToPuncturedPlane τ := by
  apply Subtype.ext
  simp only [scaledModularLambdaToPuncturedPlane_coe]
  rw [show modularLambda (g • τ : ℍ) = modularLambda τ by
    simpa using congrArg Subtype.val (modularLambdaToPuncturedPlane_smul g τ)]

/-- Lambda descended to the ordinary effective orbit quotient. -/
def modularLambdaOnGammaTwoQuotient :
    orbitRel.Quotient GammaTwoEffective ℍ → LambdaPuncturedPlane :=
  MulAction.orbitRelQuotientLift modularLambdaToPuncturedPlane
    modularLambdaToPuncturedPlane_smul

@[simp]
theorem modularLambdaOnGammaTwoQuotient_mk (τ : ℍ) :
    modularLambdaOnGammaTwoQuotient (Quotient.mk _ τ) =
      modularLambdaToPuncturedPlane τ :=
  MulAction.orbitRelQuotientLift_mk τ

/-- The complex-valued lambda function on the coarse effective quotient is holomorphic. -/
theorem mdifferentiable_modularLambdaOnGammaTwoQuotient :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun p : orbitRel.Quotient GammaTwoEffective ℍ ↦
        ((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ)) := by
  apply (GammaTwoEffective.mdifferentiable_iff_comp_quotientMk).2
  simpa [Function.comp_def] using mdifferentiable_modularLambda

/-- The normalized coordinate descended to the ordinary effective orbit quotient. -/
def scaledModularLambdaOnGammaTwoQuotient :
    orbitRel.Quotient GammaTwoEffective ℍ → ScaledLambdaPuncturedPlane :=
  MulAction.orbitRelQuotientLift scaledModularLambdaToPuncturedPlane
    scaledModularLambdaToPuncturedPlane_smul

@[simp]
theorem scaledModularLambdaOnGammaTwoQuotient_mk (τ : ℍ) :
    scaledModularLambdaOnGammaTwoQuotient (Quotient.mk _ τ) =
      scaledModularLambdaToPuncturedPlane τ :=
  MulAction.orbitRelQuotientLift_mk τ

/-! ### Extension to the compactified quotient -/

/-- Lambda on the compactified level-two quotient.  The three cusp branches are normalized so
that the representatives `∞`, `0`, `1` map to `0`, `1`, `∞`, respectively.  The subsequent cusp
classification theorem proves that the final branch contains only the cusp of `∞`. -/
def modularLambdaSphere (x : GammaTwoEffective.CompactifiedQuotient) : OnePoint ℂ := by
  classical
  exact match x with
    | .ofQuotient p => ((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ)
    | .ofCusp C =>
        if C = gammaTwoCuspOne then (∞ : OnePoint ℂ)
        else if C = gammaTwoCuspZero then ((1 : ℂ) : OnePoint ℂ)
        else ((0 : ℂ) : OnePoint ℂ)

/-- A complex-valued representative of the normalized reciprocal germ at the pole of lambda.
Its assigned cusp values are immaterial to the punctured meromorphic germ. -/
private def normalizedReciprocalLambdaCompactified :
    GammaTwoEffective.CompactifiedQuotient → ℂ
  | .ofQuotient p =>
      -(((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ)⁻¹) / 16
  | .ofCusp _ => 0

@[simp]
private theorem normalizedReciprocalLambdaCompactified_ofQuotient
    (p : orbitRel.Quotient GammaTwoEffective ℍ) :
    normalizedReciprocalLambdaCompactified
        (_root_.Subgroup.CompactifiedQuotient.ofQuotient p) =
      -(((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ)⁻¹) / 16 :=
  rfl

/-- A complex-valued representative of lambda at its two finite cusps.  Its arbitrary value at
the pole cusp is used only as a representative of the punctured meromorphic germ. -/
private def modularLambdaFiniteCompactified
    (x : GammaTwoEffective.CompactifiedQuotient) : ℂ := by
  classical
  exact match x with
    | .ofQuotient p => ((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ)
    | .ofCusp C => if C = gammaTwoCuspZero then 1 else 0

@[simp]
private theorem modularLambdaFiniteCompactified_ofQuotient
    (p : orbitRel.Quotient GammaTwoEffective ℍ) :
    modularLambdaFiniteCompactified
        (_root_.Subgroup.CompactifiedQuotient.ofQuotient p) =
      ((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ) :=
  rfl

@[simp]
private theorem modularLambdaFiniteCompactified_ofCuspInfty :
    modularLambdaFiniteCompactified
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspInfty) = 0 := by
  simp [modularLambdaFiniteCompactified, gammaTwoCuspInfty_ne_zero]

@[simp]
private theorem modularLambdaFiniteCompactified_ofCuspZero :
    modularLambdaFiniteCompactified
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspZero) = 1 := by
  simp [modularLambdaFiniteCompactified]

@[simp]
theorem modularLambdaSphere_ofQuotient
    (p : orbitRel.Quotient GammaTwoEffective ℍ) :
    modularLambdaSphere (_root_.Subgroup.CompactifiedQuotient.ofQuotient p) =
      ((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ) :=
  by simp [modularLambdaSphere]

theorem modularLambdaSphere_ofQuotient_mk (τ : ℍ) :
    modularLambdaSphere
        (_root_.Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
      ((modularLambda τ : ℂ) : OnePoint ℂ) :=
  by
    rw [modularLambdaSphere_ofQuotient, modularLambdaOnGammaTwoQuotient_mk]
    simp only [modularLambdaToPuncturedPlane_coe]

@[simp]
theorem modularLambdaSphere_ofCuspOne :
    modularLambdaSphere
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne) =
      (∞ : OnePoint ℂ) := by
  simp [modularLambdaSphere]

@[simp]
theorem modularLambdaSphere_ofCuspZero :
    modularLambdaSphere
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspZero) =
      ((1 : ℂ) : OnePoint ℂ) := by
  simp [modularLambdaSphere, gammaTwoCuspZero_ne_one]

@[simp]
theorem modularLambdaSphere_ofCuspInfty :
    modularLambdaSphere
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspInfty) =
      ((0 : ℂ) : OnePoint ℂ) := by
  simp [modularLambdaSphere, gammaTwoCuspInfty_ne_one, gammaTwoCuspInfty_ne_zero]

/-- The cusp represented by `1` is the unique point mapped to infinity. -/
theorem modularLambdaSphere_eq_infty_iff
    (x : GammaTwoEffective.CompactifiedQuotient) :
    modularLambdaSphere x = (∞ : OnePoint ℂ) ↔
      x = _root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne := by
  cases x with
  | ofQuotient p => simp
  | ofCusp C =>
      rcases gammaTwoCuspOrbit_eq_infty_or_zero_or_one C with rfl | rfl | rfl
      · simp [gammaTwoCuspInfty_ne_one]
      · simp [gammaTwoCuspZero_ne_one]
      · simp

/-- The exact integral width-two expansion of `x = λ / 16`. -/
theorem qExpansion_scaledModularLambda :
    UpperHalfPlane.qExpansion 2 (fun τ : ℍ ↦ modularLambda τ / 16) =
      modularLambdaCoordinate.toPowerSeries.map (Int.castRingHom ℂ) :=
  modularLambdaCoordinate_map_eq_qExpansion.symm

/-- The `q₂` coefficient of `x = λ / 16` is one.  Equivalently, lambda begins with `16 q₂`. -/
@[simp]
theorem coeff_one_qExpansion_scaledModularLambda :
    PowerSeries.coeff 1
      (UpperHalfPlane.qExpansion 2 (fun τ : ℍ ↦ modularLambda τ / 16)) = 1 := by
  rw [qExpansion_scaledModularLambda, PowerSeries.coeff_map]
  simp

/-- The normalized lambda coordinate has a simple zero in the native width-two cusp chart. -/
theorem order_qExpansion_scaledModularLambda :
    (UpperHalfPlane.qExpansion 2 (fun τ : ℍ ↦ modularLambda τ / 16)).order = 1 := by
  rw [qExpansion_scaledModularLambda,
    PowerSeries.order_map_of_injective (Int.castRingHom ℂ).injective_int]
  exact modularLambdaCoordinate.order_toPowerSeries

/-- In the analytic width-two cusp coordinate, `λ / 16` has a zero of order exactly one. -/
theorem analyticOrderAt_cuspFunction_scaledModularLambda :
    analyticOrderAt
        (UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16)) 0 = 1 := by
  rw [← TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction
    analyticAt_cuspFunction_modularLambda_div_sixteen]
  exact order_qExpansion_scaledModularLambda

private def scaledLambdaCuspGerm : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16)

private theorem scaledLambdaCuspGerm_zero : scaledLambdaCuspGerm 0 = 0 := by
  apply apply_eq_zero_of_analyticOrderAt_ne_zero
  rw [show analyticOrderAt scaledLambdaCuspGerm 0 = 1 by
    exact analyticOrderAt_cuspFunction_scaledModularLambda]
  norm_num

private def modularLambdaSphereCuspInftyGerm : ℂ → ℂ :=
  fun q ↦ 16 * scaledLambdaCuspGerm q

private def modularLambdaSphereCuspZeroGerm : ℂ → ℂ :=
  fun q ↦ 1 - 16 * scaledLambdaCuspGerm q

private theorem analyticAt_modularLambdaSphereCuspInftyGerm :
    AnalyticAt ℂ modularLambdaSphereCuspInftyGerm 0 := by
  unfold modularLambdaSphereCuspInftyGerm
  exact analyticAt_const.mul analyticAt_cuspFunction_modularLambda_div_sixteen

private theorem analyticAt_modularLambdaSphereCuspZeroGerm :
    AnalyticAt ℂ modularLambdaSphereCuspZeroGerm 0 := by
  unfold modularLambdaSphereCuspZeroGerm
  exact analyticAt_const.sub
    (analyticAt_const.mul analyticAt_cuspFunction_modularLambda_div_sixteen)

private theorem cuspExtension_modularLambda_at_infty_eventuallyEq :
    TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumInfty
        (fun τ : ℍ ↦ modularLambda τ) =ᶠ[nhdsWithin (0 : ℂ) {0}ᶜ]
      modularLambdaSphereCuspInftyGerm := by
  rw [cuspExtension_gammaTwoCuspDatumInfty]
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  unfold modularLambdaSphereCuspInftyGerm scaledLambdaCuspGerm
  rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0,
    UpperHalfPlane.cuspFunction_of_ne_zero hq0]
  ring

private theorem cuspExtension_modularLambda_at_zero_eventuallyEq :
    TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumZero
        (fun τ : ℍ ↦ modularLambda τ) =ᶠ[nhdsWithin (0 : ℂ) {0}ᶜ]
      modularLambdaSphereCuspZeroGerm := by
  rw [cuspExtension_gammaTwoCuspDatumZero]
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0]
  unfold modularLambdaSphereCuspZeroGerm scaledLambdaCuspGerm
  rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0, sl2zToPSL2R_smul,
    ModularGroup.coe_S_smul, modularLambda_neg_one_div (UpperHalfPlane.im_pos _)]
  ring

/-- The analytic germ used in the inverse sphere chart at the cusp `1`.  The transformation
law gives `-1 / (16 λ(T S τ)) = F / (1 - 16 F)`, where `F` is the normalized lambda germ at
`∞`. -/
def normalizedReciprocalLambdaCuspGerm : ℂ → ℂ :=
  fun q ↦ scaledLambdaCuspGerm q / (1 - 16 * scaledLambdaCuspGerm q)

/-- The normalized reciprocal lambda germ at the cusp `1` is analytic. -/
theorem analyticAt_normalizedReciprocalLambdaCuspGerm :
    AnalyticAt ℂ normalizedReciprocalLambdaCuspGerm 0 := by
  have hF : AnalyticAt ℂ scaledLambdaCuspGerm 0 :=
    analyticAt_cuspFunction_modularLambda_div_sixteen
  have hden : AnalyticAt ℂ (fun q ↦ 1 - 16 * scaledLambdaCuspGerm q) 0 := by
    exact analyticAt_const.sub (analyticAt_const.mul hF)
  apply hF.div hden
  simp [scaledLambdaCuspGerm_zero]

/-- The reciprocal coordinate at the cusp `1` also has a simple zero. -/
theorem analyticOrderAt_normalizedReciprocalLambdaCuspGerm :
    analyticOrderAt normalizedReciprocalLambdaCuspGerm 0 = 1 := by
  let den : ℂ → ℂ := fun q ↦ 1 - 16 * scaledLambdaCuspGerm q
  have hF : AnalyticAt ℂ scaledLambdaCuspGerm 0 :=
    analyticAt_cuspFunction_modularLambda_div_sixteen
  have hden : AnalyticAt ℂ den 0 := by
    dsimp only [den]
    exact analyticAt_const.sub (analyticAt_const.mul hF)
  have hden0 : den 0 ≠ 0 := by
    simp [den, scaledLambdaCuspGerm_zero]
  unfold normalizedReciprocalLambdaCuspGerm
  have hfun : (fun q ↦ scaledLambdaCuspGerm q / (1 - 16 * scaledLambdaCuspGerm q)) =
      scaledLambdaCuspGerm * den⁻¹ := by
    funext q
    simp only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply, den]
  rw [hfun, analyticOrderAt_mul hF (hden.inv hden0),
    (hden.inv hden0).analyticOrderAt_eq_zero.mpr (inv_ne_zero hden0), add_zero]
  exact analyticOrderAt_cuspFunction_scaledModularLambda

/-- In the cusp chart at `1`, the normalized reciprocal of lambda is represented by the
analytic germ `F / (1 - 16 F)` on the punctured disc. -/
theorem cuspExtension_neg_inv_modularLambda_div_sixteen_at_one_eventuallyEq :
    TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumOne
        (fun τ : ℍ ↦ -((modularLambda τ)⁻¹) / 16) =ᶠ[nhdsWithin (0 : ℂ) {0}ᶜ]
      normalizedReciprocalLambdaCuspGerm := by
  rw [cuspExtension_gammaTwoCuspDatumOne
    (fun τ : ℍ ↦ -((modularLambda τ)⁻¹) / 16)]
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0,
    neg_inv_modularLambda_TS_div_sixteen]
  unfold normalizedReciprocalLambdaCuspGerm scaledLambdaCuspGerm
  rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0]
  ring

/-- The actual inverse-chart germ of the sphere-valued lambda map at the cusp `1`. -/
private def modularLambdaSphereCuspOneGerm : ℂ → ℂ :=
  fun q ↦ -16 * normalizedReciprocalLambdaCuspGerm q

private theorem analyticAt_modularLambdaSphereCuspOneGerm :
    AnalyticAt ℂ modularLambdaSphereCuspOneGerm 0 := by
  unfold modularLambdaSphereCuspOneGerm
  exact analyticAt_const.mul analyticAt_normalizedReciprocalLambdaCuspGerm

/-- The inverse-chart germ of the sphere-valued lambda map has multiplicity one at `1`. -/
private theorem analyticOrderAt_modularLambdaSphereCuspOneGerm :
    analyticOrderAt modularLambdaSphereCuspOneGerm 0 = 1 := by
  change analyticOrderAt
      ((fun _ : ℂ ↦ (-16 : ℂ)) * normalizedReciprocalLambdaCuspGerm) 0 = 1
  rw [analyticOrderAt_const_mul analyticAt_normalizedReciprocalLambdaCuspGerm]
  norm_num
  exact analyticOrderAt_normalizedReciprocalLambdaCuspGerm

private theorem modularLambdaSphere_comp_cuspInftyChart_symm_eventuallyEq :
    modularLambdaSphere ∘
        (_root_.Subgroup.CompactifiedQuotient.cuspChart gammaTwoCuspDatumInfty le_rfl).symm
      =ᶠ[𝓝 0] ((↑) : ℂ → OnePoint ℂ) ∘ modularLambdaSphereCuspInftyGerm := by
  have hF := _root_.Subgroup.CompactifiedQuotient.comp_cuspChart_symm_eventuallyEq
    gammaTwoCuspDatumInfty le_rfl (F := modularLambdaFiniteCompactified)
    (f := fun τ : ℍ ↦ modularLambda τ) (fun τ ↦ by simp)
  have hFG := hF.trans cuspExtension_modularLambda_at_infty_eventuallyEq
  simp only [Filter.EventuallyEq]
  rw [← nhdsWithin_univ, ← compl_union_self {(0 : ℂ)}, nhdsWithin_union,
    eventually_sup, nhdsWithin_singleton, eventually_pure]
  constructor
  · filter_upwards [hFG, self_mem_nhdsWithin] with q hq hq0
    have hqne : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
    rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero
        gammaTwoCuspDatumInfty le_rfl hqne,
      modularLambdaSphere_ofQuotient, Function.comp_apply]
    rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero
        gammaTwoCuspDatumInfty le_rfl hqne,
      modularLambdaFiniteCompactified_ofQuotient] at hq
    exact congrArg ((↑) : ℂ → OnePoint ℂ) hq
  · rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_zero,
      Function.comp_apply]
    simpa [gammaTwoCuspInfty, modularLambdaSphereCuspInftyGerm,
      scaledLambdaCuspGerm_zero] using modularLambdaSphere_ofCuspInfty

private theorem modularLambdaSphere_comp_cuspZeroChart_symm_eventuallyEq :
    modularLambdaSphere ∘
        (_root_.Subgroup.CompactifiedQuotient.cuspChart gammaTwoCuspDatumZero le_rfl).symm
      =ᶠ[𝓝 0] ((↑) : ℂ → OnePoint ℂ) ∘ modularLambdaSphereCuspZeroGerm := by
  have hF := _root_.Subgroup.CompactifiedQuotient.comp_cuspChart_symm_eventuallyEq
    gammaTwoCuspDatumZero le_rfl (F := modularLambdaFiniteCompactified)
    (f := fun τ : ℍ ↦ modularLambda τ) (fun τ ↦ by simp)
  have hFG := hF.trans cuspExtension_modularLambda_at_zero_eventuallyEq
  simp only [Filter.EventuallyEq]
  rw [← nhdsWithin_univ, ← compl_union_self {(0 : ℂ)}, nhdsWithin_union,
    eventually_sup, nhdsWithin_singleton, eventually_pure]
  constructor
  · filter_upwards [hFG, self_mem_nhdsWithin] with q hq hq0
    have hqne : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
    rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero
        gammaTwoCuspDatumZero le_rfl hqne,
      modularLambdaSphere_ofQuotient, Function.comp_apply]
    rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero
        gammaTwoCuspDatumZero le_rfl hqne,
      modularLambdaFiniteCompactified_ofQuotient] at hq
    exact congrArg ((↑) : ℂ → OnePoint ℂ) hq
  · rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_zero,
      Function.comp_apply]
    simpa [gammaTwoCuspZero, modularLambdaSphereCuspZeroGerm,
      scaledLambdaCuspGerm_zero] using modularLambdaSphere_ofCuspZero

private theorem modularLambdaSphere_comp_cuspOneChart_symm_eventuallyEq :
    modularLambdaSphere ∘
        (_root_.Subgroup.CompactifiedQuotient.cuspChart gammaTwoCuspDatumOne le_rfl).symm
      =ᶠ[𝓝 0] OnePoint.invChart.symm ∘ modularLambdaSphereCuspOneGerm := by
  have hF := _root_.Subgroup.CompactifiedQuotient.comp_cuspChart_symm_eventuallyEq
    gammaTwoCuspDatumOne le_rfl
    (F := normalizedReciprocalLambdaCompactified)
    (f := fun τ : ℍ ↦ -((modularLambda τ)⁻¹) / 16) (fun τ ↦ by simp)
  have hFG := hF.trans
    cuspExtension_neg_inv_modularLambda_div_sixteen_at_one_eventuallyEq
  simp only [Filter.EventuallyEq]
  rw [← nhdsWithin_univ, ← compl_union_self {(0 : ℂ)}, nhdsWithin_union,
    eventually_sup, nhdsWithin_singleton, eventually_pure]
  constructor
  · filter_upwards [hFG, self_mem_nhdsWithin] with q hq hq0
    have hqne : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
    rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero
        gammaTwoCuspDatumOne le_rfl hqne,
      modularLambdaSphere_ofQuotient, Function.comp_apply]
    rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero
        gammaTwoCuspDatumOne le_rfl hqne,
      normalizedReciprocalLambdaCompactified_ofQuotient] at hq
    let w := modularLambdaOnGammaTwoQuotient
      (Quotient.mk (orbitRel GammaTwoEffective ℍ)
        (gammaTwoCuspDatumOne.scaling⁻¹ •
          UpperHalfPlane.ofComplex (Function.Periodic.invQParam gammaTwoCuspDatumOne.width q)))
    have hw : (w : ℂ) ≠ 0 := w.property.1
    have hgerm : modularLambdaSphereCuspOneGerm q = (w : ℂ)⁻¹ := by
      unfold modularLambdaSphereCuspOneGerm
      rw [← hq]
      ring
    have hgerm0 : modularLambdaSphereCuspOneGerm q ≠ 0 := by
      rw [hgerm]
      exact inv_ne_zero hw
    rw [OnePoint.invChart_symm_of_ne_zero hgerm0, hgerm]
    rw [show modularLambdaOnGammaTwoQuotient
      (Quotient.mk (orbitRel GammaTwoEffective ℍ)
        (gammaTwoCuspDatumOne.scaling⁻¹ •
          UpperHalfPlane.ofComplex
            (Function.Periodic.invQParam gammaTwoCuspDatumOne.width q))) = w by rfl]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (inv_inv (w : ℂ)).symm
  · rw [Function.comp_apply,
      _root_.Subgroup.CompactifiedQuotient.cuspChart_symm_zero,
      Function.comp_apply]
    simpa [gammaTwoCuspOne, modularLambdaSphereCuspOneGerm,
      normalizedReciprocalLambdaCuspGerm, scaledLambdaCuspGerm_zero] using
      modularLambdaSphere_ofCuspOne

private theorem mdifferentiableAt_modularLambdaSphere_ofCuspInfty :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphere
      (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspInfty) := by
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphere
    (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspDatumInfty.cuspOrbit)
  rw [← mdifferentiableWithinAt_univ,
    mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas
        (_root_.Subgroup.CompactifiedQuotient.cuspChart_mem_atlas
          gammaTwoCuspDatumInfty le_rfl))
      (_root_.Subgroup.CompactifiedQuotient.ofCusp_mem_cuspChart_source
        gammaTwoCuspDatumInfty le_rfl)]
  simp only [mfld_simps, _root_.Subgroup.CompactifiedQuotient.cuspChart_ofCusp,
    mdifferentiableWithinAt_univ]
  have hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphereCuspInftyGerm 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr
      analyticAt_modularLambdaSphereCuspInftyGerm.differentiableAt
  exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr hg).congr_of_eventuallyEq
    modularLambdaSphere_comp_cuspInftyChart_symm_eventuallyEq

private theorem mdifferentiableAt_modularLambdaSphere_ofCuspZero :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphere
      (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspZero) := by
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphere
    (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspDatumZero.cuspOrbit)
  rw [← mdifferentiableWithinAt_univ,
    mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas
        (_root_.Subgroup.CompactifiedQuotient.cuspChart_mem_atlas
          gammaTwoCuspDatumZero le_rfl))
      (_root_.Subgroup.CompactifiedQuotient.ofCusp_mem_cuspChart_source
        gammaTwoCuspDatumZero le_rfl)]
  simp only [mfld_simps, _root_.Subgroup.CompactifiedQuotient.cuspChart_ofCusp,
    mdifferentiableWithinAt_univ]
  have hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphereCuspZeroGerm 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr
      analyticAt_modularLambdaSphereCuspZeroGerm.differentiableAt
  exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr hg).congr_of_eventuallyEq
    modularLambdaSphere_comp_cuspZeroChart_symm_eventuallyEq

private theorem mdifferentiableAt_modularLambdaSphere_ofCuspOne :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphere
      (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne) := by
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphere
    (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspDatumOne.cuspOrbit)
  rw [← mdifferentiableWithinAt_univ,
    mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas
        (_root_.Subgroup.CompactifiedQuotient.cuspChart_mem_atlas
          gammaTwoCuspDatumOne le_rfl))
      (_root_.Subgroup.CompactifiedQuotient.ofCusp_mem_cuspChart_source
        gammaTwoCuspDatumOne le_rfl)]
  simp only [mfld_simps, _root_.Subgroup.CompactifiedQuotient.cuspChart_ofCusp,
    mdifferentiableWithinAt_univ]
  have hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphereCuspOneGerm 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr
      analyticAt_modularLambdaSphereCuspOneGerm.differentiableAt
  exact ((mdifferentiableAt_atlas_symm
    (OnePoint.mem_atlas_iff.mpr (Or.inr rfl)) (by simp)).comp 0 hg).congr_of_eventuallyEq
      modularLambdaSphere_comp_cuspOneChart_symm_eventuallyEq

/-- The compactified modular lambda map is holomorphic at every interior point and all three
cusps. -/
theorem mdifferentiable_modularLambdaSphere :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) modularLambdaSphere := by
  intro x
  cases x with
  | ofQuotient p =>
      apply _root_.Subgroup.CompactifiedQuotient.mdifferentiableAt_comp_ofQuotient_iff.mp
      apply (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
        (mdifferentiable_modularLambdaOnGammaTwoQuotient p)).congr_of_eventuallyEq
      filter_upwards with q
      simp only [Function.comp_apply, modularLambdaSphere_ofQuotient]
  | ofCusp C =>
      rcases gammaTwoCuspOrbit_eq_infty_or_zero_or_one C with rfl | rfl | rfl
      · exact mdifferentiableAt_modularLambdaSphere_ofCuspInfty
      · exact mdifferentiableAt_modularLambdaSphere_ofCuspZero
      · exact mdifferentiableAt_modularLambdaSphere_ofCuspOne

/-- The unique pole cusp has local multiplicity one in the sphere-valued map. -/
@[simp]
theorem localMultiplicity_modularLambdaSphere_ofCuspOne :
    localMultiplicity modularLambdaSphere
      (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne) = 1 := by
  change localMultiplicity modularLambdaSphere
    (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspDatumOne.cuspOrbit) = 1
  rw [localMultiplicity_eq_analyticOrderNatAt
    (IsManifold.subset_maximalAtlas
      (_root_.Subgroup.CompactifiedQuotient.cuspChart_mem_atlas
        gammaTwoCuspDatumOne le_rfl))
    (IsManifold.subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inr rfl)))
    (_root_.Subgroup.CompactifiedQuotient.ofCusp_mem_cuspChart_source
      gammaTwoCuspDatumOne le_rfl) (by
        change modularLambdaSphere
          (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne) ∈
            OnePoint.invChart.source
        simp)
    (.of_forall mdifferentiable_modularLambdaSphere),
    _root_.Subgroup.CompactifiedQuotient.cuspChart_ofCusp]
  have heq : (fun q ↦ OnePoint.invChart
      (modularLambdaSphere
        ((_root_.Subgroup.CompactifiedQuotient.cuspChart
          gammaTwoCuspDatumOne le_rfl).symm q)) -
      OnePoint.invChart
        (modularLambdaSphere
          (_root_.Subgroup.CompactifiedQuotient.ofCusp
            gammaTwoCuspDatumOne.cuspOrbit))) =ᶠ[𝓝 0]
      modularLambdaSphereCuspOneGerm := by
    have hcusp : modularLambdaSphere
        (_root_.Subgroup.CompactifiedQuotient.ofCusp
          gammaTwoCuspDatumOne.cuspOrbit) = (∞ : OnePoint ℂ) := by
      change modularLambdaSphere
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne) =
          (∞ : OnePoint ℂ)
      exact modularLambdaSphere_ofCuspOne
    filter_upwards [modularLambdaSphere_comp_cuspOneChart_symm_eventuallyEq] with q hq
    simp only [Function.comp_apply] at hq
    rw [hq, hcusp]
    simp
  rw [TauCeti.analyticOrderNatAt_congr heq, analyticOrderNatAt,
    analyticOrderAt_modularLambdaSphereCuspOneGerm]
  simp

/-- The compactified lambda map, bundled as a finite holomorphic map of compact Riemann
surfaces. -/
def modularLambdaFiniteHolomorphicMap :
    FiniteHolomorphicMap GammaTwoEffective.CompactifiedQuotient (OnePoint ℂ) :=
  FiniteHolomorphicMap.ofMDifferentiable mdifferentiable_modularLambdaSphere
    ⟨_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspInfty,
      _root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne, by simp⟩

@[simp]
theorem coe_modularLambdaFiniteHolomorphicMap :
    ⇑modularLambdaFiniteHolomorphicMap = modularLambdaSphere := by
  simp [modularLambdaFiniteHolomorphicMap]

/-- The compactified modular lambda map has degree one. -/
@[simp]
theorem degree_modularLambdaSphere : degree modularLambdaSphere = 1 := by
  have hfiber : modularLambdaFiniteHolomorphicMap ⁻¹' {(∞ : OnePoint ℂ)} =
      {_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne} := by
    ext x
    simp [modularLambdaSphere_eq_infty_iff]
  rw [← coe_modularLambdaFiniteHolomorphicMap,
    degree_eq_localMultiplicity_of_preimage_eq_singleton
      modularLambdaFiniteHolomorphicMap hfiber]
  simp

/-- Modular lambda identifies the compactified effective level-two quotient with the Riemann
sphere. -/
def modularLambdaBiholomorph :
    GammaTwoEffective.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
  biholomorphOfDegreeEqOne modularLambdaFiniteHolomorphicMap (by simp)

@[simp]
theorem coe_modularLambdaBiholomorph :
    ⇑modularLambdaBiholomorph = modularLambdaSphere := by
  simp [modularLambdaBiholomorph]

@[simp]
theorem modularLambdaBiholomorph_ofQuotient
    (p : orbitRel.Quotient GammaTwoEffective ℍ) :
    modularLambdaBiholomorph (_root_.Subgroup.CompactifiedQuotient.ofQuotient p) =
      ((modularLambdaOnGammaTwoQuotient p : LambdaPuncturedPlane) : ℂ) := by
  simp

@[simp]
theorem modularLambdaBiholomorph_ofCuspInfty :
    modularLambdaBiholomorph
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspInfty) =
      ((0 : ℂ) : OnePoint ℂ) := by
  simp

@[simp]
theorem modularLambdaBiholomorph_ofCuspZero :
    modularLambdaBiholomorph
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspZero) =
      ((1 : ℂ) : OnePoint ℂ) := by
  simp

@[simp]
theorem modularLambdaBiholomorph_ofCuspOne :
    modularLambdaBiholomorph
        (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne) =
      (∞ : OnePoint ℂ) := by
  simp

/-- Lambda is a bijection from the effective coarse level-two quotient to the twice-punctured
plane. -/
theorem modularLambdaOnGammaTwoQuotient_bijective :
    Function.Bijective modularLambdaOnGammaTwoQuotient := by
  refine ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
  · have h : modularLambdaBiholomorph
        (_root_.Subgroup.CompactifiedQuotient.ofQuotient p) =
      modularLambdaBiholomorph
        (_root_.Subgroup.CompactifiedQuotient.ofQuotient q) := by
      simp [hpq]
    exact _root_.Subgroup.CompactifiedQuotient.ofQuotient.inj
      (modularLambdaBiholomorph.injective h)
  · obtain ⟨x, hx⟩ := modularLambdaBiholomorph.surjective
      (((z : LambdaPuncturedPlane) : ℂ) : OnePoint ℂ)
    cases x with
    | ofQuotient p =>
        refine ⟨p, Subtype.ext ?_⟩
        change (⇑modularLambdaBiholomorph)
          (_root_.Subgroup.CompactifiedQuotient.ofQuotient p) = _ at hx
        rw [coe_modularLambdaBiholomorph, modularLambdaSphere_ofQuotient] at hx
        exact OnePoint.coe_injective hx
    | ofCusp C =>
        rcases gammaTwoCuspOrbit_eq_infty_or_zero_or_one C with rfl | rfl | rfl
        · have hz : (0 : ℂ) = z := by
            change (⇑modularLambdaBiholomorph)
              (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspInfty) = _ at hx
            rw [coe_modularLambdaBiholomorph, modularLambdaSphere_ofCuspInfty] at hx
            exact OnePoint.coe_injective hx
          exact (z.property.1 hz.symm).elim
        · have hz : (1 : ℂ) = z := by
            change (⇑modularLambdaBiholomorph)
              (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspZero) = _ at hx
            rw [coe_modularLambdaBiholomorph, modularLambdaSphere_ofCuspZero] at hx
            exact OnePoint.coe_injective hx
          exact (z.property.2 hz.symm).elim
        · simp at hx

private theorem isHomeomorph_modularLambdaOnGammaTwoQuotient :
    IsHomeomorph modularLambdaOnGammaTwoQuotient := by
  let z₀ : LambdaPuncturedPlane := ⟨1 / 2, by
    change (1 / 2 : ℂ) ≠ 0 ∧ (1 / 2 : ℂ) ≠ 1
    norm_num⟩
  let z₁ : LambdaPuncturedPlane := ⟨1 / 3, by
    change (1 / 3 : ℂ) ≠ 0 ∧ (1 / 3 : ℂ) ≠ 1
    norm_num⟩
  let e : orbitRel.Quotient GammaTwoEffective ℍ ≃ LambdaPuncturedPlane :=
    Equiv.ofBijective modularLambdaOnGammaTwoQuotient
      modularLambdaOnGammaTwoQuotient_bijective
  have he : ⇑e = modularLambdaOnGammaTwoQuotient := rfl
  have hz : z₀ ≠ z₁ := by
    intro h
    have := congrArg Subtype.val h
    norm_num [z₀, z₁] at this
  have hne : modularLambdaOnGammaTwoQuotient (e.symm z₀) ≠
      modularLambdaOnGammaTwoQuotient (e.symm z₁) := by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
    exact hz
  let g : orbitRel.Quotient GammaTwoEffective ℍ → ℂ :=
    fun p ↦ modularLambdaOnGammaTwoQuotient p
  have hneC : g (e.symm z₀) ≠ g (e.symm z₁) := by
    intro h
    exact hne (Subtype.ext h)
  have hnot : ∀ p, ¬ EventuallyConst g (𝓝 p) :=
    not_eventuallyConst_of_ne mdifferentiable_modularLambdaOnGammaTwoQuotient hneC
  have hopenC : IsOpenMap g := isOpenMap_of_forall_not_eventuallyConst
    mdifferentiable_modularLambdaOnGammaTwoQuotient hnot
  have hcont : Continuous modularLambdaOnGammaTwoQuotient :=
    mdifferentiable_modularLambdaOnGammaTwoQuotient.continuous.subtype_mk _
  have hopen : IsOpenMap modularLambdaOnGammaTwoQuotient := by
    intro U hU
    have hUg : IsOpen (g '' U) := hopenC U hU
    have hpre : IsOpen (((↑) : LambdaPuncturedPlane → ℂ) ⁻¹' (g '' U)) :=
      hUg.preimage continuous_subtypeVal
    convert hpre using 1
    ext z
    constructor
    · rintro ⟨x, hxU, hx⟩
      exact ⟨x, hxU, congrArg Subtype.val hx⟩
    · rintro ⟨x, hxU, hx⟩
      exact ⟨x, hxU, Subtype.ext hx⟩
  exact ⟨hcont, hopen, modularLambdaOnGammaTwoQuotient_bijective.1,
    modularLambdaOnGammaTwoQuotient_bijective.2⟩

/-- The descended lambda map is a homeomorphism from the effective orbit quotient onto the
twice-punctured plane. -/
noncomputable def modularLambdaQuotientHomeomorph :
    orbitRel.Quotient GammaTwoEffective ℍ ≃ₜ LambdaPuncturedPlane :=
  isHomeomorph_modularLambdaOnGammaTwoQuotient.homeomorph
    modularLambdaOnGammaTwoQuotient

@[simp]
theorem modularLambdaQuotientHomeomorph_apply
    (p : orbitRel.Quotient GammaTwoEffective ℍ) :
    modularLambdaQuotientHomeomorph p = modularLambdaOnGammaTwoQuotient p :=
  by simp [modularLambdaQuotientHomeomorph]

/-- The native modular lambda function is onto the twice-punctured plane. -/
theorem modularLambdaToPuncturedPlane_surjective :
    Function.Surjective modularLambdaToPuncturedPlane := by
  intro z
  obtain ⟨p, hp⟩ := modularLambdaOnGammaTwoQuotient_bijective.2 z
  induction p using Quotient.inductionOn with
  | h τ => exact ⟨τ, by rwa [modularLambdaOnGammaTwoQuotient_mk] at hp⟩

/-- Two upper-half-plane points have the same lambda value exactly when they differ by an
element of the effective level-two modular group. -/
theorem modularLambda_eq_iff_gammaTwoEffective_orbit {τ υ : ℍ} :
    modularLambda τ = modularLambda υ ↔ ∃ g : GammaTwoEffective, g • τ = υ := by
  have hsub : modularLambdaToPuncturedPlane τ = modularLambdaToPuncturedPlane υ ↔
      modularLambda τ = modularLambda υ := Subtype.ext_iff
  rw [← hsub, ← modularLambdaOnGammaTwoQuotient_mk,
    ← modularLambdaOnGammaTwoQuotient_mk,
    modularLambdaOnGammaTwoQuotient_bijective.1.eq_iff, Quotient.eq,
    orbitRel_apply, mem_orbit_iff]
  exact ⟨fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
    fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩⟩

/-- Native lambda is the quotient covering for the free effective `Γ(2)` action. -/
theorem isQuotientCoveringMap_modularLambdaToPuncturedPlane :
    IsQuotientCoveringMap modularLambdaToPuncturedPlane GammaTwoEffective := by
  have hq : IsQuotientCoveringMap
      (Quotient.mk (orbitRel GammaTwoEffective ℍ)) GammaTwoEffective :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hfun : modularLambdaToPuncturedPlane =
      modularLambdaQuotientHomeomorph ∘
        Quotient.mk (orbitRel GammaTwoEffective ℍ) := by
    funext τ
    rw [Function.comp_apply, modularLambdaQuotientHomeomorph_apply,
      modularLambdaOnGammaTwoQuotient_mk]
  rw [hfun]
  exact hq.homeomorph_comp modularLambdaQuotientHomeomorph

/-- In particular, native lambda is a topological covering map. -/
theorem isCoveringMap_modularLambdaToPuncturedPlane :
    IsCoveringMap modularLambdaToPuncturedPlane :=
  isQuotientCoveringMap_modularLambdaToPuncturedPlane.isCoveringMap

/-- The complex derivative of native modular lambda never vanishes on the upper half-plane. -/
theorem deriv_modularLambda_ne_zero (τ : ℍ) : deriv modularLambda τ ≠ 0 := by
  let hloc := isCoveringMap_modularLambdaToPuncturedPlane.isLocalHomeomorph
  let s := hloc.localInverseAt τ
  let U : Set ℍ := s.target
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  have hU : IsOpen U := s.open_target
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hτU : τ ∈ U := hloc.self_mem_localInverseAt_target
  have hτV : (τ : ℂ) ∈ V := ⟨τ, hτU, rfl⟩
  have hinjU : Set.InjOn modularLambdaToPuncturedPlane U :=
    hloc.injOn_localInverseAt_target
  have hinjV : Set.InjOn modularLambda V := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    have heq : modularLambdaToPuncturedPlane z = modularLambdaToPuncturedPlane w :=
      Subtype.ext hzw
    exact congrArg (fun u : ℍ ↦ (u : ℂ)) (hinjU hz hw heq)
  have hdiff : DifferentiableOn ℂ modularLambda V := by
    rintro _ ⟨z, -, rfl⟩
    exact (differentiableAt_modularLambda z.im_pos).differentiableWithinAt
  exact TauCeti.deriv_ne_zero_of_injOn hdiff hV hinjV hτV

/-- The native holomorphic lambda map is a universal cover: its source is the simply connected
upper half-plane and its deck action is the effective group `Γ(2)/{±I}`. -/
theorem modularLambda_universalCovering :
    IsCoveringMap modularLambdaToPuncturedPlane ∧ SimplyConnectedSpace ℍ :=
  ⟨isCoveringMap_modularLambdaToPuncturedPlane, inferInstance⟩

/-- The deck group attached to a finite-index subgroup is its normalizer quotient inside the
effective level-two group. -/
abbrev gammaTwoFiniteCoverDeckGroup {Δ : Subgroup PSL(2, ℝ)}
    (_h : Δ ≤ GammaTwoEffective) :=
  (Δ.subgroupOf GammaTwoEffective).normalizerQuotient

/-- The ordinary complex-valued modular lambda function is surjective onto exactly the
complement of `0` and `1`. -/
theorem modularLambda_surjective_onto_punctured :
    Set.SurjOn modularLambda Set.univ ({0, 1}ᶜ : Set ℂ) := by
  intro z hz
  have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa [Set.mem_compl_iff] using hz
  obtain ⟨τ, hτ⟩ := modularLambdaToPuncturedPlane_surjective
    (⟨z, hz'⟩ : LambdaPuncturedPlane)
  exact ⟨τ, Set.mem_univ τ, congrArg Subtype.val hτ⟩

end TauCeti.ModularForm
