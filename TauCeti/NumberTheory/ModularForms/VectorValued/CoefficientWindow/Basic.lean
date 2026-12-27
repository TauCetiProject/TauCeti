/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative.ValueSpan

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Complex.QuasiPeriodic.Fourier
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Finite coefficient windows for weak vector-valued modular forms

We bundle holomorphic weak vector-valued forms with a normally convergent shifted cusp
expansion. The cusp data choose a basis that diagonalizes translation with unit-modulus
eigenvalues, expressed by real shifts in `[0, 1)`. We prove uniqueness of the coefficients,
construct scalar coordinates on the span of the form's values, and define the finite
coefficient window and its linear map. The Wronskian bound using these coordinates is based
on the argument of Gannon and Mason cited in the accompanying Sturm module.
-/

public section

open Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups
namespace TauCeti

noncomputable section
/-- Diagonal cusp coordinates, normalized shifts, and component lower cutoffs. -/
structure NormalizedCuspData (d : ℕ) where
  /-- The complex representation of the full modular group. -/
  ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)
  /-- The fixed invertible cusp basis. -/
  cuspBasis : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)
  /-- The normalized real shift of each component. -/
  shift : Fin d → ℝ
  shift_nonneg : ∀ i, 0 ≤ shift i
  shift_lt_one : ∀ i, shift i < 1
  /-- The first integer exponent allowed in each component. -/
  lower : Fin d → ℤ
  /-- Translation is diagonal in the chosen basis with eigenvalue `exp (2π i rᵢ)`. -/
  translation_eigen : ∀ v i,
    cuspBasis (ρ T v) i =
      Complex.exp (2 * Real.pi * Complex.I * shift i) * cuspBasis v i
namespace NormalizedCuspData

variable {d : ℕ} (D : NormalizedCuspData d)
/-- The real exponent represented by the integer index `n` in component `i`. -/
def exponent (i : Fin d) (n : ℤ) : ℝ := n + D.shift i
theorem exponent_def (i : Fin d) (n : ℤ) : D.exponent i n = n + D.shift i := by rfl

/-- The first exponent in component `i` on the shifted integer lattice that is strictly above
the real cutoff `C`. -/
private def exponentSuccessor (C : ℝ) (i : Fin d) : ℝ :=
  (⌊C - D.shift i⌋ + 1 : ℤ) + D.shift i
private theorem lt_exponentSuccessor (C : ℝ) (i : Fin d) : C < D.exponentSuccessor C i := by
  have h := Int.lt_floor_add_one (C - D.shift i)
  simp only [exponentSuccessor]
  push_cast
  linarith
/-- Every shifted integral exponent strictly above `C` is at least the lattice successor. -/
private theorem exponentSuccessor_le_of_lt_exponent (C : ℝ) (i : Fin d) (n : ℤ)
    (h : C < D.exponent i n) : D.exponentSuccessor C i ≤ D.exponent i n := by
  have h' : C - D.shift i < (n : ℝ) := by
    exact sub_lt_iff_lt_add.mpr (by simpa only [exponent_def] using h)
  have hfloor : ⌊C - D.shift i⌋ < n := Int.floor_lt.mpr h'
  have hle : ⌊C - D.shift i⌋ + 1 ≤ n := by omega
  have hleR : ((⌊C - D.shift i⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hle
  simpa only [exponentSuccessor, exponent_def] using
    add_le_add_left hleR (D.shift i)

/-- A strict bound on shifted integer exponents admits a uniform increase that is still
strictly below every exponent above the original bound. -/
theorem exists_uniform_strict_exponent_cutoff (C : ℝ) :
    ∃ C' : ℝ, C < C' ∧ ∀ i n, C < D.exponent i n → C' < D.exponent i n := by
  classical
  let S := insert (C + 1) (Finset.univ.image (D.exponentSuccessor C))
  have hS : S.Nonempty := ⟨C + 1, Finset.mem_insert_self _ _⟩
  let M := S.min' hS
  have hCM : C < M := by
    have hMmem : M ∈ S := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hMmem with heq | hmem
    · rw [heq]
      linarith
    · rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
      rw [← hi]
      exact D.lt_exponentSuccessor C i
  refine ⟨(C + M) / 2, by linarith, fun i n hin ↦ ?_⟩
  have hMi : M ≤ D.exponentSuccessor C i :=
    Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hisucc := D.exponentSuccessor_le_of_lt_exponent C i n hin
  linarith

/-- The upper integer cutoff in component `i` is `⌊(k + d - 1)/12 - rᵢ⌋`, where `rᵢ` is
the normalized shift. Thus `n ≤ upper k i` holds exactly when `n + rᵢ ≤ (k + d - 1)/12`.
The ambient dimension `d` bounds the effective rank of every form with the given cusp data. -/
def upper (k : ℤ) (i : Fin d) : ℤ :=
  ⌊(((k + (d : ℤ) - 1 : ℤ) : ℝ) / 12) - D.shift i⌋
/-- The upper cutoff is the floor of the ambient-rank real threshold minus the component shift. -/
theorem upper_def (k : ℤ) (i : Fin d) :
    D.upper k i = ⌊(((k + (d : ℤ) - 1 : ℤ) : ℝ) / 12) - D.shift i⌋ := by
  rfl
/-- An integer index is below the upper cutoff exactly when its shifted exponent is below the
ambient-rank real threshold. -/
theorem le_upper_iff {k : ℤ} {i : Fin d} {n : ℤ} :
    n ≤ D.upper k i ↔ D.exponent i n ≤ ((k : ℝ) + d - 1) / 12 := by
  rw [upper_def, Int.le_floor, exponent_def]
  push_cast
  constructor <;> intro h <;> linarith
/-- The finite integer window retained in component `i`. -/
def componentWindow (k : ℤ) (i : Fin d) : Finset ℤ :=
  Finset.Icc (D.lower i) (D.upper k i)
@[simp]
theorem mem_componentWindow {k : ℤ} {i : Fin d} {n : ℤ} :
    n ∈ D.componentWindow k i ↔ D.lower i ≤ n ∧ n ≤ D.upper k i := by
  simp [componentWindow]
/-- The dependent finite type of all retained component/exponent pairs. -/
abbrev WindowIndex (k : ℤ) :=
  Σ i : Fin d, D.componentWindow k i
/-- The finite coefficient target for the uniform window. -/
abbrev WindowCoefficients (k : ℤ) := D.WindowIndex k → ℂ
end NormalizedCuspData
/-- An actual holomorphic weak vector-valued form with a normally convergent cusp expansion. -/
structure HolomorphicWeakVectorForm {d : ℕ} (D : NormalizedCuspData d) (k : ℤ) where
  /-- The actual vector-valued function on the upper half-plane. -/
  toFun : ℍ → Fin d → ℂ
  /-- Holomorphy is asserted componentwise. -/
  mdifferentiable : ∀ i, MDiff fun τ ↦ toFun τ i
  /-- Full-group covariance in the fixed cusp basis. -/
  slash_covariant : ∀ γ i,
    (fun τ ↦ D.cuspBasis (toFun τ) i) ∣[k] γ =
      fun τ ↦ D.cuspBasis (D.ρ γ (toFun τ)) i
  /-- Actual Laurent coefficients in the normalized shifted coordinates. -/
  coeff : Fin d → ℤ → ℂ
  /-- The finite-principal-part lower cutoff. -/
  coeff_eq_zero_of_lt : ∀ i n, n < D.lower i → coeff i n = 0
  /-- Pointwise reconstruction by the actual shifted exponential series. -/
  hasSum_expansion : ∀ i (τ : ℍ),
    HasSum
      (fun n : ℤ ↦ coeff i n *
        Complex.exp (2 * Real.pi * Complex.I * D.exponent i n * (τ : ℂ)))
      (D.cuspBasis (toFun τ) i)
namespace HolomorphicWeakVectorForm

variable {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
/-- The norm of a term of the shifted cusp expansion at a given height. -/
theorem norm_mul_exp_exponent (F : HolomorphicWeakVectorForm D k) (i : Fin d) (n : ℤ)
    (τ : ℍ) :
    ‖F.coeff i n * Complex.exp (2 * Real.pi * Complex.I * D.exponent i n * (τ : ℂ))‖ =
      ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * D.exponent i n * τ.im) := by
  rw [norm_mul, mul_assoc (2 * Real.pi * Complex.I), Complex.norm_exp_two_pi_mul_I_mul]
  congr 2
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    UpperHalfPlane.coe_im]
  ring

/-- Absolute summability at each positive height follows from pointwise cusp reconstruction. -/
theorem summable_norm_coeff_mul_exp (F : HolomorphicWeakVectorForm D k) (i : Fin d)
    (y₀ : ℝ) (hy₀ : 0 < y₀) :
    Summable fun n : ℤ ↦ ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * D.exponent i n * y₀) := by
  let τ : ℍ := ⟨(y₀ : ℂ) * Complex.I, by simpa using hy₀⟩
  refine (F.hasSum_expansion i τ).summable.norm.congr fun n ↦ ?_
  rw [F.norm_mul_exp_exponent]
  simp [τ]

/-- The zero weak vector-valued form, including its actual zero coefficient expansion. -/
instance instZero : Zero (HolomorphicWeakVectorForm D k) where
  zero := {
    toFun := 0
    mdifferentiable i := by
      simpa only [Pi.zero_apply] using mdifferentiable_const (c := (0 : ℂ))
    slash_covariant γ i := by
      rw [show (fun τ ↦ D.cuspBasis ((0 : ℍ → Fin d → ℂ) τ) i) = 0 by
        funext τ; simp]
      rw [show (fun τ ↦ D.cuspBasis (D.ρ γ ((0 : ℍ → Fin d → ℂ) τ)) i) = 0 by
        funext τ; simp]
      exact SlashAction.zero_slash k γ
    coeff := 0
    coeff_eq_zero_of_lt _ _ _ := by rfl
    hasSum_expansion i τ := by
      simpa only [Pi.zero_apply, zero_mul, map_zero] using hasSum_zero
  }

/-- Addition, including the normally convergent coefficient expansion. -/
instance instAdd : Add (HolomorphicWeakVectorForm D k) where
  add F G := {
    toFun := F.toFun + G.toFun
    mdifferentiable i := by exact (F.mdifferentiable i).add (G.mdifferentiable i)
    slash_covariant γ i := by
      rw [show (fun τ ↦ D.cuspBasis ((F.toFun + G.toFun) τ) i) =
          (fun τ ↦ D.cuspBasis (F.toFun τ) i) +
            (fun τ ↦ D.cuspBasis (G.toFun τ) i) by funext τ; simp]
      rw [SlashAction.add_slash, F.slash_covariant, G.slash_covariant]
      funext τ
      simp only [Pi.add_apply, map_add]
    coeff := F.coeff + G.coeff
    coeff_eq_zero_of_lt i n hn := by
      simp only [Pi.add_apply, F.coeff_eq_zero_of_lt i n hn, G.coeff_eq_zero_of_lt i n hn,
        add_zero]
    hasSum_expansion i τ := by
      convert (F.hasSum_expansion i τ).add (G.hasSum_expansion i τ) using 1 <;>
        simp only [Pi.add_apply, map_add, add_mul]
  }

/-- Additive inverse of an actual weak vector-valued form. -/
instance instNeg : Neg (HolomorphicWeakVectorForm D k) where
  neg F := {
    toFun := -F.toFun
    mdifferentiable i := by exact (F.mdifferentiable i).neg
    slash_covariant γ i := by
      rw [show (fun τ ↦ D.cuspBasis ((-F.toFun) τ) i) =
          -(fun τ ↦ D.cuspBasis (F.toFun τ) i) by funext τ; simp]
      rw [SlashAction.neg_slash, F.slash_covariant]
      funext τ
      simp only [Pi.neg_apply, map_neg]
    coeff := -F.coeff
    coeff_eq_zero_of_lt i n hn := by
      simp only [Pi.neg_apply, F.coeff_eq_zero_of_lt i n hn, neg_zero]
    hasSum_expansion i τ := by
      convert (F.hasSum_expansion i τ).neg using 1 <;>
        simp only [Pi.neg_apply, map_neg, neg_mul]
  }

/-- Scalar multiplication of actual forms, including their coefficient expansions. -/
instance instSmul : SMul ℂ (HolomorphicWeakVectorForm D k) where
  smul c F := {
    toFun := c • F.toFun
    mdifferentiable i := by exact (F.mdifferentiable i).const_smul c
    slash_covariant γ i := by
      rw [show (fun τ ↦ D.cuspBasis ((c • F.toFun) τ) i) =
          c • (fun τ ↦ D.cuspBasis (F.toFun τ) i) by funext τ; simp]
      rw [SL_smul_slash, F.slash_covariant]
      funext τ
      simp only [Pi.smul_apply, map_smul]
    coeff := c • F.coeff
    coeff_eq_zero_of_lt i n hn := by
      simp only [Pi.smul_apply, F.coeff_eq_zero_of_lt i n hn, smul_zero]
    hasSum_expansion i τ := by
      convert (F.hasSum_expansion i τ).const_smul c using 1 <;>
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc]
  }

/-- Equality of every actual Laurent coefficient recovers the whole vector-valued function. -/
private theorem toFun_eq_of_coeff_eq (F G : HolomorphicWeakVectorForm D k)
    (hcoeff : ∀ i n, F.coeff i n = G.coeff i n) : F.toFun = G.toFun := by
  funext τ
  apply D.cuspBasis.injective
  funext i
  apply HasSum.unique (F.hasSum_expansion i τ)
  simpa only [hcoeff] using G.hasSum_expansion i τ
/-- The shifted cusp expansion of a form determines its actual coefficients. -/
private theorem coeff_eq_of_toFun_eq (F G : HolomorphicWeakVectorForm D k)
    (hfun : F.toFun = G.toFun) : F.coeff = G.coeff := by
  funext i n
  let c (H : HolomorphicWeakVectorForm D k) (m : ℤ) :=
    H.coeff i m * Complex.exp (-2 * Real.pi * D.exponent i m)
  let μ : ℂ := 2 * Real.pi * Complex.I * D.shift i
  have hc (H : HolomorphicWeakVectorForm D k) : Summable fun m ↦ ‖c H m‖ := by
    refine (H.summable_norm_coeff_mul_exp i 1 one_pos).congr fun m ↦ ?_
    simp only [c, norm_mul, Complex.norm_exp, mul_one]
    congr 2
    norm_num
  have hseries (H : HolomorphicWeakVectorForm D k) (t : ℝ) :
      (∑' m : ℤ, c H m *
        Complex.exp ((μ + m * (2 * Real.pi * Complex.I / (1 : ℝ))) * t)) =
        D.cuspBasis (H.toFun ⟨t + Complex.I, by simp⟩) i := by
    rw [← (H.hasSum_expansion i ⟨t + Complex.I, by simp⟩).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [show c H m = H.coeff i m * Complex.exp (-2 * Real.pi * D.exponent i m) from rfl,
      mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [μ, NormalizedCuspData.exponent_def, Complex.ofReal_one, div_one]
    push_cast
    linear_combination -(2 * (Real.pi : ℂ) * (m + D.shift i)) * Complex.I_sq
  have h := fun H : HolomorphicWeakVectorForm D k ↦
    fourierCoeffOn_tsum_mul_cexp one_pos (hc H) μ n
  suffices hcEq : c F n = c G n by
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hcEq
  rw [← h F, ← h G]
  congr 2
  funext t
  rw [hseries F, hseries G, hfun]

/-- Actual forms are determined as bundled objects by their actual coefficient arrays. -/
@[ext]
theorem ext (F G : HolomorphicWeakVectorForm D k)
    (hcoeff : F.coeff = G.coeff) : F = G := by
  have hfun : F.toFun = G.toFun := F.toFun_eq_of_coeff_eq G (congrFun₂ hcoeff)
  cases F
  cases G
  cases hcoeff
  cases hfun
  rfl
instance : FunLike (HolomorphicWeakVectorForm D k) ℍ (Fin d → ℂ) where
  coe := HolomorphicWeakVectorForm.toFun
  coe_injective := by
    intro F G h
    exact ext F G (coeff_eq_of_toFun_eq F G h)

@[simp] theorem toFun_eq_coe (F : HolomorphicWeakVectorForm D k) : F.toFun = ⇑F := by rfl

theorem mdifferentiable_coe (F : HolomorphicWeakVectorForm D k) (i : Fin d) :
    MDiff fun τ ↦ F τ i :=
  F.mdifferentiable i

theorem slash_covariant_coe (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) (i : Fin d) :
    (fun τ ↦ D.cuspBasis (F τ) i) ∣[k] γ =
      fun τ ↦ D.cuspBasis (D.ρ γ (F τ)) i :=
  F.slash_covariant γ i

theorem hasSum_expansion_coe (F : HolomorphicWeakVectorForm D k) (i : Fin d) (τ : ℍ) :
    HasSum (fun n : ℤ ↦ F.coeff i n *
      Complex.exp (2 * Real.pi * Complex.I * D.exponent i n * (τ : ℂ))) (D.cuspBasis (F τ) i) :=
  F.hasSum_expansion i τ

/-- Equality of every Laurent coefficient recovers the vector-valued function. -/
theorem coe_eq_of_coeff_eq (F G : HolomorphicWeakVectorForm D k)
    (hcoeff : ∀ i n, F.coeff i n = G.coeff i n) : ⇑F = ⇑G :=
  toFun_eq_of_coeff_eq F G hcoeff

/-- The vector-valued function determines its Laurent coefficients. -/
theorem coeff_eq_of_coe_eq (F G : HolomorphicWeakVectorForm D k)
    (hfun : ⇑F = ⇑G) : F.coeff = G.coeff :=
  coeff_eq_of_toFun_eq F G hfun

@[simp] theorem coe_zero : ⇑(0 : HolomorphicWeakVectorForm D k) = 0 := by rfl
@[simp] theorem coe_add (F G : HolomorphicWeakVectorForm D k) : ⇑(F + G) = ⇑F + ⇑G := by rfl
@[simp] theorem coe_neg (F : HolomorphicWeakVectorForm D k) : ⇑(-F) = -⇑F := by rfl
@[simp] theorem coe_smul (c : ℂ) (F : HolomorphicWeakVectorForm D k) : ⇑(c • F) = c • ⇑F := by rfl
@[simp] theorem coeff_zero : (0 : HolomorphicWeakVectorForm D k).coeff = 0 := by rfl
@[simp] theorem coeff_add (F G : HolomorphicWeakVectorForm D k) :
    (F + G).coeff = F.coeff + G.coeff := by rfl
@[simp] theorem coeff_neg (F : HolomorphicWeakVectorForm D k) :
    (-F).coeff = -F.coeff := by rfl
@[simp] theorem coeff_smul (c : ℂ) (F : HolomorphicWeakVectorForm D k) :
    (c • F).coeff = c • F.coeff := by rfl

instance : AddCommGroup (HolomorphicWeakVectorForm D k) where
  add_assoc F G H := by
    apply ext
    simp only [coeff_add, add_assoc]
  zero_add F := by
    apply ext
    simp only [coeff_add, coeff_zero, zero_add]
  add_zero F := by
    apply ext
    simp only [coeff_add, coeff_zero, add_zero]
  neg_add_cancel F := by
    apply ext
    simp only [coeff_add, coeff_neg, coeff_zero, neg_add_cancel]
  add_comm F G := by
    apply ext
    rw [coeff_add, coeff_add, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem coe_sub (F G : HolomorphicWeakVectorForm D k) : ⇑(F - G) = ⇑F - ⇑G := by
  rw [sub_eq_add_neg, coe_add, coe_neg, sub_eq_add_neg]

@[simp] theorem coeff_sub (F G : HolomorphicWeakVectorForm D k) :
    (F - G).coeff = F.coeff - G.coeff := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

instance : Module ℂ (HolomorphicWeakVectorForm D k) := by
  exact Function.Injective.module ℂ (⟨⟨coeff, coeff_zero⟩, coeff_add⟩ :
    HolomorphicWeakVectorForm D k →+ Fin d → ℤ → ℂ) (fun F G h ↦ ext F G h) coeff_smul

@[simp] theorem coe_eq_zero_iff (F : HolomorphicWeakVectorForm D k) :
    (⇑F) = 0 ↔ F = 0 := by
  rw [← coe_zero]
  exact DFunLike.coe_injective.eq_iff

/-- Actual pointwise covariance in vector form, extracted from the componentwise slash law. -/
theorem act_value_eq_smul (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) (τ : ℍ) :
    D.ρ γ (F τ) = denom γ τ ^ (-k) • F (γ • τ) := by
  apply D.cuspBasis.injective
  funext i
  have hi := congrFun (F.slash_covariant_coe γ i) τ
  simp only [ModularForm.SL_slash_apply] at hi
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hi, mul_comm]
/-- The representation on the span of the actual values of the form. -/
def valueRepresentation (F : HolomorphicWeakVectorForm D k) :
    Representation ℂ SL(2, ℤ) (TauCeti.valueSpan ⇑F) :=
  TauCeti.valueSpanRepresentation ⇑F D.ρ fun γ τ ↦ ⟨_, F.act_value_eq_smul γ τ⟩
@[simp]
theorem valueRepresentation_apply_coe (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ))
    (v : TauCeti.valueSpan ⇑F) :
    (F.valueRepresentation γ v : Fin d → ℂ) = D.ρ γ v := by
  apply TauCeti.valueSpanRepresentation_apply

/-- The determinant character of the representation on the value span. -/
def determinantCharacter (F : HolomorphicWeakVectorForm D k) : SL(2, ℤ) →* ℂˣ :=
  (LinearMap.det.comp F.valueRepresentation).toHomUnits
theorem determinantCharacter_apply (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    (F.determinantCharacter γ : ℂ) = LinearMap.det (F.valueRepresentation γ) := by rfl

/-- The effective rank `s`, namely the dimension of the actual value span. -/
def effectiveRank (F : HolomorphicWeakVectorForm D k) : ℕ :=
  Module.finrank ℂ (TauCeti.valueSpan ⇑F)
/-- The effective rank is the dimension of the actual value span. -/
theorem effectiveRank_def (F : HolomorphicWeakVectorForm D k) :
    F.effectiveRank = Module.finrank ℂ (Submodule.span ℂ (Set.range ⇑F)) := by
  rw [effectiveRank, TauCeti.valueSpan_def]
theorem effectiveRank_le (F : HolomorphicWeakVectorForm D k) : F.effectiveRank ≤ d := by
  calc
    Module.finrank ℂ (TauCeti.valueSpan ⇑F) ≤ Module.finrank ℂ (Fin d → ℂ) :=
      Submodule.finrank_le _
    _ = d := by rw [Module.finrank_pi, Fintype.card_fin]
/-- A form has effective rank zero if and only if it is zero. -/
theorem effectiveRank_eq_zero_iff (F : HolomorphicWeakVectorForm D k) :
    F.effectiveRank = 0 ↔ F = 0 := by
  rw [effectiveRank, Submodule.finrank_eq_zero, TauCeti.valueSpan_eq_bot_iff]
  constructor
  · intro h
    apply (coe_eq_zero_iff F).mp
    funext τ
    exact h τ
  · rintro rfl τ
    rfl
theorem effectiveRank_pos (F : HolomorphicWeakVectorForm D k)
    (hF : F ≠ 0) : 0 < F.effectiveRank := by
  exact Nat.pos_of_ne_zero fun h ↦ hF (F.effectiveRank_eq_zero_iff.mp h)
/-- A basis of the finite-dimensional actual value span. -/
def valueBasis (F : HolomorphicWeakVectorForm D k) :
    Module.Basis (Fin F.effectiveRank) ℂ (TauCeti.valueSpan ⇑F) :=
  Module.finBasis ℂ _
/-- The independent scalar coordinate functions of `F` in a basis of its actual value span. -/
def scalarCoordinate (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) : ℍ → ℂ :=
  fun τ ↦ F.valueBasis.coord i (TauCeti.toValueSpan ⇑F τ)
/-- A scalar coordinate evaluates the corresponding basis coordinate on the actual value. -/
theorem scalarCoordinate_apply (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) (τ : ℍ) :
    F.scalarCoordinate i τ =
      F.valueBasis.repr (TauCeti.toValueSpan ⇑F τ) i := by
  rfl
/-- A linear extension of a value-span coordinate to the ambient coordinate space.  Its choice is
irrelevant on actual values, and it lets holomorphy be inherited from the component functions. -/
private def scalarCoordinateExtension (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
  Classical.choose (F.valueBasis.coord i).exists_extend
private theorem scalarCoordinateExtension_comp_subtype (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) :
    (F.scalarCoordinateExtension i).comp (TauCeti.valueSpan ⇑F).subtype =
      F.valueBasis.coord i :=
  Classical.choose_spec (F.valueBasis.coord i).exists_extend
private theorem scalarCoordinate_eq_extension (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) (τ : ℍ) :
    F.scalarCoordinate i τ = F.scalarCoordinateExtension i (F τ) := by
  have h := DFunLike.congr_fun (F.scalarCoordinateExtension_comp_subtype i)
    (TauCeti.toValueSpan ⇑F τ)
  simpa only [scalarCoordinate, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, TauCeti.coe_toValueSpan] using h.symm
/-- A coordinate on the value span can be evaluated by a linear map on the ambient space. -/
theorem exists_scalarCoordinate_eq_linearMap (F : HolomorphicWeakVectorForm D k)
    (j : Fin F.effectiveRank) : ∃ L : (Fin d → ℂ) →ₗ[ℂ] ℂ,
      ∀ τ, F.scalarCoordinate j τ = L (F τ) :=
  ⟨F.scalarCoordinateExtension j, F.scalarCoordinate_eq_extension j⟩

/-- Each scalar coordinate is holomorphic, derived from the actual componentwise holomorphy. -/
theorem mdifferentiable_scalarCoordinate (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) : MDiff (F.scalarCoordinate i) := by
  let L : (Fin d → ℂ) →L[ℂ] ℂ :=
    ⟨F.scalarCoordinateExtension i,
      (F.scalarCoordinateExtension i).continuous_of_finiteDimensional⟩
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ⇑F :=
    mdifferentiable_pi_space_iff.mpr F.mdifferentiable_coe
  have hL : MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) L :=
    L.contMDiff.mdifferentiable one_ne_zero
  have hcomp := hL.comp hF
  convert hcomp using 1
  funext τ
  exact F.scalarCoordinate_eq_extension i τ
/-- Matrix of the actual restricted representation in the chosen value-span basis. -/
def restrictedMatrix (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    Matrix (Fin F.effectiveRank) (Fin F.effectiveRank) ℂ :=
  LinearMap.toMatrix F.valueBasis F.valueBasis (F.valueRepresentation γ)
/-- The restricted matrix is the matrix of the value-span representation in `valueBasis`. -/
theorem restrictedMatrix_def (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    F.restrictedMatrix γ =
      LinearMap.toMatrix F.valueBasis F.valueBasis (F.valueRepresentation γ) := by
  rfl
/-- The actual scalar coordinates transform by the restricted representation matrix. -/
theorem restrictedMatrix_mulVec_scalarCoordinate (F : HolomorphicWeakVectorForm D k)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    Matrix.mulVec (F.restrictedMatrix γ) (fun i ↦ F.scalarCoordinate i τ) =
      fun i ↦ denom γ τ ^ (-k) * F.scalarCoordinate i (γ • τ) := by
  let v (z : ℍ) : TauCeti.valueSpan ⇑F :=
    TauCeti.toValueSpan ⇑F z
  simp only [scalarCoordinate, Module.Basis.coord_apply]
  rw [restrictedMatrix, LinearMap.toMatrix_mulVec_repr]
  have hvalue : F.valueRepresentation γ (v τ) = denom γ τ ^ (-k) • v (γ • τ) :=
    Subtype.ext (by
      simpa only [valueRepresentation_apply_coe, Submodule.coe_smul, v,
        TauCeti.coe_toValueSpan] using
        F.act_value_eq_smul γ τ)
  rw [hvalue]
  ext i
  simp only [map_smul, smul_apply, smul_eq_mul, v]
/-- Componentwise slash covariance of the independent scalar coordinates. -/
theorem scalarCoordinate_slash (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ))
    (i : Fin F.effectiveRank) :
    F.scalarCoordinate i ∣[k] γ =
      fun τ ↦ (Matrix.mulVec (F.restrictedMatrix γ)
        fun j ↦ F.scalarCoordinate j τ) i := by
  funext τ
  have h := congrFun (F.restrictedMatrix_mulVec_scalarCoordinate γ τ) i
  rw [ModularForm.SL_slash_apply, h, mul_comm]
/-- The determinant of the coordinate matrix is the actual determinant character. -/
theorem restrictedMatrix_det (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    (F.restrictedMatrix γ).det = (F.determinantCharacter γ : ℂ) := by
  rw [restrictedMatrix, LinearMap.det_toMatrix, determinantCharacter_apply]
/-- The scalar coordinate functions are linearly independent because the actual values
generate their ambient span. -/
theorem linearIndependent_scalarCoordinate (F : HolomorphicWeakVectorForm D k) :
    LinearIndependent ℂ F.scalarCoordinate := by
  exact TauCeti.linearIndependent_coord_toValueSpan (⇑F) F.valueBasis
/-- The real first-coefficient threshold strengthened by the actual effective rank. -/
def effectiveCoefficientBound (F : HolomorphicWeakVectorForm D k) : ℝ :=
  ((k : ℝ) + F.effectiveRank - 1) / 12
theorem effectiveCoefficientBound_def (F : HolomorphicWeakVectorForm D k) :
    F.effectiveCoefficientBound = ((k : ℝ) + F.effectiveRank - 1) / 12 := by rfl

/-- A coefficient witnessing the effective-rank threshold. -/
def HasEffectiveBoundedCoefficient (F : HolomorphicWeakVectorForm D k) : Prop :=
  ∃ i n, F.coeff i n ≠ 0 ∧ D.exponent i n ≤ F.effectiveCoefficientBound
theorem hasEffectiveBoundedCoefficient_iff (F : HolomorphicWeakVectorForm D k) :
    F.HasEffectiveBoundedCoefficient ↔
      ∃ i n, F.coeff i n ≠ 0 ∧ D.exponent i n ≤ F.effectiveCoefficientBound := by rfl

theorem lower_le_of_coeff_ne_zero (F : HolomorphicWeakVectorForm D k) {i : Fin d} {n : ℤ}
    (hcoeff : F.coeff i n ≠ 0) : D.lower i ≤ n := by
  by_contra h
  exact hcoeff (F.coeff_eq_zero_of_lt i n (lt_of_not_ge h))
/-- The effective-rank bound is no larger than the ambient-rank cutoff used by the finite window. -/
theorem index_le_upper_of_exponent_le_effectiveCoefficientBound (F : HolomorphicWeakVectorForm D k)
    {i : Fin d} {n : ℤ} (h : D.exponent i n ≤ F.effectiveCoefficientBound) :
    n ≤ D.upper k i := by
  rw [D.le_upper_iff]
  have hs : (F.effectiveRank : ℝ) ≤ d := by
    exact_mod_cast F.effectiveRank_le
  simp only [NormalizedCuspData.exponent_def, effectiveCoefficientBound_def] at h ⊢
  linarith
/-- Any nonzero coefficient satisfying the effective-rank bound occurs in the stated finite
ambient window. -/
theorem mem_componentWindow_of_exponent_le_effectiveCoefficientBound
    (F : HolomorphicWeakVectorForm D k)
    {i : Fin d} {n : ℤ} (hcoeff : F.coeff i n ≠ 0)
    (hbound : D.exponent i n ≤ F.effectiveCoefficientBound) :
    n ∈ D.componentWindow k i := by
  exact D.mem_componentWindow.mpr
    ⟨F.lower_le_of_coeff_ne_zero hcoeff,
      F.index_le_upper_of_exponent_le_effectiveCoefficientBound hbound⟩
/-- Restriction of the actual coefficient array to the uniform finite window. -/
def window (F : HolomorphicWeakVectorForm D k) : D.WindowCoefficients k :=
  fun a ↦ F.coeff a.1 a.2
@[simp]
theorem window_apply (F : HolomorphicWeakVectorForm D k) (a : D.WindowIndex k) :
    F.window a = F.coeff a.1 a.2 := by rfl
/-- The native finite coefficient window as a complex-linear map on actual weak forms. -/
def windowLinearMap : HolomorphicWeakVectorForm D k →ₗ[ℂ] D.WindowCoefficients k where
  toFun := window
  map_add' F G := by funext a; simp only [window_apply, coeff_add, Pi.add_apply]
  map_smul' c F := by funext a; simp only [window_apply, coeff_smul, Pi.smul_apply,
    RingHom.id_apply]
@[simp]
theorem windowLinearMap_apply (F : HolomorphicWeakVectorForm D k) :
    windowLinearMap F = F.window := by rfl
/-- Equality of the finite windows means equality at every retained component/exponent pair. -/
theorem window_eq_iff (F G : HolomorphicWeakVectorForm D k) :
    F.window = G.window ↔
      ∀ i n, n ∈ D.componentWindow k i → F.coeff i n = G.coeff i n := by
  constructor
  · intro h i n hn
    simpa only [window_apply] using congrFun h ⟨i, ⟨n, hn⟩⟩
  · intro h
    funext a
    exact h a.1 a.2 a.2.property
end HolomorphicWeakVectorForm


end
end TauCeti
