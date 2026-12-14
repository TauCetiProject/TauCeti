/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Uniform coefficient determination without a congruence kernel

This follows §§2.2, 3.1, and 3.5 of
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR 5007.  Its packet
has SHA-256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.  Only translation
semisimplicity and unit-modulus eigenvalues are used, not a congruence kernel, finite image, or
positive invariant Hermitian form.
-/

public section

open Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups
namespace TauCetiRoadmap.ModularCovariantDifferentialEquations

noncomputable section
/-- A full-group representation without a chosen congruence kernel or finite quotient. -/
structure FullGroupRepresentation (d : ℕ) where
  /-- The actual linear action of an element of `SL₂(ℤ)`. -/
  act : SL(2, ℤ) → (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)
  act_one : act 1 = LinearEquiv.refl ℂ (Fin d → ℂ)
  act_mul : ∀ γ δ, act (γ * δ) = (act δ).trans (act γ)
namespace FullGroupRepresentation

variable {d : ℕ} (ρ : FullGroupRepresentation d)
@[simp]
theorem act_one_apply (v : Fin d → ℂ) : ρ.act 1 v = v := by
  rw [ρ.act_one]
  rfl
theorem act_mul_apply (γ δ : SL(2, ℤ)) (v : Fin d → ℂ) :
    ρ.act (γ * δ) v = ρ.act γ (ρ.act δ v) := by
  rw [ρ.act_mul]
  rfl
end FullGroupRepresentation
/-- Diagonal cusp coordinates, normalized shifts, and component lower cutoffs. -/
structure NormalizedCuspData (d : ℕ) extends FullGroupRepresentation d where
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
    cuspBasis (act T v) i =
      Complex.exp (2 * Real.pi * Complex.I * shift i) * cuspBasis v i
namespace NormalizedCuspData

variable {d : ℕ} (D : NormalizedCuspData d)
theorem shift_mem_Ico (i : Fin d) : D.shift i ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨D.shift_nonneg i, D.shift_lt_one i⟩
/-- The real exponent represented by the integer index `n` in component `i`. -/
@[expose] def exponent (i : Fin d) (n : ℤ) : ℝ := n + D.shift i
theorem exponent_add_int (i : Fin d) (n m : ℤ) :
    D.exponent i (n + m) = D.exponent i n + m := by
  simp [exponent]
  ring
/-- Changing an integral representative of a cusp exponent leaves its actual real exponent
unchanged.  Thus an integer lift is retained in the index rather than discarded after reducing
the fractional shift. -/
theorem exponent_integerLift (i : Fin d) (n q : ℤ) :
    ((n - q : ℤ) : ℝ) + (D.shift i + q) = D.exponent i n := by
  simp only [exponent]
  push_cast
  ring
/-- Translating both integer cutoffs gives the same finite interval after reindexing. -/
theorem mem_Icc_integerLift (n lower upper q : ℤ) :
    n - q ∈ Finset.Icc (lower - q) (upper - q) ↔ n ∈ Finset.Icc lower upper := by
  simp only [Finset.mem_Icc]
  omega
/-- The first exponent in component `i` on the shifted integer lattice that is strictly above
the real cutoff `C`. -/
def exponentSuccessor (C : ℝ) (i : Fin d) : ℝ :=
  (⌊C - D.shift i⌋ + 1 : ℤ) + D.shift i
theorem lt_exponentSuccessor (C : ℝ) (i : Fin d) : C < D.exponentSuccessor C i := by
  have h := Int.lt_floor_add_one (C - D.shift i)
  simp only [exponentSuccessor]
  push_cast
  linarith
/-- Every shifted integral exponent strictly above `C` is at least the lattice successor. -/
theorem exponentSuccessor_le_of_lt_exponent (C : ℝ) (i : Fin d) (n : ℤ)
    (h : C < D.exponent i n) : D.exponentSuccessor C i ≤ D.exponent i n := by
  have h' : C - D.shift i < (n : ℝ) := by
    simpa only [exponent] using sub_lt_iff_lt_add.mpr h
  have hfloor : ⌊C - D.shift i⌋ < n := Int.floor_lt.mpr h'
  have hle : ⌊C - D.shift i⌋ + 1 ≤ n := by omega
  have hleR : ((⌊C - D.shift i⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hle
  change ((⌊C - D.shift i⌋ + 1 : ℤ) : ℝ) + D.shift i ≤ (n : ℝ) + D.shift i
  simpa only [add_comm] using add_le_add_right hleR (D.shift i)
/-- For finitely many nonempty shifted integer lattices, a strict exponent bound can be increased
uniformly while remaining below every exponent that was strictly above the original bound. -/
theorem exists_uniform_strict_exponent_cutoff (hd : 0 < d) (C : ℝ) :
    ∃ C' : ℝ, C < C' ∧ ∀ i n, C < D.exponent i n → C' < D.exponent i n := by
  classical
  let S : Finset ℝ := Finset.univ.image (D.exponentSuccessor C)
  have hS : S.Nonempty := by
    let i : Fin d := ⟨0, hd⟩
    exact ⟨D.exponentSuccessor C i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let M : ℝ := S.min' hS
  have hCM : C < M := by
    have hMmem : M ∈ S := Finset.min'_mem S hS
    rcases Finset.mem_image.mp hMmem with ⟨i, -, hi⟩
    rw [← hi]
    exact D.lt_exponentSuccessor C i
  refine ⟨(C + M) / 2, by linarith, fun i n hin ↦ ?_⟩
  have hMi : M ≤ D.exponentSuccessor C i := by
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hisucc := D.exponentSuccessor_le_of_lt_exponent C i n hin
  linarith
/-- The uniform upper integer cutoff in component `i`. -/
@[expose] def upper (k : ℤ) (i : Fin d) : ℤ :=
  ⌊(((k + (d : ℤ) - 1 : ℤ) : ℝ) / 12) - D.shift i⌋
/-- The finite integer window retained in component `i`. -/
def componentWindow (k : ℤ) (i : Fin d) : Finset ℤ :=
  Finset.Icc (D.lower i) (D.upper k i)
@[simp]
theorem mem_componentWindow {k : ℤ} {i : Fin d} {n : ℤ} :
    n ∈ D.componentWindow k i ↔ D.lower i ≤ n ∧ n ≤ D.upper k i := by
  simp [componentWindow]
theorem componentWindow_eq_empty {k : ℤ} {i : Fin d}
    (h : D.upper k i < D.lower i) : D.componentWindow k i = ∅ := by
  exact Finset.Icc_eq_empty (by omega)
/-- The dependent finite type of all retained component/exponent pairs. -/
@[expose] def WindowIndex (k : ℤ) :=
  Σ i : Fin d, D.componentWindow k i
instance (k : ℤ) : Fintype (D.WindowIndex k) := by
  dsimp only [WindowIndex]
  infer_instance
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
      fun τ ↦ D.cuspBasis (D.act γ (toFun τ)) i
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
  /-- Normal convergence on every closed horizontal half-strip above positive height. -/
  normal_convergence : ∀ i (y₀ : ℝ), 0 < y₀ →
    Summable fun n : ℤ ↦ ‖coeff i n‖ *
      Real.exp (-2 * Real.pi * D.exponent i n * y₀)
namespace HolomorphicWeakVectorForm

variable {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
instance : CoeFun (HolomorphicWeakVectorForm D k) fun _ ↦ ℍ → Fin d → ℂ :=
  ⟨HolomorphicWeakVectorForm.toFun⟩
/-- The zero weak vector-valued form, including its actual zero coefficient expansion. -/
@[expose] def zero (D : NormalizedCuspData d) (k : ℤ) : HolomorphicWeakVectorForm D k where
  toFun := 0
  mdifferentiable i := by
    simpa only [Pi.zero_apply] using mdifferentiable_const (c := (0 : ℂ))
  slash_covariant γ i := by
    rw [show (fun τ ↦ D.cuspBasis ((0 : ℍ → Fin d → ℂ) τ) i) = 0 by
      funext τ; simp]
    rw [show (fun τ ↦ D.cuspBasis (D.act γ ((0 : ℍ → Fin d → ℂ) τ)) i) = 0 by
      funext τ; simp]
    exact SlashAction.zero_slash k γ
  coeff := 0
  coeff_eq_zero_of_lt i n h := rfl
  hasSum_expansion i τ := by
    simpa only [Pi.zero_apply, zero_mul, map_zero] using hasSum_zero
  normal_convergence i y₀ hy₀ := by
    simpa only [Pi.zero_apply, norm_zero, zero_mul] using
      (summable_zero : Summable fun _ : ℤ ↦ (0 : ℝ))
@[simp]
theorem zero_apply (τ : ℍ) : zero D k τ = 0 := rfl
@[simp]
theorem zero_coeff (i : Fin d) (n : ℤ) : (zero D k).coeff i n = 0 := rfl
/-- Addition, including the normally convergent coefficient expansion. -/
@[expose] def add (F G : HolomorphicWeakVectorForm D k) : HolomorphicWeakVectorForm D k where
  toFun := F.toFun + G.toFun
  mdifferentiable i := (F.mdifferentiable i).add (G.mdifferentiable i)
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
  normal_convergence i y₀ hy₀ := by
    refine ((F.normal_convergence i y₀ hy₀).add (G.normal_convergence i y₀ hy₀)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) ?_
    intro n
    calc
      ‖F.coeff i n + G.coeff i n‖ * Real.exp (-2 * Real.pi * D.exponent i n * y₀) ≤
          (‖F.coeff i n‖ + ‖G.coeff i n‖) *
            Real.exp (-2 * Real.pi * D.exponent i n * y₀) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_nonneg _)
      _ = ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * D.exponent i n * y₀) +
          ‖G.coeff i n‖ * Real.exp (-2 * Real.pi * D.exponent i n * y₀) := by ring
/-- Additive inverse of an actual weak vector-valued form. -/
@[expose] def neg (F : HolomorphicWeakVectorForm D k) : HolomorphicWeakVectorForm D k where
  toFun := -F.toFun
  mdifferentiable i := (F.mdifferentiable i).neg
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
  normal_convergence i y₀ hy₀ := by
    simpa only [Pi.neg_apply, norm_neg] using F.normal_convergence i y₀ hy₀
/-- Scalar multiplication of actual forms, including their coefficient expansions. -/
@[expose] def smul (c : ℂ) (F : HolomorphicWeakVectorForm D k) : HolomorphicWeakVectorForm D k where
  toFun := c • F.toFun
  mdifferentiable i := (F.mdifferentiable i).const_smul c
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
  normal_convergence i y₀ hy₀ := by
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc] using
      (F.normal_convergence i y₀ hy₀).const_smul ‖c‖
/-- Subtraction of actual forms; this is the form to which coefficient determination is applied. -/
@[expose] def sub (F G : HolomorphicWeakVectorForm D k) : HolomorphicWeakVectorForm D k :=
  add F (neg G)
@[simp]
theorem add_apply (F G : HolomorphicWeakVectorForm D k) (τ : ℍ) :
    add F G τ = F τ + G τ := rfl
@[simp]
theorem add_coeff (F G : HolomorphicWeakVectorForm D k) (i : Fin d) (n : ℤ) :
    (add F G).coeff i n = F.coeff i n + G.coeff i n := rfl
@[simp]
theorem neg_apply (F : HolomorphicWeakVectorForm D k) (τ : ℍ) : neg F τ = -F τ := rfl
@[simp]
theorem neg_coeff (F : HolomorphicWeakVectorForm D k) (i : Fin d) (n : ℤ) :
    (neg F).coeff i n = -F.coeff i n := rfl
@[simp]
theorem smul_apply (c : ℂ) (F : HolomorphicWeakVectorForm D k) (τ : ℍ) :
    smul c F τ = c • F τ := rfl
@[simp]
theorem smul_coeff (c : ℂ) (F : HolomorphicWeakVectorForm D k) (i : Fin d) (n : ℤ) :
    (smul c F).coeff i n = c * F.coeff i n := rfl
@[simp]
theorem sub_apply (F G : HolomorphicWeakVectorForm D k) (τ : ℍ) :
    sub F G τ = F τ - G τ := rfl
@[simp]
theorem sub_coeff (F G : HolomorphicWeakVectorForm D k) (i : Fin d) (n : ℤ) :
    (sub F G).coeff i n = F.coeff i n - G.coeff i n := rfl
/-- Equality of every actual Laurent coefficient recovers the whole vector-valued function. -/
theorem toFun_eq_of_coeff_eq (F G : HolomorphicWeakVectorForm D k)
    (hcoeff : ∀ i n, F.coeff i n = G.coeff i n) : F.toFun = G.toFun := by
  funext τ
  apply D.cuspBasis.injective
  funext i
  apply HasSum.unique (F.hasSum_expansion i τ)
  simpa only [hcoeff] using G.hasSum_expansion i τ
/-- The absolutely summable Fourier coefficient obtained by restricting a shifted cusp expansion
to the horizontal line `Im τ = 1` and removing its common fractional phase. -/
private def horizontalFourierCoeff (F : HolomorphicWeakVectorForm D k) (i : Fin d) (n : ℤ) : ℂ :=
  F.coeff i n * Complex.exp (-2 * Real.pi * D.exponent i n)
private theorem summable_norm_horizontalFourierCoeff
    (F : HolomorphicWeakVectorForm D k) (i : Fin d) :
    Summable fun n ↦ ‖F.horizontalFourierCoeff i n‖ := by
  refine (F.normal_convergence i 1 one_pos).congr ?_
  intro n
  simp only [horizontalFourierCoeff, norm_mul, Complex.norm_exp, mul_one]
  congr 2
  norm_num
/-- Normal convergence makes the shifted exponential coefficients unique; this is Fourier
uniqueness on one horizontal circle, rather than an extra field of the bundled form. -/
theorem coeff_eq_of_toFun_eq (F G : HolomorphicWeakVectorForm D k)
    (hfun : F.toFun = G.toFun) : F.coeff = G.coeff := by
  funext i n
  let cF : ℤ → ℂ := F.horizontalFourierCoeff i
  let cG : ℤ → ℂ := G.horizontalFourierCoeff i
  let seriesF : AddCircle (1 : ℝ) → ℂ := fun x ↦ ∑' m : ℤ,
    AddCircle.fourier (T := (1 : ℝ)) m x • cF m
  let seriesG : AddCircle (1 : ℝ) → ℂ := fun x ↦ ∑' m : ℤ,
    AddCircle.fourier (T := (1 : ℝ)) m x • cG m
  have hseries : seriesF = seriesG := by
    funext x
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      let τ : ℍ := ⟨x + Complex.I, by simp⟩
      let phase : ℂ := 2 * Real.pi * Complex.I * D.shift i * x
      have hsum (H : HolomorphicWeakVectorForm D k) :
          HasSum (fun m ↦ AddCircle.fourier m (x : AddCircle (1 : ℝ)) •
            H.horizontalFourierCoeff i m)
            (Complex.exp (-phase) * D.cuspBasis (H τ) i) := by
        convert (H.hasSum_expansion i τ).mul_left (Complex.exp (-phase)) using 1
        · funext m
          simp only [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one,
            horizontalFourierCoeff,
            smul_eq_mul, τ, phase]
          calc
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x) *
                (H.coeff i m * Complex.exp (-2 * Real.pi * D.exponent i m)) =
                H.coeff i m * (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x) *
                  Complex.exp (-2 * Real.pi * D.exponent i m)) := by ring
            _ =
                H.coeff i m * Complex.exp
                  (2 * Real.pi * Complex.I * (m : ℂ) * x +
                    (-2 * Real.pi * D.exponent i m)) := by rw [Complex.exp_add]
            _ = H.coeff i m * Complex.exp
                (-phase + 2 * Real.pi * Complex.I * D.exponent i m * (x + Complex.I)) := by
              congr 2
              simp only [NormalizedCuspData.exponent]
              push_cast
              ring_nf
              simp only [Complex.I_sq]
              ring
            _ = Complex.exp (-phase) *
                (H.coeff i m * Complex.exp
                  (2 * Real.pi * Complex.I * D.exponent i m * (x + Complex.I))) := by
              rw [Complex.exp_add]
              ring
      simp only [seriesF, seriesG, cF, cG]
      rw [(hsum F).tsum_eq, (hsum G).tsum_eq, hfun]
  have hcF : AddCircle.fourierCoeff seriesF = cF := by
    exact AddCircle.fourierCoeff_tsum_fourier_smul
      (by simpa only [cF] using F.summable_norm_horizontalFourierCoeff i)
  have hcG : AddCircle.fourierCoeff seriesG = cG := by
    exact AddCircle.fourierCoeff_tsum_fourier_smul
      (by simpa only [cG] using G.summable_norm_horizontalFourierCoeff i)
  have hc : F.horizontalFourierCoeff i n = G.horizontalFourierCoeff i n := by
    exact congrFun (hcF.symm.trans
      ((congrArg (AddCircle.fourierCoeff (T := (1 : ℝ))) hseries).trans hcG)) n
  simp only [horizontalFourierCoeff] at hc
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) hc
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
/-- Equality of the actual functions also determines the bundled normally convergent expansion. -/
theorem ext_toFun (F G : HolomorphicWeakVectorForm D k) (hfun : F.toFun = G.toFun) : F = G :=
  ext F G (F.coeff_eq_of_toFun_eq G hfun)
theorem toFun_injective : Function.Injective
    (HolomorphicWeakVectorForm.toFun : HolomorphicWeakVectorForm D k → ℍ → Fin d → ℂ) :=
  fun F G ↦ F.ext_toFun G
instance : Zero (HolomorphicWeakVectorForm D k) := ⟨zero D k⟩
instance : Add (HolomorphicWeakVectorForm D k) := ⟨add⟩
instance : Neg (HolomorphicWeakVectorForm D k) := ⟨neg⟩
instance : SMul ℂ (HolomorphicWeakVectorForm D k) := ⟨smul⟩
instance : AddCommGroup (HolomorphicWeakVectorForm D k) where
  add_assoc F G H := ext _ _ <| by
    funext i n
    change (F.coeff i n + G.coeff i n) + H.coeff i n =
      F.coeff i n + (G.coeff i n + H.coeff i n)
    exact add_assoc _ _ _
  zero_add F := ext _ _ <| by
    funext i n
    change 0 + F.coeff i n = F.coeff i n
    exact zero_add _
  add_zero F := ext _ _ <| by
    funext i n
    change F.coeff i n + 0 = F.coeff i n
    exact add_zero _
  add_comm F G := ext _ _ <| by
    funext i n
    change F.coeff i n + G.coeff i n = G.coeff i n + F.coeff i n
    exact add_comm _ _
  neg_add_cancel F := ext _ _ <| by
    funext i n
    change -F.coeff i n + F.coeff i n = 0
    exact neg_add_cancel _
  sub := sub
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Module ℂ (HolomorphicWeakVectorForm D k) where
  one_smul F := ext _ _ <| by
    funext i n
    change 1 * F.coeff i n = F.coeff i n
    exact one_mul _
  mul_smul c e F := ext _ _ <| by
    funext i n
    change (c * e) * F.coeff i n = c * (e * F.coeff i n)
    exact mul_assoc _ _ _
  smul_add c F G := ext _ _ <| by
    funext i n
    change c * (F.coeff i n + G.coeff i n) =
      c * F.coeff i n + c * G.coeff i n
    exact mul_add _ _ _
  smul_zero c := ext _ _ <| by
    funext i n
    change c * 0 = 0
    exact mul_zero _
  add_smul c e F := ext _ _ <| by
    funext i n
    change (c + e) * F.coeff i n = c * F.coeff i n + e * F.coeff i n
    exact add_mul _ _ _
  zero_smul F := ext _ _ <| by
    funext i n
    change 0 * F.coeff i n = 0
    exact zero_mul _
/-- A form all of whose actual coefficients vanish is the zero function. -/
theorem toFun_eq_zero_of_coeff_eq_zero (F : HolomorphicWeakVectorForm D k)
    (hcoeff : ∀ i n, F.coeff i n = 0) : F.toFun = 0 := by
  exact F.toFun_eq_of_coeff_eq (zero D k) hcoeff
/-- Every nonzero actual function has a nonzero coefficient; this is the unbounded precursor of
the uniform first-coefficient theorem. -/
theorem exists_coeff_ne_zero_of_toFun_ne_zero (F : HolomorphicWeakVectorForm D k)
    (hF : F.toFun ≠ 0) : ∃ i n, F.coeff i n ≠ 0 := by
  by_contra h
  push_neg at h
  exact hF (F.toFun_eq_zero_of_coeff_eq_zero h)
/-- The actual span of values of a vector-valued weak form. -/
@[expose] def valueSpan (F : HolomorphicWeakVectorForm D k) : Submodule ℂ (Fin d → ℂ) :=
  Submodule.span ℂ (Set.range F.toFun)
/-- Actual pointwise covariance in vector form, extracted from the componentwise slash law. -/
theorem act_value_eq_smul (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) (τ : ℍ) :
    D.act γ (F τ) = denom γ τ ^ (-k) • F (γ • τ) := by
  apply D.cuspBasis.injective
  funext i
  have hi := congrFun (F.slash_covariant γ i) τ
  simpa only [ModularForm.SL_slash_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    using hi.symm
/-- Acting on an actual value of `F` produces a scalar multiple of another actual value.
Consequently it lies in the actual value span; no ambient invariant inner product is used. -/
theorem act_value_mem_valueSpan (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) (τ : ℍ) :
    D.act γ (F τ) ∈ F.valueSpan := by
  rw [F.act_value_eq_smul]
  exact F.valueSpan.smul_mem _ (Submodule.subset_span (Set.mem_range_self (γ • τ)))
/-- The span of actual values is stable under the given full-group representation. -/
theorem act_mem_valueSpan (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ))
    {v : Fin d → ℂ} (hv : v ∈ F.valueSpan) : D.act γ v ∈ F.valueSpan := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      rcases hv with ⟨τ, rfl⟩
      exact F.act_value_mem_valueSpan γ τ
  | zero => simpa using F.valueSpan.zero_mem
  | add x y hx hy hx' hy' =>
      simpa using F.valueSpan.add_mem hx' hy'
  | smul c x hx hx' =>
      simpa using F.valueSpan.smul_mem c hx'
/-- The actual representation restricted to the stable span of values. -/
@[expose] def restrictedAct (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    F.valueSpan ≃ₗ[ℂ] F.valueSpan where
  toFun v := ⟨D.act γ v, F.act_mem_valueSpan γ v.property⟩
  invFun v := ⟨D.act γ⁻¹ v, F.act_mem_valueSpan γ⁻¹ v.property⟩
  left_inv v := by
    apply Subtype.ext
    change D.act γ⁻¹ (D.act γ (v : Fin d → ℂ)) = v
    rw [← D.act_mul_apply, inv_mul_cancel, D.act_one_apply]
  right_inv v := by
    apply Subtype.ext
    change D.act γ (D.act γ⁻¹ (v : Fin d → ℂ)) = v
    rw [← D.act_mul_apply, mul_inv_cancel, D.act_one_apply]
  map_add' x y := by
    apply Subtype.ext
    change D.act γ ((x : Fin d → ℂ) + y) = D.act γ x + D.act γ y
    exact (D.act γ).map_add x y
  map_smul' c x := by
    apply Subtype.ext
    change D.act γ (c • (x : Fin d → ℂ)) = c • D.act γ x
    exact (D.act γ).map_smul c x
@[simp]
theorem restrictedAct_apply (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ))
    (v : F.valueSpan) : F.restrictedAct γ v = ⟨D.act γ v, F.act_mem_valueSpan γ v.property⟩ :=
  rfl
@[simp]
theorem restrictedAct_one (F : HolomorphicWeakVectorForm D k) :
    F.restrictedAct 1 = LinearEquiv.refl ℂ F.valueSpan := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  exact D.act_one_apply v
theorem restrictedAct_mul (F : HolomorphicWeakVectorForm D k) (γ δ : SL(2, ℤ)) :
    F.restrictedAct (γ * δ) = (F.restrictedAct δ).trans (F.restrictedAct γ) := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  exact D.act_mul_apply γ δ v
/-- The determinant character of the actual representation on the stable value span. -/
def determinantCharacter (F : HolomorphicWeakVectorForm D k) : SL(2, ℤ) →* ℂˣ where
  toFun γ := LinearEquiv.det (F.restrictedAct γ)
  map_one' := by simp only [restrictedAct_one, LinearEquiv.det_refl]
  map_mul' γ δ := by
    rw [F.restrictedAct_mul γ δ, LinearEquiv.det_trans]
/-- The effective rank `s`, namely the dimension of the actual value span. -/
@[expose] def effectiveRank (F : HolomorphicWeakVectorForm D k) : ℕ :=
  Module.finrank ℂ F.valueSpan
theorem effectiveRank_le (F : HolomorphicWeakVectorForm D k) : F.effectiveRank ≤ d := by
  change Module.finrank ℂ F.valueSpan ≤ d
  calc
    Module.finrank ℂ F.valueSpan ≤ Module.finrank ℂ (Fin d → ℂ) :=
      Submodule.finrank_le F.valueSpan
    _ = d := by rw [Module.finrank_pi, Fintype.card_fin]
/-- Effective rank zero is exactly the zero actual function, including the separate zero-carrier
case `d = 0`. -/
theorem effectiveRank_eq_zero_iff (F : HolomorphicWeakVectorForm D k) :
    F.effectiveRank = 0 ↔ F.toFun = 0 := by
  constructor
  · intro h
    have hspan : F.valueSpan = ⊥ := Submodule.finrank_eq_zero.mp h
    funext τ
    have hmem : F τ ∈ F.valueSpan := Submodule.subset_span (Set.mem_range_self τ)
    rw [hspan, Submodule.mem_bot] at hmem
    exact hmem
  · intro h
    apply Submodule.finrank_eq_zero.mpr
    simp [valueSpan, h]
theorem effectiveRank_pos_of_toFun_ne_zero (F : HolomorphicWeakVectorForm D k)
    (hF : F.toFun ≠ 0) : 0 < F.effectiveRank := by
  exact Nat.pos_of_ne_zero fun h ↦ hF (F.effectiveRank_eq_zero_iff.mp h)
/-- An actual value, regarded as a vector in the span generated by all actual values. -/
def value (F : HolomorphicWeakVectorForm D k) (τ : ℍ) : F.valueSpan :=
  ⟨F τ, Submodule.subset_span (Set.mem_range_self τ)⟩
/-- A basis of the finite-dimensional actual value span. -/
def valueBasis (F : HolomorphicWeakVectorForm D k) :
    Module.Basis (Fin F.effectiveRank) ℂ F.valueSpan :=
  Module.finBasis ℂ F.valueSpan
/-- The independent scalar coordinate functions of `F` in a basis of its actual value span. -/
@[expose] def scalarCoordinate (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) : ℍ → ℂ :=
  fun τ ↦ (F.valueBasis.repr (F.value τ)) i
/-- A linear extension of a value-span coordinate to the ambient coordinate space.  Its choice is
irrelevant on actual values, and it lets holomorphy be inherited from the component functions. -/
def scalarCoordinateExtension (F : HolomorphicWeakVectorForm D k) (i : Fin F.effectiveRank) :
    (Fin d → ℂ) →ₗ[ℂ] ℂ :=
  Classical.choose (F.valueBasis.coord i).exists_extend
theorem scalarCoordinateExtension_comp_subtype (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) :
    (F.scalarCoordinateExtension i).comp F.valueSpan.subtype = F.valueBasis.coord i :=
  Classical.choose_spec (F.valueBasis.coord i).exists_extend
theorem scalarCoordinate_eq_extension (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) (τ : ℍ) :
    F.scalarCoordinate i τ = F.scalarCoordinateExtension i (F τ) := by
  have h := DFunLike.congr_fun (F.scalarCoordinateExtension_comp_subtype i) (F.value τ)
  exact h.symm
/-- Each scalar coordinate is holomorphic, derived from the actual componentwise holomorphy. -/
theorem scalarCoordinate_mdifferentiable (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) : MDiff (F.scalarCoordinate i) := by
  let L : (Fin d → ℂ) →L[ℂ] ℂ :=
    ⟨F.scalarCoordinateExtension i,
      (F.scalarCoordinateExtension i).continuous_of_finiteDimensional⟩
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) F.toFun :=
    mdifferentiable_pi_space_iff.mpr F.mdifferentiable
  have hL : MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) L :=
    L.contMDiff.mdifferentiable one_ne_zero
  have hcomp := hL.comp hF
  convert hcomp using 1
  funext τ
  exact F.scalarCoordinate_eq_extension i τ
/-- Matrix of the actual restricted representation in the chosen value-span basis. -/
def restrictedMatrix (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    Matrix (Fin F.effectiveRank) (Fin F.effectiveRank) ℂ :=
  LinearMap.toMatrix F.valueBasis F.valueBasis (F.restrictedAct γ)
/-- Restricted action on an actual value, now as an equality in the value-span subtype. -/
theorem restrictedAct_value (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) (τ : ℍ) :
    F.restrictedAct γ (F.value τ) = denom γ τ ^ (-k) • F.value (γ • τ) := by
  apply Subtype.ext
  exact F.act_value_eq_smul γ τ
/-- The actual scalar coordinates transform by the restricted representation matrix. -/
theorem restrictedMatrix_mulVec_scalarCoordinate (F : HolomorphicWeakVectorForm D k)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    Matrix.mulVec (F.restrictedMatrix γ) (fun i ↦ F.scalarCoordinate i τ) =
      fun i ↦ denom γ τ ^ (-k) * F.scalarCoordinate i (γ • τ) := by
  change Matrix.mulVec (F.restrictedMatrix γ) (F.valueBasis.repr (F.value τ)) =
    fun i ↦ denom γ τ ^ (-k) * (F.valueBasis.repr (F.value (γ • τ))) i
  rw [restrictedMatrix]
  have h := LinearMap.toMatrix_mulVec_repr F.valueBasis F.valueBasis
    (F.restrictedAct γ).toLinearMap (F.value τ)
  rw [h]
  change (fun i ↦ (F.valueBasis.repr (F.restrictedAct γ (F.value τ))) i) = _
  rw [F.restrictedAct_value γ τ]
  ext i
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, valueBasis]
/-- Componentwise slash covariance of the independent scalar coordinates. -/
theorem scalarCoordinate_slash (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ))
    (i : Fin F.effectiveRank) :
    F.scalarCoordinate i ∣[k] γ =
      fun τ ↦ (Matrix.mulVec (F.restrictedMatrix γ)
        fun j ↦ F.scalarCoordinate j τ) i := by
  funext τ
  have h := congrFun (F.restrictedMatrix_mulVec_scalarCoordinate γ τ) i
  simpa only [ModularForm.SL_slash_apply, mul_comm] using h.symm
/-- The determinant of the coordinate matrix is the actual determinant character. -/
theorem restrictedMatrix_det (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    (F.restrictedMatrix γ).det = (F.determinantCharacter γ : ℂ) := by
  simp only [restrictedMatrix, LinearMap.det_toMatrix, determinantCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_det]
/-- The actual vector value is reconstructed from its scalar coordinate family. -/
theorem sum_scalarCoordinate_smul_valueBasis (F : HolomorphicWeakVectorForm D k) (τ : ℍ) :
    ∑ i, F.scalarCoordinate i τ • F.valueBasis i = F.value τ := by
  exact F.valueBasis.sum_repr (F.value τ)
/-- The scalar coordinate functions are linearly independent.  This follows because actual values
span `valueSpan`; it does not assume that some fixed evaluation matrix is invertible. -/
theorem scalarCoordinate_linearIndependent (F : HolomorphicWeakVectorForm D k) :
    LinearIndependent ℂ F.scalarCoordinate := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg j
  let ell : F.valueSpan →ₗ[ℂ] ℂ := ∑ i, g i • F.valueBasis.coord i
  have hpoint (τ : ℍ) : ∑ i, g i * F.scalarCoordinate i τ = 0 := by
    have hτ := congrFun hg τ
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hτ
  have hell_value (τ : ℍ) : ell (F.value τ) = 0 := by
    simpa only [ell, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, scalarCoordinate] using hpoint τ
  have hell (v : Fin d → ℂ) (hv : v ∈ F.valueSpan) : ell ⟨v, hv⟩ = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
        rcases hv with ⟨τ, rfl⟩
        simpa only [value] using hell_value τ
    | zero =>
        have hz : (⟨0, F.valueSpan.zero_mem⟩ : F.valueSpan) = 0 := rfl
        rw [hz, map_zero]
    | add x y hx hy hx' hy' =>
        have hxy : (⟨x + y, F.valueSpan.add_mem hx hy⟩ : F.valueSpan) =
            (⟨x, hx⟩ : F.valueSpan) + ⟨y, hy⟩ := rfl
        rw [hxy, map_add, hx', hy', add_zero]
    | smul c x hx hx' =>
        have hcx : (⟨c • x, F.valueSpan.smul_mem c hx⟩ : F.valueSpan) =
            c • (⟨x, hx⟩ : F.valueSpan) := rfl
        rw [hcx, map_smul, hx', smul_zero]
  have hj := hell (F.valueBasis j) (F.valueBasis j).property
  have hj' : (∑ x, if j = x then g x else 0) = 0 := by
    simpa only [ell, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, F.valueBasis.repr_self_apply, mul_ite, mul_one, mul_zero]
      using hj
  have hsum : (∑ x, if j = x then g x else 0) = g j := by
    classical
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hbj
      simp [Ne.symm hbj]
    · simp
  rwa [hsum] at hj'
/-- The real first-coefficient threshold strengthened by the actual effective rank. -/
@[expose] def effectiveCoefficientBound (F : HolomorphicWeakVectorForm D k) : ℝ :=
  ((k : ℝ) + F.effectiveRank - 1) / 12
/-- A coefficient witnessing the effective-rank threshold. -/
@[expose] def HasEffectiveBoundedCoefficient (F : HolomorphicWeakVectorForm D k) : Prop :=
  ∃ i n, F.coeff i n ≠ 0 ∧ D.exponent i n ≤ F.effectiveCoefficientBound
theorem lower_le_of_coeff_ne_zero (F : HolomorphicWeakVectorForm D k) {i : Fin d} {n : ℤ}
    (hcoeff : F.coeff i n ≠ 0) : D.lower i ≤ n := by
  by_contra h
  exact hcoeff (F.coeff_eq_zero_of_lt i n (lt_of_not_ge h))
/-- The effective-rank bound is no larger than the ambient-rank cutoff used by the finite window. -/
theorem index_le_upper_of_exponent_le_effectiveBound (F : HolomorphicWeakVectorForm D k)
    {i : Fin d} {n : ℤ} (h : D.exponent i n ≤ F.effectiveCoefficientBound) :
    n ≤ D.upper k i := by
  rw [NormalizedCuspData.upper, Int.le_floor]
  have hs : (F.effectiveRank : ℝ) ≤ d := by
    exact_mod_cast F.effectiveRank_le
  simp only [NormalizedCuspData.exponent, effectiveCoefficientBound] at h
  push_cast
  linarith
/-- Any nonzero coefficient satisfying the sharp effective-rank bound occurs in the stated finite
ambient window. -/
theorem coeff_mem_window_of_effectiveBound (F : HolomorphicWeakVectorForm D k)
    {i : Fin d} {n : ℤ} (hcoeff : F.coeff i n ≠ 0)
    (hbound : D.exponent i n ≤ F.effectiveCoefficientBound) :
    n ∈ D.componentWindow k i := by
  exact D.mem_componentWindow.mpr
    ⟨F.lower_le_of_coeff_ne_zero hcoeff, F.index_le_upper_of_exponent_le_effectiveBound hbound⟩
/-- Restriction of the actual coefficient array to the uniform finite window. -/
@[expose] def window (F : HolomorphicWeakVectorForm D k) : D.WindowCoefficients k :=
  fun a ↦ F.coeff a.1 a.2
@[simp]
theorem window_apply (F : HolomorphicWeakVectorForm D k) (a : D.WindowIndex k) :
    F.window a = F.coeff a.1 a.2 := rfl
/-- The native finite coefficient window as a complex-linear map on actual weak forms. -/
@[expose] def windowLinearMap : HolomorphicWeakVectorForm D k →ₗ[ℂ] D.WindowCoefficients k where
  toFun := window
  map_add' F G := by funext a; rfl
  map_smul' c F := by funext a; rfl
@[simp]
theorem windowLinearMap_apply (F : HolomorphicWeakVectorForm D k) :
    windowLinearMap F = F.window := rfl
/-- Equality of the finite windows means equality at every retained component/exponent pair. -/
theorem window_eq_iff (F G : HolomorphicWeakVectorForm D k) :
    F.window = G.window ↔
      ∀ i n, n ∈ D.componentWindow k i → F.coeff i n = G.coeff i n := by
  constructor
  · intro h i n hn
    have := congrFun h ⟨i, ⟨n, hn⟩⟩
    exact this
  · intro h
    funext a
    exact h a.1 a.2 a.2.property
/-- Once the effective first-coefficient theorem is supplied, equality of the finite windows forces
equality of the actual functions.  The final endpoint below supplies this premise from the
Wronskian/Sturm argument; this lemma isolates the exact subtraction argument. -/
theorem toFun_eq_of_window_eq_of_effectiveBound
    (hbound : ∀ H : HolomorphicWeakVectorForm D k,
      H.toFun ≠ 0 → H.HasEffectiveBoundedCoefficient)
    (F G : HolomorphicWeakVectorForm D k) (hwindow : F.window = G.window) :
    F.toFun = G.toFun := by
  by_contra hFG
  have hsub : (sub F G).toFun ≠ 0 := by
    intro hzero
    apply hFG
    funext τ
    have hτ := congrFun hzero τ
    simpa only [sub_apply, Pi.zero_apply, sub_eq_zero] using hτ
  obtain ⟨i, n, hcoeff, hle⟩ := hbound (sub F G) hsub
  have hmem := (sub F G).coeff_mem_window_of_effectiveBound hcoeff hle
  have heq := (F.window_eq_iff G).mp hwindow i n hmem
  exact hcoeff (by simpa only [sub_coeff, sub_eq_zero] using heq)
/-- The effective first-coefficient bound makes the native finite coefficient map injective. -/
theorem windowLinearMap_injective_of_effectiveBound
    (hbound : ∀ H : HolomorphicWeakVectorForm D k,
      H.toFun ≠ 0 → H.HasEffectiveBoundedCoefficient) :
    Function.Injective (windowLinearMap (D := D) (k := k)) := by
  intro F G hFG
  exact F.ext_toFun G <| F.toFun_eq_of_window_eq_of_effectiveBound hbound G hFG
/-- Finite-dimensionality of the actual weak-form space, with no congruence-kernel input. -/
theorem finiteDimensional_of_effectiveBound
    (hbound : ∀ H : HolomorphicWeakVectorForm D k,
      H.toFun ≠ 0 → H.HasEffectiveBoundedCoefficient) :
    Module.Finite ℂ (HolomorphicWeakVectorForm D k) :=
  Module.Finite.of_injective windowLinearMap
    (windowLinearMap_injective_of_effectiveBound hbound)
/-- The explicit dimension bound is the number of retained component/exponent coordinates. -/
theorem finrank_le_card_windowIndex_of_effectiveBound
    (hbound : ∀ H : HolomorphicWeakVectorForm D k,
      H.toFun ≠ 0 → H.HasEffectiveBoundedCoefficient) :
    Module.finrank ℂ (HolomorphicWeakVectorForm D k) ≤ Fintype.card (D.WindowIndex k) := by
  letI := finiteDimensional_of_effectiveBound hbound
  rw [← Module.finrank_pi ℂ]
  exact windowLinearMap.finrank_le_finrank_of_injective
    (windowLinearMap_injective_of_effectiveBound hbound)
/-- Corresponding finite-window recognition of the zero actual function. -/
theorem toFun_eq_zero_of_window_eq_zero_of_effectiveBound
    (hbound : ∀ H : HolomorphicWeakVectorForm D k,
      H.toFun ≠ 0 → H.HasEffectiveBoundedCoefficient)
    (F : HolomorphicWeakVectorForm D k) (hwindow : F.window = (zero D k).window) :
    F.toFun = 0 := by
  change F.toFun = (zero D k).toFun
  exact F.toFun_eq_of_window_eq_of_effectiveBound hbound (zero D k) hwindow
/-- In a component whose upper bound lies below its lower cutoff, the retained window is empty. -/
theorem window_component_vacuous (F : HolomorphicWeakVectorForm D k) {i : Fin d}
    (h : D.upper k i < D.lower i) :
    ∀ n, n ∈ D.componentWindow k i → F.coeff i n = 0 := by
  intro n hn
  rw [D.componentWindow_eq_empty h] at hn
  simp at hn
end HolomorphicWeakVectorForm


end
end TauCetiRoadmap.ModularCovariantDifferentialEquations
