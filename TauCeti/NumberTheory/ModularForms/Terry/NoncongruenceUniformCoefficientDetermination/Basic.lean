/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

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
instance : CoeFun (HolomorphicWeakVectorForm D k) fun _ ↦ ℍ → Fin d → ℂ :=
  ⟨HolomorphicWeakVectorForm.toFun⟩
/-- Absolute summability at each positive height follows from pointwise cusp reconstruction. -/
theorem normal_convergence (F : HolomorphicWeakVectorForm D k) (i : Fin d)
    (y₀ : ℝ) (hy₀ : 0 < y₀) :
    Summable fun n : ℤ ↦ ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * D.exponent i n * y₀) := by
  let τ : ℍ := ⟨(y₀ : ℂ) * Complex.I, by simpa using hy₀⟩
  have hτ : τ.im = y₀ := by simp [τ]
  refine (F.hasSum_expansion i τ).summable.norm.congr fun n ↦ ?_
  rw [norm_mul, mul_assoc (2 * Real.pi * Complex.I), Complex.norm_exp_two_pi_mul_I_mul]
  congr 2
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    UpperHalfPlane.coe_im, hτ]
  ring

/-- The zero weak vector-valued form, including its actual zero coefficient expansion. -/
@[expose] def zero (D : NormalizedCuspData d) (k : ℤ) : HolomorphicWeakVectorForm D k where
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
  coeff_eq_zero_of_lt _ _ _ := rfl
  hasSum_expansion i τ := by
    simpa only [Pi.zero_apply, zero_mul, map_zero] using hasSum_zero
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
  let series (H : HolomorphicWeakVectorForm D k) (x : AddCircle (1 : ℝ)) : ℂ :=
    ∑' m : ℤ, AddCircle.fourier m x • H.horizontalFourierCoeff i m
  have hseries : series F = series G := by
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
      simp only [series]
      rw [(hsum F).tsum_eq, (hsum G).tsum_eq, hfun]
  have hcoeff (H : HolomorphicWeakVectorForm D k) :
      AddCircle.fourierCoeff (series H) = H.horizontalFourierCoeff i :=
    AddCircle.fourierCoeff_tsum_fourier_smul (H.summable_norm_horizontalFourierCoeff i)
  have hc := congrFun ((hcoeff F).symm.trans
    ((congrArg (AddCircle.fourierCoeff (T := (1 : ℝ))) hseries).trans (hcoeff G))) n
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
  push Not at h
  exact hF (F.toFun_eq_zero_of_coeff_eq_zero h)
/-- Actual pointwise covariance in vector form, extracted from the componentwise slash law. -/
theorem act_value_eq_smul (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) (τ : ℍ) :
    D.ρ γ (F τ) = denom γ τ ^ (-k) • F (γ • τ) := by
  apply D.cuspBasis.injective
  funext i
  have hi := congrFun (F.slash_covariant γ i) τ
  simpa only [ModularForm.SL_slash_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    using hi.symm
/-- The span of actual values is stable under the given full-group representation. -/
theorem act_mem_valueSpan (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ))
    {v : Fin d → ℂ} (hv : v ∈ Submodule.span ℂ (Set.range F.toFun)) :
    D.ρ γ v ∈ Submodule.span ℂ (Set.range F.toFun) := by
  let U := Submodule.span ℂ (Set.range F.toFun)
  have hstable : U ≤ U.comap (D.ρ γ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, rfl⟩
    change D.ρ γ (F τ) ∈ U
    rw [F.act_value_eq_smul]
    exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self (γ • τ)))
  exact hstable hv
/-- The representation on the span of the actual values of the form. -/
def valueRepresentation (F : HolomorphicWeakVectorForm D k) :
    Representation ℂ SL(2, ℤ) (Submodule.span ℂ (Set.range F.toFun)) :=
  D.ρ.subrepresentation _ fun γ _ hv ↦ F.act_mem_valueSpan γ hv
/-- The determinant character of the representation on the value span. -/
def determinantCharacter (F : HolomorphicWeakVectorForm D k) : SL(2, ℤ) →* ℂˣ :=
  (LinearMap.det.comp F.valueRepresentation).toHomUnits
/-- The effective rank `s`, namely the dimension of the actual value span. -/
@[expose] def effectiveRank (F : HolomorphicWeakVectorForm D k) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range F.toFun))
theorem effectiveRank_le (F : HolomorphicWeakVectorForm D k) : F.effectiveRank ≤ d := by
  calc
    Module.finrank ℂ (Submodule.span ℂ (Set.range F.toFun)) ≤ Module.finrank ℂ (Fin d → ℂ) :=
      Submodule.finrank_le _
    _ = d := by rw [Module.finrank_pi, Fintype.card_fin]
/-- Effective rank zero is exactly the zero actual function, including the separate zero-carrier
case `d = 0`. -/
theorem effectiveRank_eq_zero_iff (F : HolomorphicWeakVectorForm D k) :
    F.effectiveRank = 0 ↔ F.toFun = 0 := by
  constructor
  · intro h
    have hspan : Submodule.span ℂ (Set.range F.toFun) = ⊥ := Submodule.finrank_eq_zero.mp h
    funext τ
    have hmem : F τ ∈ Submodule.span ℂ (Set.range F.toFun) :=
      Submodule.subset_span (Set.mem_range_self τ)
    rw [hspan, Submodule.mem_bot] at hmem
    exact hmem
  · intro h
    apply Submodule.finrank_eq_zero.mpr
    simp [h]
theorem effectiveRank_pos_of_toFun_ne_zero (F : HolomorphicWeakVectorForm D k)
    (hF : F.toFun ≠ 0) : 0 < F.effectiveRank := by
  exact Nat.pos_of_ne_zero fun h ↦ hF (F.effectiveRank_eq_zero_iff.mp h)
/-- A basis of the finite-dimensional actual value span. -/
def valueBasis (F : HolomorphicWeakVectorForm D k) :
    Module.Basis (Fin F.effectiveRank) ℂ (Submodule.span ℂ (Set.range F.toFun)) :=
  Module.finBasis ℂ _
/-- The independent scalar coordinate functions of `F` in a basis of its actual value span. -/
@[expose] def scalarCoordinate (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) : ℍ → ℂ :=
  fun τ ↦ F.valueBasis.coord i ⟨F τ, Submodule.subset_span (Set.mem_range_self τ)⟩
/-- A linear extension of a value-span coordinate to the ambient coordinate space.  Its choice is
irrelevant on actual values, and it lets holomorphy be inherited from the component functions. -/
def scalarCoordinateExtension (F : HolomorphicWeakVectorForm D k) (i : Fin F.effectiveRank) :
    (Fin d → ℂ) →ₗ[ℂ] ℂ :=
  Classical.choose (F.valueBasis.coord i).exists_extend
theorem scalarCoordinateExtension_comp_subtype (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) :
    (F.scalarCoordinateExtension i).comp (Submodule.span ℂ (Set.range F.toFun)).subtype =
      F.valueBasis.coord i :=
  Classical.choose_spec (F.valueBasis.coord i).exists_extend
theorem scalarCoordinate_eq_extension (F : HolomorphicWeakVectorForm D k)
    (i : Fin F.effectiveRank) (τ : ℍ) :
    F.scalarCoordinate i τ = F.scalarCoordinateExtension i (F τ) := by
  have h := DFunLike.congr_fun (F.scalarCoordinateExtension_comp_subtype i)
    ⟨F τ, Submodule.subset_span (Set.mem_range_self τ)⟩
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
  LinearMap.toMatrix F.valueBasis F.valueBasis (F.valueRepresentation γ)
/-- The actual scalar coordinates transform by the restricted representation matrix. -/
theorem restrictedMatrix_mulVec_scalarCoordinate (F : HolomorphicWeakVectorForm D k)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    Matrix.mulVec (F.restrictedMatrix γ) (fun i ↦ F.scalarCoordinate i τ) =
      fun i ↦ denom γ τ ^ (-k) * F.scalarCoordinate i (γ • τ) := by
  let v (z : ℍ) : Submodule.span ℂ (Set.range F.toFun) :=
    ⟨F z, Submodule.subset_span (Set.mem_range_self z)⟩
  change Matrix.mulVec (F.restrictedMatrix γ) (F.valueBasis.repr (v τ)) =
    fun i ↦ denom γ τ ^ (-k) * (F.valueBasis.repr (v (γ • τ))) i
  rw [restrictedMatrix, LinearMap.toMatrix_mulVec_repr]
  have hvalue : F.valueRepresentation γ (v τ) = denom γ τ ^ (-k) • v (γ • τ) :=
    Subtype.ext (F.act_value_eq_smul γ τ)
  change (fun i ↦ (F.valueBasis.repr (F.valueRepresentation γ (v τ))) i) = _
  rw [hvalue]
  ext i
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, valueBasis]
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
    MonoidHom.coe_toHomUnits, MonoidHom.comp_apply]
/-- The actual vector value is reconstructed from its scalar coordinate family. -/
theorem sum_scalarCoordinate_smul_valueBasis (F : HolomorphicWeakVectorForm D k) (τ : ℍ) :
    ∑ i, F.scalarCoordinate i τ • F.valueBasis i =
      ⟨F τ, Submodule.subset_span (Set.mem_range_self τ)⟩ :=
  F.valueBasis.sum_repr _

/-- The scalar coordinate functions are linearly independent because the actual values
generate their ambient span. -/
theorem scalarCoordinate_linearIndependent (F : HolomorphicWeakVectorForm D k) :
    LinearIndependent ℂ F.scalarCoordinate := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg j
  let U := Submodule.span ℂ (Set.range F.toFun)
  let v (τ : ℍ) : U := ⟨F τ, Submodule.subset_span (Set.mem_range_self τ)⟩
  let ell : U →ₗ[ℂ] ℂ := ∑ i, g i • F.valueBasis.coord i
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    (U.span_range_subtype_eq_top_iff fun τ ↦ (v τ).property).mpr rfl
  have hell0 : ell = 0 := by
    apply LinearMap.ext_on_range hspan
    intro τ
    simpa only [ell, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, v,
      scalarCoordinate, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, LinearMap.zero_apply]
      using congrFun hg τ
  exact Fintype.linearIndependent_iff.mp F.valueBasis.linearIndependent_coord g hell0 j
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
  have := finiteDimensional_of_effectiveBound hbound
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
end HolomorphicWeakVectorForm


end
end TauCetiRoadmap.ModularCovariantDifferentialEquations
