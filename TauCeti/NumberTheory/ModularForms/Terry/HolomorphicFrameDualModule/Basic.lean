/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Modular
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Analytic dual frames and vector-valued weak forms

A `HolomorphicFrame` is a matrix-valued holomorphic function `Φ` on the upper half-plane with
nowhere-vanishing determinant. Its contragredient frame `Φ.dual τ = (Φ τ)⁻¹ᵀ` is again a
holomorphic frame, `Φ.dualFrame`, whose own dual is `Φ`. The dual frame is the inverse transpose,
never the conjugate transpose.

A `WeakFrame` of weight `k` additionally transforms by a matrix representation `ρ` of `SL₂(ℤ)` and
has exponential growth at every cusp. A `VectorWeakForm d w σ` is a vector-valued function with
holomorphic components of exponential growth at every cusp that transforms with weight `w` by the
matrix action `σ`; the covariant weak forms of `Φ` are those of weight `k` for `ρ`, and its
contragredient weak forms those of weight `-k` for `γ ↦ (ρ γ)⁻¹ᵀ`, that is the covariant weak forms
of `Φ.dualFrame`. The frame coordinates `(Φ τ)⁻¹ F τ` of a covariant weak form are level-one weak
forms of weight zero as soon as the dual frame grows at most exponentially at every cusp
(`WeakFrame.DualGrowth`).

That growth condition is derived from an analytic cusp factorization
`Φ τ = diag(exp (2πi λ τ)) H(q)`, `q = exp (2πiτ)`, with `H` analytic at `0` and `H(0)` invertible
(`CuspFactorization.dualGrowth`). The Taylor coefficients of `H⁻¹` and their common disc of
convergence with those of `H` are derived from analytic matrix inversion; they are not extra cusp
assumptions.
-/

public noncomputable section

open Complex Filter Function Matrix Polynomial
open scoped ENNReal Manifold Matrix Matrix.Norms.Operator MatrixGroups ModularForm Topology
  UpperHalfPlane

namespace TauCeti.Terry

/-- A function on `ℍ` that is holomorphic and grows at most exponentially at every cusp after the
weight-`w` slash action is a weak form for the trivial group. -/
private theorem isWeakForm_bot {w : ℤ} {f : ℍ → ℂ} (hf : MDiff f)
    (hgrowth : ∀ g : SL(2, ℤ), ∃ C : ℝ,
      (f ∣[w] g) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    IsWeakForm ⊥ w f :=
  ⟨hf, fun γ hγ ↦ by rw [Subgroup.mem_bot.mp hγ, SlashAction.slash_one], hgrowth⟩

/-- A finite sum of weak forms of the same weight is a weak form. -/
private theorem isWeakForm_sum {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {ι : Type*} (s : Finset ι)
    {f : ι → ℍ → ℂ} (hf : ∀ a, IsWeakForm Γ w (f a)) :
    IsWeakForm Γ w fun τ ↦ ∑ a ∈ s, f a τ := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction f (IsWeakForm Γ w) (fun _ _ ↦ IsWeakForm.add) isWeakForm_zero
      fun a _ ↦ hf a

/-- If `M = c • (R * A)` is invertible, then `M⁻¹ (c • R v) = A⁻¹ v`: this is how frame
coordinates cancel the automorphy factor and the representation. -/
private theorem inv_mulVec_smul_mulVec {d : ℕ} {M R A : Matrix (Fin d) (Fin d) ℂ} {c : ℂ}
    (v : Fin d → ℂ) (hM : M = c • (R * A)) (hMdet : M.det ≠ 0) :
    M⁻¹ *ᵥ (c • (R *ᵥ v)) = A⁻¹ *ᵥ v := by
  have hAdet : A.det ≠ 0 := fun hA ↦ hMdet (by rw [hM, det_smul, det_mul, hA, mul_zero, mul_zero])
  have hv : c • (R *ᵥ v) = M *ᵥ (A⁻¹ *ᵥ v) := by
    rw [mulVec_mulVec, hM, smul_mul_assoc, mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAdet), mul_one, smul_mulVec]
  rw [hv, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet), one_mulVec]

/-- A holomorphic matrix frame on the upper half-plane: entrywise holomorphic with nowhere-vanishing
determinant. -/
structure HolomorphicFrame (d : ℕ) where
  /-- The matrix-valued frame. -/
  toFun : ℍ → Matrix (Fin d) (Fin d) ℂ
  /-- Every matrix entry is holomorphic on the upper half-plane. -/
  mdifferentiable_entry : ∀ i j, MDiff fun τ ↦ toFun τ i j
  /-- The determinant has no zero in the upper half-plane. -/
  det_ne_zero : ∀ τ, (toFun τ).det ≠ 0

namespace HolomorphicFrame

variable {d : ℕ} (Φ : HolomorphicFrame d)

/-- The contragredient frame `τ ↦ (Φ τ)⁻¹ᵀ`, the inverse transpose; it involves no complex
conjugation. -/
@[expose] def dual (τ : ℍ) : Matrix (Fin d) (Fin d) ℂ := (Φ.toFun τ)⁻¹ᵀ

/-- The entries of the inverse of a holomorphic frame are holomorphic. -/
theorem inv_mdifferentiable_entry (i j : Fin d) : MDiff fun τ ↦ (Φ.toFun τ)⁻¹ i j := by
  have hM (a b : Fin d) : ContDiffOn ℂ 1 (fun z ↦ Φ.toFun (UpperHalfPlane.ofComplex z) a b)
      {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (Φ.mdifferentiable_entry a b)).contDiffOn
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  exact UpperHalfPlane.mdifferentiable_iff.mpr <|
    (ContDiffOn.matrix_inv_apply hM (fun z _ ↦ Φ.det_ne_zero _) i j).differentiableOn one_ne_zero

/-- The contragredient frame, as a holomorphic frame. -/
@[expose] def dualFrame : HolomorphicFrame d where
  toFun := Φ.dual
  mdifferentiable_entry i j := Φ.inv_mdifferentiable_entry j i
  det_ne_zero τ := by
    rw [dual, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (Φ.det_ne_zero τ)

/-- Taking the contragredient frame is involutive. -/
@[simp]
theorem dual_dualFrame : Φ.dualFrame.dual = Φ.toFun := by
  funext τ
  change ((Φ.toFun τ)⁻¹ᵀ)⁻¹ᵀ = Φ.toFun τ
  rw [transpose_nonsing_inv, transpose_transpose,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Φ.det_ne_zero τ))]

end HolomorphicFrame

/-- A weight-`k` frame covariant for a matrix representation `ρ` of `SL₂(ℤ)`,
`Φ (γ • τ) = (cτ + d)ᵏ ρ(γ) Φ(τ)`, whose entries grow at most exponentially at every cusp. -/
structure WeakFrame (d : ℕ) (k : ℤ) extends HolomorphicFrame d where
  /-- The matrix representation. -/
  rho : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ
  /-- The covariance law of the frame. -/
  transform : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    toFun (γ • τ) = UpperHalfPlane.denom γ τ ^ k • (rho γ * toFun τ)
  /-- Every entry grows at most exponentially at every cusp. -/
  exists_isBigO_exp : ∀ (i j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
    ((fun τ ↦ toFun τ i j) ∣[k] g) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im)

namespace WeakFrame

variable {d : ℕ} {k : ℤ} (Φ : WeakFrame d k)

/-- Every representation matrix is invertible, since both frame determinants and the automorphy
factor are nonzero. -/
theorem rho_det_ne_zero (γ : SL(2, ℤ)) : (Φ.rho γ).det ≠ 0 := by
  intro hρ
  have hdet := congrArg det (Φ.transform γ UpperHalfPlane.I)
  rw [det_smul, det_mul, hρ, zero_mul, mul_zero] at hdet
  exact Φ.det_ne_zero _ hdet

/-- The contragredient frame transforms with weight `-k` by the contragredient representation
`γ ↦ (ρ γ)⁻¹ᵀ`. -/
theorem dual_transform (γ : SL(2, ℤ)) (τ : ℍ) :
    Φ.dual (γ • τ) = UpperHalfPlane.denom γ τ ^ (-k) • ((Φ.rho γ)⁻¹ᵀ * Φ.dual τ) := by
  have hprod : IsUnit (Φ.rho γ * Φ.toFun τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (Φ.rho_det_ne_zero γ) (Φ.det_ne_zero τ))
  let _ : Invertible (UpperHalfPlane.denom γ τ ^ k) :=
    invertibleOfNonzero (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero γ τ))
  rw [HolomorphicFrame.dual, Φ.transform, inv_smul _ _ hprod, Matrix.mul_inv_rev]
  simp [HolomorphicFrame.dual, transpose_mul, _root_.zpow_neg]

/-- The contragredient frame grows at most exponentially at every cusp. This is the hypothesis
under which frame coordinates are weak forms; it follows from a cusp factorization
(`CuspFactorization.dualGrowth`). -/
@[expose] def DualGrowth : Prop :=
  ∀ (i j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
    ((fun τ ↦ Φ.dual τ i j) ∣[-k] g) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im)

/-- The contragredient frame of a weak frame whose dual grows at most exponentially: a weak frame
of weight `-k` for the contragredient representation. -/
abbrev dualFrame (h : Φ.DualGrowth) : WeakFrame d (-k) where
  toHolomorphicFrame := Φ.toHolomorphicFrame.dualFrame
  rho γ := (Φ.rho γ)⁻¹ᵀ
  transform := Φ.dual_transform
  exists_isBigO_exp := h

/-- The contragredient of the contragredient frame is the frame itself, so its growth is that of
the frame. -/
theorem dualGrowth_dualFrame (h : Φ.DualGrowth) : (Φ.dualFrame h).DualGrowth := by
  intro i j g
  change ∃ C : ℝ, ((fun τ ↦ Φ.toHolomorphicFrame.dualFrame.dual τ i j) ∣[-(-k)] g) =O[
    UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im)
  rw [HolomorphicFrame.dual_dualFrame, neg_neg]
  exact Φ.exists_isBigO_exp i j g

/-- Multiplying a vector of weight-zero weak forms for the trivial group by the frame gives
components that are weight-`k` weak forms for the trivial group. -/
theorem isWeakForm_bot_mulVec {v : ℍ → Fin d → ℂ} (hv : ∀ a, IsWeakForm ⊥ 0 fun τ ↦ v τ a)
    (i : Fin d) : IsWeakForm ⊥ k fun τ ↦ (Φ.toFun τ *ᵥ v τ) i :=
  isWeakForm_sum (f := fun a τ ↦ Φ.toFun τ i a * v τ a) Finset.univ fun a ↦ by
    simpa only [add_zero, Pi.mul_def] using
      (isWeakForm_bot (Φ.mdifferentiable_entry i a) (Φ.exists_isBigO_exp i a)).mul (hv a)

end WeakFrame

/-- A vector-valued weak form of weight `w` for the matrix action `σ`: a function with holomorphic
components satisfying `F (γ • τ) = (cτ + d)ʷ σ(γ) F(τ)`, every component of which grows at most
exponentially at every cusp. -/
@[ext]
structure VectorWeakForm (d : ℕ) (w : ℤ) (σ : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ) where
  /-- The vector-valued function. -/
  toFun : ℍ → Fin d → ℂ
  /-- Every component is holomorphic on the upper half-plane. -/
  mdifferentiable_entry : ∀ i, MDiff fun τ ↦ toFun τ i
  /-- The weight-`w` transformation law for the matrix action `σ`. -/
  transform : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    toFun (γ • τ) = UpperHalfPlane.denom γ τ ^ w • (σ γ *ᵥ toFun τ)
  /-- Every component grows at most exponentially at every cusp. -/
  exists_isBigO_exp : ∀ (i : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
    ((fun τ ↦ toFun τ i) ∣[w] g) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im)

/-- Every component of a vector-valued weak form is a weak form for the trivial group. -/
theorem VectorWeakForm.isWeakForm_bot {d : ℕ} {w : ℤ} {σ : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ}
    (F : VectorWeakForm d w σ) (i : Fin d) : IsWeakForm ⊥ w fun τ ↦ F.toFun τ i :=
  TauCeti.Terry.isWeakForm_bot (F.mdifferentiable_entry i) (F.exists_isBigO_exp i)

/-- The covariant weak forms of a frame: weight `k` and the representation of the frame. -/
abbrev CovariantWeakForm {d : ℕ} {k : ℤ} (Φ : WeakFrame d k) :=
  VectorWeakForm d k Φ.rho

/-- The contragredient weak forms of a frame: weight `-k` and the contragredient representation.
These are the covariant weak forms of `Φ.dualFrame h`, definitionally. -/
abbrev DualWeakForm {d : ℕ} {k : ℤ} (Φ : WeakFrame d k) :=
  VectorWeakForm d (-k) fun γ ↦ (Φ.rho γ)⁻¹ᵀ

namespace CovariantWeakForm

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (F : CovariantWeakForm Φ)

/-- The coordinates `Φ(τ)⁻¹ F(τ)` of a covariant weak form in the frame. For the contragredient
frame they are the bilinear pairings `Φ(τ)ᵀ G(τ)`. -/
@[expose] def coordinates (τ : ℍ) : Fin d → ℂ := (Φ.toFun τ)⁻¹ *ᵥ F.toFun τ

/-- The automorphy factor and the representation cancel in the frame coordinates. -/
theorem coordinates_smul (γ : SL(2, ℤ)) (τ : ℍ) : F.coordinates (γ • τ) = F.coordinates τ := by
  rw [coordinates, coordinates, F.transform]
  exact inv_mulVec_smul_mulVec _ (Φ.transform γ τ) (Φ.det_ne_zero _)

/-- If the contragredient frame grows at most exponentially, every frame coordinate of a covariant
weak form is a level-one weak form of weight zero. -/
theorem isWeakForm_coordinates (h : Φ.DualGrowth) (i : Fin d) :
    IsWeakForm ⊤ 0 fun τ ↦ F.coordinates τ i := by
  have hterm (a : Fin d) : IsWeakForm ⊥ 0 fun τ ↦ (Φ.toFun τ)⁻¹ i a * F.toFun τ a := by
    have hinv : IsWeakForm ⊥ (-k) fun τ ↦ (Φ.toFun τ)⁻¹ i a :=
      isWeakForm_bot (Φ.inv_mdifferentiable_entry i a) (h a i)
    simpa only [neg_add_cancel, Pi.mul_def] using hinv.mul (F.isWeakForm_bot a)
  refine (isWeakForm_sum Finset.univ hterm).of_slash_eq fun γ _ ↦ ?_
  rw [ModularForm.SL_slash_zero]
  funext τ
  exact congrFun (F.coordinates_smul γ τ) i

end CovariantWeakForm

/-- An analytic cusp gauge `H`, with `H(0)` invertible. The Taylor coefficients of `H⁻¹` are
derived below. -/
structure CuspGauge (d : ℕ) where
  /-- The matrix-valued cusp gauge. -/
  gauge : ℂ → Matrix (Fin d) (Fin d) ℂ
  /-- Analyticity at the cusp coordinate `q = 0`. -/
  analyticAt_gauge : AnalyticAt ℂ gauge 0
  /-- The constant matrix is invertible. -/
  gauge_zero_isUnit : IsUnit (gauge 0)

namespace CuspGauge

variable {d : ℕ} (g : CuspGauge d)

/-- A power series of the gauge at `0`, chosen from its analyticity. -/
def gaugeSeries : FormalMultilinearSeries ℂ ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  Classical.choose g.analyticAt_gauge

/-- The gauge has the power series `gaugeSeries` at `0`. -/
theorem hasFPowerSeriesAt_gauge : HasFPowerSeriesAt g.gauge g.gaugeSeries 0 :=
  Classical.choose_spec g.analyticAt_gauge

/-- The matrix inverse of the gauge. -/
def inverseGauge (q : ℂ) : Matrix (Fin d) (Fin d) ℂ := Ring.inverse (g.gauge q)

/-- Analytic matrix inversion gives an analytic inverse gauge at the cusp. -/
theorem analyticAt_inverseGauge : AnalyticAt ℂ g.inverseGauge 0 := by
  have hinv : AnalyticAt ℂ (Ring.inverse : Matrix (Fin d) (Fin d) ℂ → _) (g.gauge 0) :=
    analyticAt_inverse (𝕜 := ℂ) g.gauge_zero_isUnit.unit
  exact hinv.comp g.analyticAt_gauge

/-- A power series of the inverse gauge at `0`, chosen from its analyticity. -/
def inverseSeries : FormalMultilinearSeries ℂ ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  Classical.choose g.analyticAt_inverseGauge

/-- The inverse gauge has the power series `inverseSeries` at `0`. -/
theorem hasFPowerSeriesAt_inverseGauge : HasFPowerSeriesAt g.inverseGauge g.inverseSeries 0 :=
  Classical.choose_spec g.analyticAt_inverseGauge

/-- The power series of `H` and `H⁻¹` converge on a common positive ball, on which `H` is
invertible. -/
theorem exists_common_ball :
    ∃ r : ℝ≥0∞, 0 < r ∧
      HasFPowerSeriesOnBall g.gauge g.gaugeSeries 0 r ∧
      HasFPowerSeriesOnBall g.inverseGauge g.inverseSeries 0 r ∧
      ∀ q ∈ Metric.eball (0 : ℂ) r, IsUnit (g.gauge q) := by
  obtain ⟨rA, hA⟩ := g.hasFPowerSeriesAt_gauge
  obtain ⟨rB, hB⟩ := g.hasFPowerSeriesAt_inverseGauge
  have hpre : g.gauge ⁻¹' {M : Matrix (Fin d) (Fin d) ℂ | IsUnit M} ∈ 𝓝 0 :=
    g.analyticAt_gauge.continuousAt (Units.nhds g.gauge_zero_isUnit.unit)
  obtain ⟨rU, hrU, hU⟩ := EMetric.mem_nhds_iff.mp hpre
  refine ⟨min rA (min rB rU), by simp [hA.r_pos, hB.r_pos, hrU],
    hA.mono (by simp [hA.r_pos, hB.r_pos, hrU]) (by simp),
    hB.mono (by simp [hA.r_pos, hB.r_pos, hrU]) (by simp), ?_⟩
  intro q hq
  exact hU (Metric.eball_subset_eball (min_le_right _ _ |>.trans (min_le_right _ _)) hq)

/-- The inverse expansion starts with the inverse of the constant coefficient. -/
@[simp]
theorem inverseSeries_coeff_zero :
    g.inverseSeries.coeff 0 = Ring.inverse (g.gaugeSeries.coeff 0) :=
  (g.hasFPowerSeriesAt_inverseGauge.coeff_zero _).trans
    (congrArg Ring.inverse (g.hasFPowerSeriesAt_gauge.coeff_zero _)).symm

private theorem iteratedDeriv_eq_factorial_smul_coeff {f : ℂ → Matrix (Fin d) (Fin d) ℂ}
    {p : FormalMultilinearSeries ℂ ℂ (Matrix (Fin d) (Fin d) ℂ)} (hf : HasFPowerSeriesAt f p 0)
    (n : ℕ) : iteratedDeriv n f 0 = n.factorial • p.coeff n := by
  obtain ⟨r, hr⟩ := hf
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (hr.factorial_smul (1 : ℂ) n).symm

/-- The Taylor coefficients of `H` and `H⁻¹` satisfy the Cauchy convolution identity of
`H H⁻¹ = 1`. -/
theorem sum_coeff_mul_inverseSeries_coeff (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g.gaugeSeries.coeff i * g.inverseSeries.coeff (n - i) =
      if n = 0 then 1 else 0 := by
  obtain ⟨r, hr, -, -, hunit⟩ := g.exists_common_ball
  have hprod : (fun q ↦ g.gauge q * g.inverseGauge q) =ᶠ[𝓝 0]
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    filter_upwards [Metric.eball_mem_nhds 0 hr] with q hq
    exact Ring.mul_inverse_cancel _ (hunit q hq)
  have hderiv := hprod.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_mul g.analyticAt_gauge.contDiffAt
    g.analyticAt_inverseGauge.contDiffAt] at hderiv
  simp_rw [iteratedDeriv_eq_factorial_smul_coeff g.hasFPowerSeriesAt_gauge,
    iteratedDeriv_eq_factorial_smul_coeff g.hasFPowerSeriesAt_inverseGauge] at hderiv
  rw [iteratedDeriv_const] at hderiv
  have hscaled :
      (∑ i ∈ Finset.range (n + 1),
        n.choose i * (i.factorial • g.gaugeSeries.coeff i) *
          ((n - i).factorial • g.inverseSeries.coeff (n - i))) =
        n.factorial •
          ∑ i ∈ Finset.range (n + 1), g.gaugeSeries.coeff i * g.inverseSeries.coeff (n - i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← nsmul_eq_mul]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_comm (n - i).factorial,
      Nat.choose_mul_factorial_mul_factorial hin]
  have hrhs : (if n = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else 0) =
      n.factorial • (if n = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else 0) := by
    split_ifs with hn
    · simp [hn]
    · simp
  rw [hscaled, hrhs] at hderiv
  ext a b
  exact nsmul_right_injective n.factorial_ne_zero (congrFun (congrFun hderiv a) b)

/-- The recursive formula for the Taylor coefficients of `H⁻¹`, derived from `H H⁻¹ = 1`. -/
theorem inverseSeries_coeff_succ (n : ℕ) :
    g.inverseSeries.coeff (n + 1) = -Ring.inverse (g.gaugeSeries.coeff 0) *
      ∑ r ∈ Finset.range (n + 1), g.gaugeSeries.coeff (r + 1) * g.inverseSeries.coeff (n - r) := by
  have hA : IsUnit (g.gaugeSeries.coeff 0) := by
    rw [show g.gaugeSeries.coeff 0 = g.gauge 0 from g.hasFPowerSeriesAt_gauge.coeff_zero _]
    exact g.gauge_zero_isUnit
  have hconv : g.gaugeSeries.coeff 0 * g.inverseSeries.coeff (n + 1) +
      ∑ r ∈ Finset.range (n + 1), g.gaugeSeries.coeff (r + 1) * g.inverseSeries.coeff (n - r) =
        0 := by
    simpa [Finset.sum_range_succ', Nat.succ_sub_succ_eq_sub, add_comm, add_left_comm, add_assoc]
      using g.sum_coeff_mul_inverseSeries_coeff (n + 1)
  have h := congrArg (Ring.inverse (g.gaugeSeries.coeff 0) * ·) hconv
  simp only [mul_add, ← mul_assoc, Ring.inverse_mul_cancel _ hA, one_mul, mul_zero] at h
  rw [eq_neg_of_add_eq_zero_left h, neg_mul]

end CuspGauge

/-- The diagonal exponential `diag (exp (2πi λᵢ τ))` determined by the exponent vector `λ`. -/
def diagonalExponential {d : ℕ} (lam : Fin d → ℝ) (τ : ℍ) : Matrix (Fin d) (Fin d) ℂ :=
  diagonal fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (lam i : ℂ) * (τ : ℂ))

/-- A cusp factorization of a weak frame: the frame is the diagonal exponential times an analytic
gauge evaluated at the cusp coordinate `q = exp (2πiτ)`. -/
structure CuspFactorization {d : ℕ} {k : ℤ} (Φ : WeakFrame d k) where
  /-- The exponent vector of the representation at the cusp. -/
  lambda : Fin d → ℝ
  /-- The analytic residual gauge. -/
  gauge : CuspGauge d
  /-- The frame factorization. -/
  factorization : ∀ τ, Φ.toFun τ =
    diagonalExponential lambda τ * gauge.gauge (Function.Periodic.qParam 1 (τ : ℂ))

namespace CuspFactorization

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (c : CuspFactorization Φ)

/-- The contragredient frame factors through the inverse diagonal exponential and the inverse
gauge. -/
theorem dual_factorization (τ : ℍ) :
    Φ.dual τ = (diagonalExponential c.lambda τ)⁻¹ᵀ *
      (c.gauge.gauge (Function.Periodic.qParam 1 (τ : ℂ)))⁻¹ᵀ := by
  rw [HolomorphicFrame.dual, c.factorization, Matrix.mul_inv_rev, transpose_mul]

/-- Near the cusp, the frame is the convergent sum of the diagonal exponential times the Taylor
terms of the gauge. -/
theorem exists_hasSum_frame :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ, Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.eball (0 : ℂ) r →
      HasSum (fun n : ℕ ↦ diagonalExponential c.lambda τ *
        (Function.Periodic.qParam 1 (τ : ℂ) ^ n • c.gauge.gaugeSeries.coeff n)) (Φ.toFun τ) := by
  obtain ⟨r, hr, hA, -, -⟩ := c.gauge.exists_common_ball
  refine ⟨r, hr, fun τ hτ ↦ ?_⟩
  rw [c.factorization]
  refine ((hA.hasSum_sub hτ).mul_left (diagonalExponential c.lambda τ)).congr_fun fun n ↦ ?_
  rw [sub_zero]
  exact congrArg _ c.gauge.gaugeSeries.apply_eq_pow_smul_coeff.symm

/-- Near the cusp, the contragredient frame is the convergent sum of the inverse diagonal
exponential times the transposed Taylor terms of the inverse gauge. -/
theorem exists_hasSum_dual :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ : ℍ, Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.eball (0 : ℂ) r →
      HasSum (fun n : ℕ ↦ (diagonalExponential c.lambda τ)⁻¹ᵀ *
        (Function.Periodic.qParam 1 (τ : ℂ) ^ n • (c.gauge.inverseSeries.coeff n)ᵀ))
        (Φ.dual τ) := by
  obtain ⟨r, hr, -, hB, -⟩ := c.gauge.exists_common_ball
  refine ⟨r, hr, fun τ hτ ↦ ?_⟩
  have hsum := (hB.hasSum_sub hτ).matrix_transpose.mul_left (diagonalExponential c.lambda τ)⁻¹ᵀ
  rw [c.dual_factorization τ, nonsing_inv_eq_ringInverse (c.gauge.gauge _)]
  refine hsum.congr_fun fun n ↦ ?_
  rw [sub_zero, ← transpose_smul]
  exact congrArg (fun M ↦ _ * Mᵀ) c.gauge.inverseSeries.apply_eq_pow_smul_coeff.symm

/-- The entries of the contragredient frame in terms of the exponents and the inverse gauge. -/
theorem dual_apply (τ : ℍ) (i j : Fin d) :
    Φ.dual τ i j = Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)) *
      c.gauge.inverseGauge (Function.Periodic.qParam 1 (τ : ℂ)) j i := by
  let v : Fin d → ℂ := fun b ↦ Complex.exp (2 * Real.pi * Complex.I * (c.lambda b : ℂ) * (τ : ℂ))
  have hv : IsUnit v := Pi.isUnit_iff.mpr fun b ↦ isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)
  have hvi : Ring.inverse v i =
      Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)) := by
    rw [eq_inv_of_mul_eq_one_left (congrFun (Ring.inverse_mul_cancel v hv) i), ← Complex.exp_neg]
    congr 1
    ring
  rw [c.dual_factorization τ, diagonalExponential, inv_diagonal, diagonal_transpose,
    diagonal_mul, transpose_apply, nonsing_inv_eq_ringInverse]
  exact congrArg (· * _) hvi

/-- At the cusp `i∞`, the entries of the contragredient frame grow at most exponentially, by the
real exponents and the continuity of the inverse gauge at `0`. -/
private theorem dual_isBigO_exp (c : CuspFactorization Φ) (i j : Fin d) : ∃ C : ℝ,
    (fun τ ↦ Φ.dual τ i j) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  have hinv : Tendsto (fun τ : ℍ ↦ c.gauge.inverseGauge (Function.Periodic.qParam 1 (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 (c.gauge.inverseGauge 0)) :=
    c.gauge.analyticAt_inverseGauge.continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have hentry : (fun τ : ℍ ↦ c.gauge.inverseGauge (Function.Periodic.qParam 1 (τ : ℂ)) j i) =O[
      UpperHalfPlane.atImInfty] fun _ ↦ (1 : ℝ) :=
    (((continuous_id.matrix_elem j i).tendsto _).comp hinv).isBigO_one ℝ
  have hexp : (fun τ : ℍ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ))) =O[
        UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (2 * Real.pi * c.lambda i * τ.im) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ ?_)
    rw [one_mul, Complex.norm_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    norm_num [Complex.mul_re]
  refine ⟨2 * Real.pi * c.lambda i, (hexp.mul hentry).congr (fun τ ↦ (c.dual_apply τ i j).symm)
    fun τ ↦ mul_one _⟩

/-- **The contragredient frame grows at most exponentially at every cusp.** No growth of the
inverse frame is assumed: covariance reduces it to the cusp `i∞`, where it follows from the cusp
factorization. -/
theorem dualGrowth (c : CuspFactorization Φ) : Φ.DualGrowth := by
  intro i j g
  choose C hC using fun a : Fin d ↦ dual_isBigO_exp c a j
  refine ⟨_, (UpperHalfPlane.isBigO_sum_exp_mul_im fun a ↦
    (hC a).const_mul_left ((Φ.rho g)⁻¹ᵀ i a)).congr' (Eventually.of_forall fun τ ↦ ?_)
      EventuallyEq.rfl⟩
  have hden := zpow_ne_zero k (UpperHalfPlane.denom_ne_zero g τ)
  symm
  simp only [ModularForm.SL_slash_apply, neg_neg]
  rw [Φ.dual_transform g τ, _root_.zpow_neg, Matrix.smul_apply, smul_eq_mul, mul_right_comm,
    inv_mul_cancel₀ hden, one_mul, Matrix.mul_apply]
end CuspFactorization

/-- A polynomial in the modular invariant `j` is a level-one weak form of weight zero. -/
theorem polynomialJ_isWeakForm (P : ℂ[X]) :
    IsWeakForm ⊤ 0 fun τ : ℍ ↦ aeval (ModularForm.j τ) P where
  mdifferentiable := Polynomial.mdifferentiable_aeval_j P
  slash_eq γ _ := by
    rw [ModularForm.SL_slash_zero]
    funext τ
    simp only [ModularForm.j_smul_SL2Z]
  exists_isBigO_exp g := by
    have hper : Periodic ((fun τ : ℍ ↦ aeval (ModularForm.j τ) P) ∘
        UpperHalfPlane.ofComplex) 1 := fun z ↦ by
      simp only [Function.comp_apply]
      exact congrArg (fun w ↦ aeval w P) (ModularForm.periodic_j_comp_ofComplex z)
    obtain ⟨C, hC⟩ := UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction
      one_pos hper (Polynomial.meromorphicAt_cuspFunction_aeval_j P)
    refine ⟨C, ?_⟩
    rw [ModularForm.SL_slash_zero]
    simpa only [ModularForm.j_smul_SL2Z] using hC

/-- A level-one weak form of weight zero is a polynomial in the modular invariant `j`. -/
theorem exists_aeval_j_eq_of_isWeakForm {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 0 f) :
    ∃ P : ℂ[X], ∀ τ, aeval (ModularForm.j τ) P = f τ := by
  have hinv (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = f τ := by
    simpa only [ModularForm.SL_slash_zero] using congrFun (hf.slash_eq γ (Subgroup.mem_top γ)) τ
  have hmer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0 := by
    simpa [Subgroup.strictLevel_top] using hf.meromorphicAt_cuspFunction_slash 1
  obtain ⟨P, hP⟩ := ModularForm.exists_aeval_j_eq (R := ℂ) hf.mdifferentiable hinv hmer
    (fun n _ ↦ ⟨(UpperHalfPlane.laurentQExpansion 1 f).coeff n, by simp⟩)
  exact ⟨P, fun τ ↦ by simpa [aeval_def] using hP τ⟩

end TauCeti.Terry
