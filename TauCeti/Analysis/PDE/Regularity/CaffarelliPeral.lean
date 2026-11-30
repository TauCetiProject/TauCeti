/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
public import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
public import TauCeti.Analysis.PDE.Regularity.HigherIntegrability
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Localization
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# The interior density estimate of Caffarelli–Peral and Byun–Wang

Let `u ∈ H¹(Ω)` be a weak solution of `-div(a ∇u) = -div G` on an open set `Ω ⊆ ℝ^{n+1}`, with `a`
measurable, uniformly elliptic with constants `0 < λ ≤ Λ`, and neither symmetric nor continuous in
general. Caffarelli and Peral, and Byun and Wang for coefficients of small mean oscillation on
Reifenberg-flat domains, prove `W^{1,p}` estimates for `p > 2` by controlling the distribution
function of the maximal function `M f` of `f = 1_Ω ‖∇u‖²` level by level. This file proves the
interior step of that argument.

* **Comparison in `L²`**
  (`TauCeti.PDE.exists_setAverage_norm_gradient_sub_sq_le_of_uniformlyEllipticOn`). On a ball
  `B_R ⊆ Ω` and for a constant uniformly elliptic matrix `A`, there is a weak solution `w` of
  `-div(A ∇w) = 0` on `B_{R/2}` with

  `⨍_{B_{R/2}} ‖∇u - ∇w‖² ≤ 2^(n + 2) λ⁻² ⨍_{B_R} ‖G‖²`
  `  + C λ⁻² (K^(2q' - 1) ⨍_{B_{R/2}} ‖a - A‖)^(1/q') (⨍_{B_R} ‖∇u‖² + λ⁻² ⨍_{B_R} ‖G‖²)`,

  where `‖a - A‖ ≤ K` on `B_{R/2}` and `q, q'`, `C` depend only on the dimension and on `Λ / λ`.
* **Bounded averages of the comparison function**
  (`TauCeti.PDE.setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero`): the mean
  square of `∇w` on every ball of radius `ρ ≤ r` about a point of `B(x₀, r)` is at most a constant
  times its mean square on `B(x₀, 2 r)`.
* **The density estimate** (`TauCeti.PDE.exists_measure_ball_inter_lt_maximalFunction_le`). There
  are `N < ∞`, `C` and `p > 0`, depending only on the dimension, `λ` and `Λ`, such that if
  `B(x₀, 4 r) ⊆ Ω`, the mean deviation of `a` from a constant elliptic `A` on `B(x₀, 2 r)` is at
  most `η ≤ 1`, and at some point `y ∈ B(x₀, r)` the maximal functions satisfy `M f (y) ≤ 1` and
  `M ‖G‖² (y) ≤ δ ≤ 1`, then `|B(x₀, r) ∩ {M f > N}| ≤ C (δ + η^p) |B(x₀, r)|`.

With `N` fixed and `δ`, `η` small, the last estimate is the hypothesis on the level sets of `M f`
from which a covering lemma and a summation over the levels `Nᵏ` give the `W^{1,p}` bound. Near the
boundary of a Reifenberg-flat domain a boundary version of the comparison is needed in addition.

## The argument

The comparison passes through the `a`-harmonic replacement `u₁` of `u` on `B_R`, the solution of
`-div(a ∇u₁) = 0` there with the boundary values of `u`, whose gradient is within
`‖G‖_{L²(B_R)} / λ` of that of `u` in `L²(B_R)`. Since `u₁` solves the homogeneous equation,
Meyers' theorem (`TauCeti.PDE.exists_setLAverage_enorm_gradient_rpow_le_divergence`) gives the
reverse Hölder inequality `⨍_{B_{R/2}} ‖∇u₁‖^(2q) ≤ C_M (⨍_{B_R} ‖∇u₁‖²)^q` for some `q > 1`,
with no integrability assumed of `G` beyond `L²`. Then `w` is the `A`-harmonic replacement of
`u₁` on `B_{R/2}`: the frozen-coefficient estimate
(`TauCeti.PDE.UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le`) bounds the distance by
`(2 / λ²) ⨍ ‖a - A‖² ‖∇u₁‖²`, and Hölder's inequality with exponents `q'` and `q` turns this into
the mean deviation of `a` from `A` times the reverse Hölder bound. Byun and Wang obtain this
comparison by a compactness argument; Meyers' estimate makes it quantitative.

For the density estimate, the comparison is applied on `B(x₀, 4 r)`, its data being bounded by the
maximal functions at `y`, since `B(x₀, 4 r) ⊆ B(y, 5 r)`. The decay of `∇w`
(`TauCeti.PDE.setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero`) bounds the
averages of `‖∇w‖²` on small balls, and `‖∇u‖² ≤ 2 ‖∇u - ∇w‖² + 2 ‖∇w‖²`. The localization lemma
`TauCeti.measure_ball_inter_lt_maximalFunction_le` and the weak type `(1, 1)` bound for the maximal
function then bound `|B(x₀, r) ∩ {M f > N}|` by `∫_{B(x₀, 2 r)} ‖∇u - ∇w‖²`.

## References

* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310 (the interior comparison and density estimates of their
  covering argument).
* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206.
-/

public section

open InnerProductSpace MeasureTheory Metric TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R lam Lam : ℝ}

/-- The `a`-replacement of a weak solution `u` of `-div(a ∇u) = -div G` on a ball `B_R ⊆ Ω`: a
weak solution `u₁` of `-div(a ∇u₁) = 0` on `B_R` with the boundary values of `u`, whose gradient
is within `‖G‖_{L²(B_R)} / λ` of that of `u`. -/
private theorem exists_replacement
    (ha : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hball : ball x₀ R ⊆ Omega) (hG : MemLp G 2 (volume.restrict (ball x₀ R))) :
    ∃ u₁ : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      (∀ v : W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        energyFormH1 a 0 0 u₁ (v : W1p volume _ 2) = 0) ∧
      ∫ x in ball x₀ R, ‖W1p.gradient u x - W1p.gradient u₁ x‖ ^ 2 ≤
        (∫ x in ball x₀ R, ‖G x‖ ^ 2) / lam ^ 2 := by
  set B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ R, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hlam : 0 < lam := ha.pos
  obtain ⟨u₁, ⟨hwu, hw⟩, -⟩ :=
    UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      (Omega := B) (b := 0) (c := 0) ha ham aestronglyMeasurable_const
      aestronglyMeasurable_const (beta := 0) (fun _ _ => by simp) (gamma := 0)
      (fun _ _ => by simp) (fun _ _ => le_rfl) subset_rfl (by simpa using hlam) 0
      (W1p.restrictL hB u)
  have hw0 : ∀ v : W1p0 volume B 2, energyFormH1 a 0 0 u₁ (v : W1p volume B 2) = 0 :=
    fun v => by rw [hw v, zero_apply]
  have huw : W1p.restrictL hB u - u₁ ∈ w1p0Submodule volume B 2 := by
    have h := (ClosedSubmodule.mem_toSubmodule_iff (u₁ - W1p.restrictL hB u)
      (w1p0Submodule volume B 2)).2 hwu
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1 (sub_mem_comm_iff.1 h)
  have hcoeff := memLp_energyIntegrand_of_bounds (Omega := B) (b := 0) (c := 0) (beta := 0)
    (gamma := 0) ha.upper_nonneg ham aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => ha.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)
  have hGB : MemLp (fun x => G x - 0) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    simp only [sub_zero]
    exact hG
  have hrep : ∀ v : W1p0 volume B 2,
      energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p volume B 2) =
        ⟪hGB.toLp, W1p.gradient (v : W1p volume B 2)⟫_ℝ :=
    forall_energyFormH1_restrictL_eq_inner hB hcoeff hu hGB
  have hest : lam * ‖W1p.gradient (W1p.restrictL hB u - u₁)‖ ≤ ‖hGB.toLp‖ :=
    UniformlyEllipticOn.mul_norm_gradient_sub_le (Omega := B) ha ham huw hw0 hrep
  have hGn : ‖hGB.toLp‖ ^ 2 = ∫ x in ball x₀ R, ‖G x‖ ^ 2 := by
    rw [hGB.norm_toLp_sq]
    simp only [sub_zero]
    rfl
  refine ⟨u₁, hw0, ?_⟩
  have hE : ∫ x in ball x₀ R, ‖W1p.gradient u x - W1p.gradient u₁ x‖ ^ 2 =
      ‖W1p.gradient (W1p.restrictL hB u - u₁)‖ ^ 2 :=
    W1p.setIntegral_norm_gradient_sub_sq_eq hB u u₁
  rw [hE, ← hGn, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (by positivity) hest 2

/-- The average of a nonnegative function is nonnegative. -/
private theorem setAverage_nonneg_of_nonneg {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ⨍ x in s, f x := by
  rw [setAverage_eq]
  exact smul_nonneg (by positivity) (integral_nonneg hf)

/-- Meyers' estimate read in real averages: a bound of the average of `‖g‖ᵖ` on `t` by a power of
the average of `‖g‖²` on `s`, stated with lower integrals, gives the same bound for the Bochner
averages when `g ∈ L²(s)`. -/
private theorem setAverage_norm_rpow_le_of_setLAverage_le
    {s t : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {p : ℝ} (hp : 0 ≤ p)
    {C : ℝ≥0} (hs : volume s ≠ 0) (hgt : AEStronglyMeasurable g (volume.restrict t))
    (hg : MemLp g 2 (volume.restrict s))
    (h : ⨍⁻ x in t, ‖g x‖ₑ ^ p ≤ C * (⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) :
    ⨍ x in t, ‖g x‖ ^ p ≤ C * (⨍ x in s, ‖g x‖ ^ 2) ^ (p / 2) := by
  have hfin : ⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ) ≠ ∞ := by
    rw [setLAverage_eq]
    refine ENNReal.div_ne_top ?_ hs
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hg.eLpNorm_lt_top).ne
  have hR : C * (⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
  have hL := ENNReal.toReal_mono hR h
  rw [toReal_setLAverage (hgt.eNorm.pow_const p)
      (ae_of_all _ fun _ => ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_setLAverage
      (hg.aestronglyMeasurable.eNorm.pow_const _)
      (ae_of_all _ fun _ => ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)] at hL
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm, ENNReal.coe_toReal, Real.rpow_two] using hL

/-- **Hölder's inequality for averages.** If `0 ≤ θ ≤ K` on a set `s` of finite positive measure
and `g ∈ L^{2q}(s)` for Hölder conjugate exponents `q, q'`, then
`⨍_s θ² ‖g‖² ≤ (K^(2q' - 1) ⨍_s θ)^(1/q') (⨍_s ‖g‖^(2q))^(1/q)`. -/
private theorem setAverage_sq_mul_norm_sq_le {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {K q q' : ℝ}
    (hs0 : volume s ≠ 0) (hs : volume s ≠ ∞) (hq : q.HolderConjugate q')
    (hθm : AEStronglyMeasurable θ (volume.restrict s))
    (hθ : ∀ᵐ x ∂volume.restrict s, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (2 * q)) (volume.restrict s)) :
    ⨍ x in s, θ x ^ 2 * ‖g x‖ ^ 2 ≤
      (K ^ (2 * q' - 1) * ⨍ x in s, θ x) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹ := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs
  have : IsFiniteMeasure ((volume s)⁻¹ • volume.restrict s) :=
    Measure.smul_finite (μ := volume.restrict s) (ENNReal.inv_ne_top.2 hs0)
  simp only [setAverage_eq']
  exact integral_sq_mul_norm_sq_le_of_ae_le hq (hθm.smul_measure _)
    (Measure.ae_smul_measure hθ _) (hg.smul_measure (ENNReal.inv_ne_top.2 hs0))

/-- The `A`-harmonic replacement on `B_{R/2}` of an `a`-harmonic `u₁` on `B_R`: a weak solution
`w` of `-div(A ∇w) = 0` on `B_{R/2}` whose gradient is within
`(2 / λ²) ⨍_{B_{R/2}} ‖a - A‖² ‖∇u₁‖²` of that of `u₁` in mean square. -/
private theorem exists_setAverage_norm_gradient_sub_sq_le_setAverage_sq_mul {K : ℝ}
    (hR : 0 < R) (hA : UniformlyEllipticOn (ball x₀ (R / 2)) (fun _ => A) lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (haK : ∀ x ∈ ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    {u₁ : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hu₁ : ∀ v : W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 a 0 0 u₁ (v : W1p volume _ 2) = 0) :
    ∃ w : W1p volume (⟨ball x₀ (R / 2), isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      (∀ v : W1p0 volume (⟨ball x₀ (R / 2), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
      ⨍ x in ball x₀ (R / 2), ‖W1p.gradient u₁ x - W1p.gradient w x‖ ^ 2 ≤
        2 / lam ^ 2 * ⨍ x in ball x₀ (R / 2),
          ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 * ‖W1p.gradient u₁ x‖ ^ 2 := by
  have hB' : (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      ⟨ball x₀ R, isOpen_ball⟩ := ball_subset_ball (by linarith)
  have hlam : 0 < lam := hA.pos
  obtain ⟨w, ⟨hwu, hw⟩, -⟩ :=
    UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      (Omega := ⟨ball x₀ (R / 2), isOpen_ball⟩) (b := 0) (c := 0) hA aestronglyMeasurable_const
      aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0) (fun _ _ => by simp)
      (gamma := 0) (fun _ _ => by simp) (fun _ _ => le_rfl) subset_rfl (by simpa using hlam) 0
      (W1p.restrictL hB' u₁)
  have hw0 : ∀ v : W1p0 volume (⟨ball x₀ (R / 2), isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0 := fun v => by
    rw [hw v, zero_apply]
  have huw : W1p.restrictL hB' u₁ - w ∈ w1p0Submodule volume _ 2 := by
    have h := (ClosedSubmodule.mem_toSubmodule_iff (w - W1p.restrictL hB' u₁)
      (w1p0Submodule volume _ 2)).2 hwu
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1 (sub_mem_comm_iff.1 h)
  have hutest : ∀ φ : 𝓓((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
      energyFormH1 a 0 0 u₁ (W1p.ofTestFunctionₗ volume _ 2 φ) =
      ∫ x in ball x₀ R, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := fun φ => by
    simpa using hu₁ ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hcomp := UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le hA hB'
    (ham.mono_measure (Measure.restrict_mono hB' le_rfl)) haK hutest (c := 0) (by simp) huw hw0
  simp only [Pi.zero_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, add_zero] at hcomp
  refine ⟨w, hw0, ?_⟩
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hcomp (by positivity)

/-- The coefficient term of the comparison under Meyers' reverse Hölder inequality: if
`‖a - A‖ ≤ K` on `B_{R/2}` and `⨍_{B_{R/2}} ‖g‖^(2q) ≤ C_M (⨍_{B_R} ‖g‖²)^q`, then
`⨍_{B_{R/2}} ‖a - A‖² ‖g‖² ≤ (K^(2q' - 1) ⨍_{B_{R/2}} ‖a - A‖)^(1/q') C_M^(1/q) ⨍_{B_R} ‖g‖²`. -/
private theorem setAverage_sq_mul_norm_sq_le_of_setLAverage_le {K q q' : ℝ}
    (hq : q.HolderConjugate q') {CM : ℝ≥0} (hR : 0 < R)
    (ham : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (haK : ∀ x ∈ ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : MemLp g 2 (volume.restrict (ball x₀ R)))
    (hM : ⨍⁻ x in ball x₀ (R / 2), ‖g x‖ₑ ^ (2 * q) ≤
      CM * (⨍⁻ x in ball x₀ R, ‖g x‖ₑ ^ (2 : ℝ)) ^ (2 * q / 2))
    (hmem : MemLp g (ENNReal.ofReal (2 * q)) (volume.restrict (ball x₀ (R / 2)))) :
    ⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 * ‖g x‖ ^ 2 ≤
      (K ^ (2 * q' - 1) *
          ⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) ^ q'⁻¹ *
        ((CM : ℝ) ^ q⁻¹ * ⨍ x in ball x₀ R, ‖g x‖ ^ 2) := by
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hK : 0 ≤ K := (norm_nonneg (matrixBilinearForm (a x₀) - matrixBilinearForm A)).trans
    (haK x₀ (mem_ball_self (by positivity)))
  -- Hölder's inequality with exponents `q'` and `q`, then Meyers' estimate.
  have h2 := setAverage_sq_mul_norm_sq_le (measure_ball_pos volume x₀ (by positivity)).ne'
    measure_ball_lt_top.ne hq (aestronglyMeasurable_norm_matrixBilinearForm_sub
      (ham.mono_measure (Measure.restrict_mono hsub le_rfl)) A)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
      ⟨norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A), haK x hx⟩) hmem
  have h3 := setAverage_norm_rpow_le_of_setLAverage_le (by linarith [hq.pos])
    (measure_ball_pos volume x₀ hR).ne'
    (hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)) hg hM
  rw [mul_div_cancel_left₀ q two_ne_zero] at h3
  have hnn : 0 ≤ ⨍ x in ball x₀ R, ‖g x‖ ^ 2 := setAverage_nonneg_of_nonneg fun _ => by positivity
  have h4 : (⨍ x in ball x₀ (R / 2), ‖g x‖ ^ (2 * q)) ^ q⁻¹ ≤
      (CM : ℝ) ^ q⁻¹ * ⨍ x in ball x₀ R, ‖g x‖ ^ 2 := by
    calc (⨍ x in ball x₀ (R / 2), ‖g x‖ ^ (2 * q)) ^ q⁻¹
        ≤ ((CM : ℝ) * (⨍ x in ball x₀ R, ‖g x‖ ^ 2) ^ q) ^ q⁻¹ :=
          Real.rpow_le_rpow (setAverage_nonneg_of_nonneg fun _ => by positivity) h3
            (by linarith [hq.pos, inv_pos.2 hq.pos])
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv hnn hq.pos.ne']
  exact h2.trans (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (mul_nonneg
    (Real.rpow_nonneg hK _) (setAverage_nonneg_of_nonneg fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A))) _))

/-- The coefficient term `(K^e ⨍_{B_{R/2}} ‖a - A‖)^p` is nonnegative when `‖a - A‖ ≤ K` on
`B_{R/2}`. -/
private theorem rpow_mul_setAverage_nonneg {K e p : ℝ} (hR : 0 < R)
    (haK : ∀ x ∈ ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K) :
    0 ≤ (K ^ e * ⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) ^ p :=
  Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg ((norm_nonneg (matrixBilinearForm (a x₀) -
    matrixBilinearForm A)).trans (haK x₀ (mem_ball_self (by positivity)))) _)
    (setAverage_nonneg_of_nonneg fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A))) _

/-- Averages are monotone for a nonnegative function below an integrable one. -/
private theorem setAverage_le_setAverage {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : Integrable g (volume.restrict s)) (hfg : ∀ x, f x ≤ g x) :
    ⨍ x in s, f x ≤ ⨍ x in s, g x := by
  rw [setAverage_eq, setAverage_eq]
  exact smul_le_smul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ hf) hg
    (ae_of_all _ hfg)) (by positivity)

/-- On the half ball, the average of a nonnegative function is at most `2^(n + 1)` times its
average on the ball. -/
private theorem setAverage_ball_half_le {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hFi : IntegrableOn F (ball x₀ R)) (hR : 0 < R) :
    ⨍ x in ball x₀ (R / 2), F x ≤ 2 ^ (n + 1) * ⨍ x in ball x₀ R, F x := by
  have hV : volume.real (ball x₀ (R / 2)) = (1 / 2) ^ (n + 1) * volume.real (ball x₀ R) := by
    simp only [Measure.addHaar_real_ball_of_pos _ _ (half_pos hR),
      Measure.addHaar_real_ball_of_pos _ _ hR, finrank_euclideanSpace_fin, div_pow]
    ring
  have hV0 : 0 < volume.real (ball x₀ R) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hV, mul_inv, one_div, inv_pow,
    inv_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (setIntegral_mono_set hFi
    (ae_of_all _ hF) (Filter.Eventually.of_forall fun _ hx =>
      ball_subset_ball (half_le_self hR.le) hx))
    (by positivity))
    (by positivity)

/-- Linearity of the average in the form `⨍ 2 (f + g) = 2 (⨍ f + ⨍ g)`. -/
private theorem setAverage_two_mul_add {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : Integrable f (volume.restrict s))
    (hg : Integrable g (volume.restrict s)) :
    ⨍ x in s, 2 * (f x + g x) = 2 * ((⨍ x in s, f x) + ⨍ x in s, g x) := by
  have h := integral_add hf hg
  simp only [setAverage_eq, smul_eq_mul, integral_const_mul, h]
  ring

/-- The squared triangle inequality `‖f - g‖² ≤ 2 (‖f - h‖² + ‖g - h‖²)` for mean squares. -/
private theorem setAverage_norm_sub_sq_le {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f g h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s))
    (hh : MemLp h 2 (volume.restrict s)) :
    ⨍ x in s, ‖f x - g x‖ ^ 2 ≤
      2 * ((⨍ x in s, ‖f x - h x‖ ^ 2) + ⨍ x in s, ‖g x - h x‖ ^ 2) := by
  have h1 := (hf.sub hh).integrable_norm_pow two_ne_zero
  have h2 := (hg.sub hh).integrable_norm_pow two_ne_zero
  refine (setAverage_le_setAverage (fun _ => by positivity)
    (by simpa only [Pi.add_apply, Pi.sub_apply] using (h1.add h2).const_mul 2)
    fun x => norm_sub_sq_le_two_mul (f x) (g x) (h x)).trans_eq ?_
  exact setAverage_two_mul_add h1 h2

/-- The assembly of the comparison: the replacement error of `u₁` on `B_R` and the error of `w`
against `u₁` on `B_{R/2}` combine into the error of `w` against `u`. -/
private theorem setAverage_norm_gradient_sub_sq_le_of_replacement {u : W1p volume Omega 2}
    {u₁ : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    {w : W1p volume (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    {c : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (hlam : 0 < lam) (hball : ball x₀ R ⊆ Omega)
    (hE : ∫ x in ball x₀ R, ‖W1p.gradient u x - W1p.gradient u₁ x‖ ^ 2 ≤
      (∫ x in ball x₀ R, ‖G x‖ ^ 2) / lam ^ 2)
    (hcore : ⨍ x in ball x₀ (R / 2), ‖W1p.gradient u₁ x - W1p.gradient w x‖ ^ 2 ≤
      2 / lam ^ 2 * (c * ⨍ x in ball x₀ R, ‖W1p.gradient u₁ x‖ ^ 2)) :
    ⨍ x in ball x₀ (R / 2), ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
      2 ^ (n + 2) / lam ^ 2 * (⨍ x in ball x₀ R, ‖G x‖ ^ 2) +
        8 * c / lam ^ 2 * ((⨍ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2) +
          (⨍ x in ball x₀ R, ‖G x‖ ^ 2) / lam ^ 2) := by
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hmu : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _) 2
      (volume.restrict (ball x₀ R)) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hm1 : MemLp (W1p.gradient u₁ : EuclideanSpace ℝ (Fin (n + 1)) → _) 2
      (volume.restrict (ball x₀ R)) := Lp.memLp (W1p.gradient u₁)
  have hres := fun {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : MemLp f 2 (volume.restrict (ball x₀ R))) =>
      hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  -- The triangle inequality through `∇u₁` on `B_{R/2}`, and through `∇u` for `∇u₁` on `B_R`.
  have hS1 := setAverage_norm_sub_sq_le (hres hmu) (Lp.memLp (W1p.gradient w)) (hres hm1)
  simp_rw [norm_sub_rev (W1p.gradient w _)] at hS1
  have hS4 := setAverage_norm_sub_sq_le hm1 (MemLp.zero (μ := volume.restrict (ball x₀ R))) hmu
  simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg, norm_sub_rev (W1p.gradient u₁ _)] at hS4
  -- The replacement error on `B_R`, averaged, and on `B_{R/2}`.
  have hV : 0 < volume.real (ball x₀ R) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  have hS2 : ⨍ x in ball x₀ R, ‖W1p.gradient u x - W1p.gradient u₁ x‖ ^ 2 ≤
      (⨍ x in ball x₀ R, ‖G x‖ ^ 2) / lam ^ 2 := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hX := (setAverage_ball_half_le (fun _ => by positivity)
    ((hmu.sub hm1).integrable_norm_pow two_ne_zero) hR).trans
    (mul_le_mul_of_nonneg_left hS2 (by positivity))
  have hZ := hS4.trans (mul_le_mul_of_nonneg_left (add_le_add_left hS2 _) zero_le_two)
  have hY := hcore.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ hc)
    (by positivity))
  refine hS1.trans ((mul_le_mul_of_nonneg_left (add_le_add hX hY) zero_le_two).trans_eq ?_)
  ring

/-- **Comparison with a constant-coefficient problem in `L²`** (Caffarelli–Peral, Byun–Wang). Fix a
bound `K₀` for the ellipticity ratio. There are Hölder conjugate exponents `q, q'` and a constant
`C`, depending only on the dimension and `K₀`, such that the following holds. Let `u ∈ H¹(Ω)` be
a weak solution of `-div(a ∇u) = -div G` on `Ω ⊆ ℝ^{n+1}`, let `B_R = B(x₀, R) ⊆ Ω` with
`G ∈ L²(B_R)`, let `a` be measurable and uniformly elliptic on `B_R` with constants
`λ ≤ Λ ≤ K₀ λ`, and let `A` be a constant matrix, uniformly elliptic with the same constants, with
`θ = ‖a - A‖ ≤ K` on `B_{R/2}`, in the operator norm of the attached bilinear forms. Then there
is a weak solution `w` of `-div(A ∇w) = 0` on `B_{R/2}` with

`⨍_{B_{R/2}} ‖∇u - ∇w‖² ≤ 2^(n + 2) λ⁻² ⨍_{B_R} ‖G‖²`
`  + C λ⁻² (K^(2q' - 1) ⨍_{B_{R/2}} θ)^(1/q') (⨍_{B_R} ‖∇u‖² + λ⁻² ⨍_{B_R} ‖G‖²)`.

So `∇u` is close in mean square to the gradient of a solution of a constant-coefficient equation
when the mean deviation of `a` from `A` and the datum `G` are small, relative to the mean square
of `∇u` itself. Only `G ∈ L²` is assumed: the higher integrability needed to control the
coefficient term comes from Meyers' theorem for the replacement of `u` by the solution of the
homogeneous equation with its boundary values on `B_R`. -/
theorem exists_setAverage_norm_gradient_sub_sq_le_of_uniformlyEllipticOn (K₀ : ℝ) :
    ∃ q q' C : ℝ, q.HolderConjugate q' ∧ 0 ≤ C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam K : ℝ} {u : W1p volume Omega 2}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
      UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ K₀ * lam →
      UniformlyEllipticOn (ball x₀ (R / 2)) (fun _ => A) lam Lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ R)) →
      (∀ x ∈ ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      ball x₀ R ⊆ Omega → MemLp G 2 (volume.restrict (ball x₀ R)) → 0 < R →
      ∃ w : W1p volume (⟨ball x₀ (R / 2), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        (∀ v : W1p0 volume (⟨ball x₀ (R / 2), isOpen_ball⟩ :
            Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
          energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
        ⨍ x in ball x₀ (R / 2), ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
          2 ^ (n + 2) / lam ^ 2 * (⨍ x in ball x₀ R, ‖G x‖ ^ 2) +
            C / lam ^ 2 * (K ^ (2 * q' - 1) *
              ⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) ^ q'⁻¹ *
              ((⨍ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2) +
                (⨍ x in ball x₀ R, ‖G x‖ ^ 2) / lam ^ 2) := by
  -- Meyers' exponent and constant for the ellipticity ratio `K₀`.
  obtain ⟨AM, hM⟩ := exists_setLAverage_enorm_gradient_rpow_le_divergence
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
  obtain ⟨AM', hM'⟩ := exists_memLp_gradient_ball_divergence
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
  have hd := Module.finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin (n + 1)))
  set ε := min
    (meyersGain (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (AM * (1 + K₀ ^ 2)))
    (meyersGain (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (AM' * (1 + K₀ ^ 2)))
  have hK2 : (0 : ℝ) ≤ 1 + K₀ ^ 2 := by positivity
  have hε : 0 < ε := lt_min (meyersGain_pos hd (by linarith [mul_nonneg AM.coe_nonneg hK2]))
    (meyersGain_pos hd (by linarith [mul_nonneg AM'.coe_nonneg hK2]))
  obtain ⟨CM, hCM⟩ := hM K₀ ε hε (min_le_left _ _)
  have hq : (1 + ε / 2).HolderConjugate ((1 + ε / 2) / (1 + ε / 2 - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (p := 1 + ε / 2) (by linarith)).2 rfl
  refine ⟨1 + ε / 2, _, 8 * (CM : ℝ) ^ (1 + ε / 2)⁻¹, hq, by positivity, ?_⟩
  intro Omega a A lam Lam K u G x₀ R ha hK₀ hA ham haK hu hball hG hR
  have hlam : 0 < lam := ha.pos
  obtain ⟨u₁, hu₁, hE⟩ := exists_replacement ha ham hu hball hG
  have h2q : 2 * (1 + ε / 2) = 2 + ε := by ring
  have hu₁' : ∀ v : W1p0 volume
      (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 a 0 0 u₁ (v : W1p volume _ 2) = -∫ x in ball x₀ R,
        ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
          W1p.gradient (v : W1p volume
            (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) x⟫_ℝ :=
      fun v => by
    simp [hu₁ v]
  have hMey := hCM (Omega := ⟨ball x₀ R, isOpen_ball⟩) (u := u₁) ha hK₀ ham MemLp.zero hu₁'
    subset_rfl
  have hmem := hM' K₀ ε hε (min_le_right _ _) (Omega := ⟨ball x₀ R, isOpen_ball⟩) (u := u₁) ha
    hK₀ ham MemLp.zero hu₁' subset_rfl MemLp.zero
  simp only [Pi.zero_apply, eNorm_zero, ENNReal.zero_div,
    ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < 2 + ε), laverage_zero, add_zero] at hMey
  rw [← h2q] at hMey hmem
  obtain ⟨w, hw0, hcore⟩ :=
    exists_setAverage_norm_gradient_sub_sq_le_setAverage_sq_mul hR hA ham haK hu₁
  have hcoef := setAverage_sq_mul_norm_sq_le_of_setLAverage_le hq hR ham haK
    (Lp.memLp (W1p.gradient u₁)) hMey hmem
  replace hcore := hcore.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  refine ⟨w, hw0, (setAverage_norm_gradient_sub_sq_le_of_replacement
    (mul_nonneg (rpow_mul_setAverage_nonneg hR haK)
    (by positivity : (0 : ℝ) ≤ (CM : ℝ) ^ (1 + ε / 2)⁻¹)) hR hlam hball hE
    (hcore.trans_eq (by ring))).trans_eq ?_⟩
  ring

/-- A bound `M (1_S ‖g‖²) (y) ≤ c` on the maximal function at a point `y ∈ B(x₀, r)` bounds the mean
square of `g` on `B(x₀, 4 r) ⊆ S` by `(5 / 4)^(n + 1) c`, since `B(x₀, 4 r) ⊆ B(y, 5 r)`. -/
private theorem setAverage_norm_sq_le_of_maximalFunction_le
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {y : EuclideanSpace ℝ (Fin (n + 1))} {r c : ℝ}
    (hc : 0 ≤ c) (hy : y ∈ ball x₀ r) (hS : ball x₀ (4 * r) ⊆ S)
    (hg : MemLp g 2 (volume.restrict (ball x₀ (4 * r))))
    (hM : maximalFunction volume (S.indicator fun x => ‖g x‖ₑ ^ 2) y ≤ ENNReal.ofReal c) :
    ⨍ x in ball x₀ (4 * r), ‖g x‖ ^ 2 ≤ (5 / 4) ^ (n + 1) * c := by
  have hr : 0 < r := pos_of_mem_ball hy
  have hsub : ball x₀ (4 * r) ⊆ ball y (5 * r) := fun z hz => by
    rw [mem_ball] at hz hy ⊢
    linarith [dist_triangle z x₀ y, dist_comm x₀ y]
  have hint := hg.integrable_norm_pow two_ne_zero
  have hlint : ∫⁻ x in ball x₀ (4 * r), ENNReal.ofReal (‖g x‖ ^ 2) ≤
      ENNReal.ofReal (c * volume.real (ball y (5 * r))) := by
    calc ∫⁻ x in ball x₀ (4 * r), ENNReal.ofReal (‖g x‖ ^ 2)
        = ∫⁻ x in ball x₀ (4 * r), ‖(S.indicator fun x => ‖g x‖ₑ ^ 2) x‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
          rw [Set.indicator_of_mem (hS hx), eNorm_eq_self, ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm]
      _ ≤ ∫⁻ x in ball y (5 * r), ‖(S.indicator fun x => ‖g x‖ₑ ^ 2) x‖ₑ :=
          lintegral_mono_set hsub
      _ ≤ volume (ball y (5 * r)) * ENNReal.ofReal c :=
          (setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne).trans
            (by gcongr)
      _ = ENNReal.ofReal (c * volume.real (ball y (5 * r))) := by
          rw [ENNReal.ofReal_mul hc, ofReal_measureReal measure_ball_lt_top.ne, mul_comm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlint
  have hV : volume.real (ball y (5 * r)) = (5 / 4) ^ (n + 1) * volume.real (ball x₀ (4 * r)) := by
    simp only [Measure.addHaar_real_ball_of_pos _ _ (by positivity : 0 < 5 * r),
      Measure.addHaar_real_ball_of_pos _ _ (by positivity : 0 < 4 * r),
      finrank_euclideanSpace_fin, mul_pow, div_pow]
    field_simp
  have hV0 : 0 < volume.real (ball x₀ (4 * r)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hV0]
  calc ∫ x in ball x₀ (4 * r), ‖g x‖ ^ 2 ≤ c * volume.real (ball y (5 * r)) := hlint
    _ = _ := by rw [hV]; ring

/-- The arithmetic of the comparison error: the bound of
`exists_setAverage_norm_gradient_sub_sq_le_of_uniformlyEllipticOn`, with the data average at most
`c₅ δ`, the gradient average at most `c₅` and the coefficient term at most `k s`, is at most a
constant times `δ + s`, for `0 ≤ δ ≤ 1`. -/
private theorem le_mul_add_of_le_add_mul {E Gav Uav t c₅ k C lam δ s P : ℝ} (hlam : 0 < lam)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hk : 0 ≤ k) (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hG0 : 0 ≤ Gav) (hU0 : 0 ≤ Uav) (hG : Gav ≤ c₅ * δ) (hU : Uav ≤ c₅) (ht : t ≤ k * s)
    (hE : E ≤ P / lam ^ 2 * Gav + C / lam ^ 2 * t * (Uav + Gav / lam ^ 2)) :
    E ≤ (P / lam ^ 2 * c₅ + C / lam ^ 2 * k * (c₅ + c₅ / lam ^ 2)) * (δ + s) := by
  have hc₅ : 0 ≤ c₅ := hU0.trans hU
  have h1 : P / lam ^ 2 * Gav ≤ P / lam ^ 2 * c₅ * δ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  have hGl : Gav / lam ^ 2 ≤ c₅ / lam ^ 2 :=
    div_le_div_of_nonneg_right (hG.trans (by nlinarith)) (by positivity)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (a := C / lam ^ 2) ht (by positivity))
    (add_le_add hU hGl) (by positivity) (mul_nonneg (by positivity) (mul_nonneg hk hs))
  refine hE.trans ((add_le_add h1 h2).trans (le_of_sub_nonneg ?_))
  have : 0 ≤ P / lam ^ 2 * c₅ * s + C / lam ^ 2 * k * (c₅ + c₅ / lam ^ 2) * δ := by positivity
  linarith

/-- The comparison at the scale of the density estimate: under its hypotheses, with
`B(x₀, 4 r) ⊆ Ω`, a point `y ∈ B(x₀, r)` with `M (1_Ω ‖∇u‖²) (y) ≤ 1` and `M ‖G‖² (y) ≤ δ ≤ 1`,
and mean deviation `η` of `a` from `A` on `B(x₀, 2 r)`, there is an `A`-harmonic `w` on
`B(x₀, 2 r)` with `⨍_{B(x₀, 2 r)} ‖∇u - ∇w‖² ≤ E₀ (δ + η^p)`, for constants `E₀` and `p > 0`
depending only on the dimension, `λ` and `Λ`. -/
private theorem exists_setAverage_norm_gradient_sub_sq_le_mul_add {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ E₀ p : ℝ, 0 ≤ E₀ ∧ 0 < p ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : W1p volume Omega 2}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {x₀ y : EuclideanSpace ℝ (Fin (n + 1))} {r δ η : ℝ},
      UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam →
      UniformlyEllipticOn (ball x₀ (2 * r)) (fun _ => A) lam Lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ (4 * r))) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      ball x₀ (4 * r) ⊆ Omega → MemLp G 2 (volume.restrict (ball x₀ (4 * r))) →
      ⨍ x in ball x₀ (2 * r), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ η →
      y ∈ ball x₀ r →
      maximalFunction volume
        ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          fun x => ‖W1p.gradient u x‖ₑ ^ 2) y ≤ 1 →
      maximalFunction volume (fun x => ‖G x‖ₑ ^ 2) y ≤ ENNReal.ofReal δ → 0 ≤ δ → δ ≤ 1 →
      ∃ w : W1p volume (⟨ball x₀ (4 * r / 2), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        (∀ v : W1p0 volume (⟨ball x₀ (4 * r / 2), isOpen_ball⟩ :
            Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
          energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
        ⨍ x in ball x₀ (4 * r / 2), ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
          E₀ * (δ + η ^ p) := by
  obtain ⟨q, q', Cc, hq, hCc, hcmp⟩ :=
    exists_setAverage_norm_gradient_sub_sq_le_of_uniformlyEllipticOn (n := n) (Lam / lam)
  have hp : 0 < q'⁻¹ := inv_pos.2 hq.symm.pos
  refine ⟨2 ^ (n + 2) / lam ^ 2 * (5 / 4) ^ (n + 1) + Cc / lam ^ 2 *
    ((2 * |Lam|) ^ (2 * q' - 1)) ^ q'⁻¹ * ((5 / 4) ^ (n + 1) + (5 / 4) ^ (n + 1) / lam ^ 2),
    q'⁻¹, by positivity, hp, ?_⟩
  intro Omega a A u G x₀ y r δ η ha hA ham hu hball hG hη hy hMu hMG hδ0 hδ1
  have hr : 0 < r := pos_of_mem_ball hy
  -- The averages of `‖∇u‖²` and `‖G‖²` over `B(x₀, 4 r)`, from the maximal functions at `y`.
  have hmu : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _) 2
      (volume.restrict (ball x₀ (4 * r))) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hU := setAverage_norm_sq_le_of_maximalFunction_le zero_le_one hy hball hmu
    (by simpa using hMu)
  have hGa := setAverage_norm_sq_le_of_maximalFunction_le (S := Set.univ) hδ0 hy
    (Set.subset_univ _) hG (by rwa [Set.indicator_univ])
  -- The comparison on `B(x₀, 4 r)`, with the coefficient deviation bounded by `2 Λ`.
  have h42 : 4 * r / 2 = 2 * r := by ring
  have hθK : ∀ x ∈ ball x₀ (4 * r / 2),
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * |Lam| := fun x hx => by
    rw [h42] at hx
    refine (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm A)).trans ?_
    have h1 := ha.opNorm_matrixBilinearForm_le (ball_subset_ball (by linarith) hx)
    have h2 := hA.opNorm_matrixBilinearForm_le hx
    linarith [le_abs_self Lam]
  obtain ⟨w, hw0, hErr⟩ := hcmp (R := 4 * r) ha
    (by rw [div_mul_cancel₀ _ hlam.ne']) (by rwa [h42]) ham hθK hu hball hG (by positivity)
  rw [← h42] at hη
  -- The coefficient term is at most `((2 Λ)^(2q' - 1))^(1/q') η^(1/q')`.
  have hθ0 : 0 ≤ ⨍ x in ball x₀ (4 * r / 2),
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ :=
    setAverage_nonneg_of_nonneg fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)
  have hηq := Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ (2 * |Lam|) ^ (2 * q' - 1))) hp.le
  rw [Real.mul_rpow (by positivity) (hθ0.trans hη)] at hηq
  refine ⟨w, hw0, le_mul_add_of_le_add_mul hlam (by positivity) hCc (by positivity)
    (Real.rpow_nonneg (hθ0.trans hη) _) hδ0 hδ1 (setAverage_nonneg_of_nonneg fun _ => by positivity)
    (setAverage_nonneg_of_nonneg fun _ => by positivity) hGa (by simpa using hU) hηq hErr⟩

/-- The averages of `2 ‖∇w‖²` over the balls of radius at most `r` about the points of
`B(x₀, r)`, for an `A`-harmonic `w` on `B(x₀, R)`, `R = 2 r`, with `⨍_{B(x₀, R)} ‖∇w‖² ≤ M`. -/
private theorem setLAverage_ofReal_two_mul_norm_gradient_sq_le (hlam : 0 < lam)
    (hAl : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hAu : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) {r M : ℝ}
    (hR : R = 2 * r)
    {w : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw0 : ∀ v : W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0)
    (hM : ⨍ x in ball x₀ R, ‖W1p.gradient w x‖ ^ 2 ≤ M) :
    ∀ x ∈ ball x₀ r, ∀ ρ, 0 < ρ → ρ ≤ r →
      ⨍⁻ z in ball x ρ, ENNReal.ofReal (2 * ‖W1p.gradient w z‖ ^ 2) ≤
        ENNReal.ofReal (2 * (2 ^ (2 * (n + 1)) * √(Lam / lam) ^ (n + 1) * M)) := by
  intro x hx ρ hρ hρr
  have hsubx : ball x ρ ⊆ ball x₀ R := fun z hz => by
    rw [mem_ball] at hz hx ⊢
    linarith [dist_triangle z x x₀]
  have hdec := setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero hlam hAl hAu
    hR hw0 hx hρ hρr
  have hint : Integrable (fun z => 2 * ‖W1p.gradient w z‖ ^ 2) (volume.restrict (ball x ρ)) :=
    (((Lp.memLp (W1p.gradient w)).integrable_norm_pow two_ne_zero).const_mul 2).mono_measure
      (Measure.restrict_mono hsubx le_rfl)
  rw [setLAverage_eq, ← ofReal_setAverage hint (ae_of_all _ fun _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [setAverage_eq, smul_eq_mul, integral_const_mul, mul_left_comm]
  rw [setAverage_eq, smul_eq_mul] at hdec
  exact mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_left hM (by positivity)))
    zero_le_two

/-- The last step of the density estimate: a bound `X` on the average of `F ≥ 0` over
`B(x₀, R)`, `R = 2 r`, turns the conclusion `2 · 4^(n + 1) (∫_{B(x₀, R)} 2 F) / N` of the
localization lemma, for `N ≥ 1`, into `2 · 4^(n + 1) 2^(n + 2) X |B(x₀, r)|`. -/
private theorem measure_le_ofReal_mul_of_setAverage_le {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {N : ℝ≥0∞} {r X : ℝ} (hR : R = 2 * r) (hr : 0 < r)
    (hX : 0 ≤ X) (hN : 1 ≤ N) (hF : ∀ x, 0 ≤ F x) (hFi : Integrable F (volume.restrict (ball x₀ R)))
    (hFX : ⨍ x in ball x₀ R, F x ≤ X)
    (hS : volume S ≤ 2 * 4 ^ (n + 1) * (∫⁻ x in ball x₀ R, ENNReal.ofReal (2 * F x)) / N) :
    volume S ≤ ENNReal.ofReal (2 * 4 ^ (n + 1) * 2 ^ (n + 2) * X) * volume (ball x₀ r) := by
  subst hR
  have hVr : 0 < volume.real (ball x₀ r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hV2 : volume.real (ball x₀ (2 * r)) = 2 ^ (n + 1) * volume.real (ball x₀ r) := by
    simp only [Measure.addHaar_real_ball_of_pos _ _ (by positivity : 0 < 2 * r),
      Measure.addHaar_real_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, mul_pow]
    ring
  have hInt : ∫⁻ x in ball x₀ (2 * r), ENNReal.ofReal (2 * F x) ≤
      ENNReal.ofReal (2 * 2 ^ (n + 1) * volume.real (ball x₀ r) * X) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi.const_mul 2)
      (ae_of_all _ fun x => by have := hF x; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [setAverage_eq, smul_eq_mul, hV2, inv_mul_le_iff₀ (by positivity)] at hFX
    rw [integral_const_mul]
    nlinarith
  have h24 : (2 : ℝ≥0∞) * 4 ^ (n + 1) = ENNReal.ofReal (2 * 4 ^ (n + 1)) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (by norm_num)]
    simp
  refine hS.trans ((ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hN)).trans
    ((mul_le_mul_of_nonneg_left hInt zero_le).trans_eq ?_))
  rw [h24, ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- On `B(x₀, 2 r) ⊆ Ω`, `1_Ω ‖∇u‖² ≤ 2 ‖∇u - ∇w‖² + 2 ‖∇w‖²`, in `ℝ≥0∞`. -/
private theorem ae_indicator_enorm_sq_le {u : W1p volume Omega 2} {r : ℝ}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hball : ball x₀ (4 * r) ⊆ Omega) :
    ∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)),
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (fun x => ‖W1p.gradient u x‖ₑ ^ 2) x ≤
      ENNReal.ofReal (2 * ‖W1p.gradient u x - g x‖ ^ 2) + ENNReal.ofReal (2 * ‖g x‖ ^ 2) := by
  refine (ae_restrict_mem measurableSet_ball).mono fun x hx => ?_
  have hr : 0 < r := by linarith [pos_of_mem_ball hx]
  rw [Set.indicator_of_mem (hball (ball_subset_ball (by linarith) hx)),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := norm_sub_sq_le_two_mul (W1p.gradient u x) 0 (g x)
  rw [sub_zero, zero_sub, norm_neg] at this
  linarith

/-- **The interior density estimate of Caffarelli–Peral and Byun–Wang.** Fix ellipticity constants
`0 < λ ≤ Λ`. There are a level `N < ∞`, a constant `C` and an exponent `p > 0`, depending only on
the dimension, `λ` and `Λ`, such that the following holds. Let `u ∈ H¹(Ω)` be a weak solution of
`-div(a ∇u) = -div G` on `Ω ⊆ ℝ^{n+1}`, let `B(x₀, 4 r) ⊆ Ω` with `G ∈ L²(B(x₀, 4 r))`, let `a` be
measurable and uniformly elliptic on `B(x₀, 4 r)`, and let `A` be a constant matrix, uniformly
elliptic, whose mean deviation from `a` on `B(x₀, 2 r)` is at most `η ≤ 1`. Write `f = 1_Ω ‖∇u‖²`.
If at some point `y ∈ B(x₀, r)` the maximal functions satisfy `M f (y) ≤ 1` and
`M ‖G‖² (y) ≤ δ ≤ 1`, then

`|B(x₀, r) ∩ {M f > N}| ≤ C (δ + η^p) |B(x₀, r)|`.

So once one point of `B(x₀, r)` sees bounded averages of `‖∇u‖²` and small averages of `‖G‖²`,
the superlevel set `{M f > N}` occupies a fraction of `B(x₀, r)` that tends to `0` with the data
and with the mean oscillation of the coefficients. Applied at every level `Nᵏ` after rescaling
`u`, this is the decay of the level sets of `M f` from which the `W^{1,p}` estimates of
Caffarelli–Peral and Byun–Wang follow by the covering lemma; here `B(x₀, 4 r) ⊆ Ω`, so it is the
interior part of that argument. -/
theorem exists_measure_ball_inter_lt_maximalFunction_le {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ (N : ℝ≥0∞) (C p : ℝ), N ≠ ∞ ∧ 0 ≤ C ∧ 0 < p ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : W1p volume Omega 2}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {x₀ y : EuclideanSpace ℝ (Fin (n + 1))} {r δ η : ℝ},
      UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam →
      UniformlyEllipticOn (ball x₀ (2 * r)) (fun _ => A) lam Lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ (4 * r))) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      ball x₀ (4 * r) ⊆ Omega → MemLp G 2 (volume.restrict (ball x₀ (4 * r))) →
      ⨍ x in ball x₀ (2 * r), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ η → η ≤ 1 →
      y ∈ ball x₀ r →
      maximalFunction volume
        ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          fun x => ‖W1p.gradient u x‖ₑ ^ 2) y ≤ 1 →
      maximalFunction volume (fun x => ‖G x‖ₑ ^ 2) y ≤ ENNReal.ofReal δ → 0 ≤ δ → δ ≤ 1 →
      volume (ball x₀ r ∩ {x | N < maximalFunction volume
          ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            fun x => ‖W1p.gradient u x‖ₑ ^ 2) x}) ≤
        ENNReal.ofReal (C * (δ + η ^ p)) * volume (ball x₀ r) := by
  obtain ⟨E₀, p, hE₀, hp, hcmp⟩ := exists_setAverage_norm_gradient_sub_sq_le_mul_add
    (n := n) (Lam := Lam) hlam
  set T : ℝ := 2 * (2 ^ (2 * (n + 1)) * √(Lam / lam) ^ (n + 1) *
    (2 * (2 * E₀ + 2 ^ (n + 1) * (5 / 4) ^ (n + 1))))
  refine ⟨max (3 ^ (n + 1)) (2 * ENNReal.ofReal T), 2 * 4 ^ (n + 1) * 2 ^ (n + 2) * E₀, p,
    by simp [ENNReal.mul_eq_top], by positivity, hp, ?_⟩
  intro Omega a A u G x₀ y r δ η ha hA ham hu hball hG hη hη1 hy hMu hMG hδ0 hδ1
  have hr : 0 < r := pos_of_mem_ball hy
  obtain ⟨w, hw0, hE⟩ := hcmp ha hA ham hu hball hG hη hy hMu hMG hδ0 hδ1
  have h42 : 4 * r / 2 = 2 * r := by ring
  have hη0 : 0 ≤ η := (setAverage_nonneg_of_nonneg fun x =>
    norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)).trans hη
  have hηp1 : η ^ p ≤ 1 := Real.rpow_le_one hη0 hη1 hp.le
  -- On `B(x₀, 2 r)` the mean square of `∇w` is bounded, through that of `∇u` on `B(x₀, 4 r)`.
  have hmu : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _) 2
      (volume.restrict (ball x₀ (4 * r))) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hmu2 := hmu.mono_measure (Measure.restrict_mono
    (ball_subset_ball (by linarith) : ball x₀ (4 * r / 2) ⊆ ball x₀ (4 * r)) le_rfl)
  have hmw := Lp.memLp (W1p.gradient w)
  have hU2 := (setAverage_ball_half_le (fun _ => by positivity)
    (hmu.integrable_norm_pow two_ne_zero) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (setAverage_norm_sq_le_of_maximalFunction_le zero_le_one hy hball
      hmu (by simpa using hMu)) (by positivity))
  have hW2 := setAverage_norm_sub_sq_le hmw (MemLp.zero (μ := volume.restrict _)) hmu2
  simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg, norm_sub_rev (W1p.gradient w _)] at hW2
  have hE2 : E₀ * (δ + η ^ p) ≤ 2 * E₀ := by nlinarith
  replace hW2 := hW2.trans (mul_le_mul_of_nonneg_left (add_le_add (hE.trans hE2)
    (by simpa using hU2)) zero_le_two)
  have hx₀ : x₀ ∈ ball x₀ (2 * r) := mem_ball_self (by positivity)
  have hh := setLAverage_ofReal_two_mul_norm_gradient_sq_le hlam (hA.lower_bound hx₀)
    (fun ξ => (le_abs_self _).trans
      (abs_toQuadraticForm'_le_of_abs_dotProduct_mulVec_le (hA.upper_bound hx₀) ξ)) h42 hw0 hW2
  -- The localization lemma for the maximal function, and the final bound.
  have hC0 := measure_ball_inter_lt_maximalFunction_le (μ := volume) (r := r)
    (N := max (3 ^ (n + 1)) (2 * ENNReal.ofReal T)) hy hMu (by fun_prop)
    (ae_indicator_enorm_sq_le (g := W1p.gradient w) hball) hh
    (by rw [finrank_euclideanSpace_fin]; exact le_max_left _ _) (le_max_right _ _)
  rw [← h42, finrank_euclideanSpace_fin] at hC0
  refine (measure_le_ofReal_mul_of_setAverage_le h42 hr
    (mul_nonneg hE₀ (add_nonneg hδ0 (Real.rpow_nonneg hη0 _)))
    (le_max_of_le_left (one_le_pow₀ (by norm_num))) (fun _ => by positivity)
    ((hmu2.sub hmw).integrable_norm_pow two_ne_zero) hE hC0).trans_eq ?_
  congr 2
  ring

end PDE

end TauCeti
