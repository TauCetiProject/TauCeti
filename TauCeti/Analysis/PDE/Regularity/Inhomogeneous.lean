/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.Basic
public import TauCeti.Analysis.PDE.Regularity.NearSolution
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.DirichletBall
import TauCeti.Algebra.Order.Ring.MaxOneMul
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Hölder continuity of weak solutions with a right-hand side

Let `a` be measurable and uniformly elliptic on an open set `Ω ⊆ ℝⁿ`, `n ≥ 1`, with constants
`0 < λ ≤ Λ`. This file extends De Giorgi's theorem
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative` from `-∂ᵢ(aⁱʲ ∂ⱼu) = 0` to weak solutions
`u ∈ H¹(Ω)` of an equation with a right-hand side, in three forms:

* `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with `f ∈ Lʳ`, `r ≥ 1` and `r > n/2`, that is `a(u, v) = ∫_Ω f v` for every
  `v ∈ H¹₀(Ω)`; in dimension one this includes `f ∈ L¹`;
* `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with `F ∈ L^q(Ω; ℝⁿ)`, `q > 2` and `q > n`, that is
  `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`;
* `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with both data, that is `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every
  `v ∈ H¹₀(Ω)`.

Such a solution is locally bounded and has a locally Hölder continuous representative, with
constants controlled by `‖u‖_{L²}` and the norm of the datum divided by `λ`. The datum enters with
the Morrey gain `2 - n/r`, respectively `1 - n/q`, of its exponent; with both data, each enters
with its own gain. The Hölder exponent may be any `α < α₀` that is at most the Morrey gains, where
De Giorgi's exponent `α₀` of the homogeneous equation depends only on `λ`, `Λ`, `n` and the
normalization of the Haar measure, and not on the exponents of the data. No regularity of the
coefficients beyond measurability is assumed.

The right-hand side is split off one ball at a time. On `B = B(x₀, ρ) ⊆ Ω`, the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼw) = f` (or `= ∂ᵢFⁱ`) in `B`, `w ∈ H¹₀(B)`, has a solution, and Stampacchia's bounds
`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_ae_abs_le_lowerOrder` and
`TauCeti.PDE.exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder`, at `b = 0` and
`c = 0`, give `|w| ≤ C ρ^γ ‖f‖_{Lʳ(B)} / λ` with `γ = 2 - n/r` (or
`|w| ≤ C ρ^γ ‖F‖_{L^q(B)} / λ` with `γ = 1 - n/q`). The difference `h = u - w` solves the
homogeneous equation on `B`, so De Giorgi's local boundedness and oscillation decay apply to it.
With both data, the sum `w` of the two `H¹₀(B)` solutions, with data `f` and `∂ᵢFⁱ`, given by
`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder`,
is split off, in
`exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`, and for
a supersolution `u - w` is a supersolution of the homogeneous equation.

Everything after the splitting depends only on the outcome: on every ball `B(x, ρ)` of radius at
most `R`, `u` lies within `ρ^γ A` of a solution of the homogeneous equation, for some `γ > 0`.
De Giorgi's estimates under this hypothesis alone are in
`TauCeti.Analysis.PDE.Regularity.NearSolution`. The error is small on small balls exactly because
`γ > 0`, which is where the conditions `r > n/2` and `q > n` enter.

Local boundedness and De Giorgi's theorem for the datum `f + ∂ᵢFⁱ`,
`TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_memLp_add_divergence` and
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence`, are the case
`b = 0`, `c = 0` of the results with lower-order terms, in
`TauCeti.Analysis.PDE.Regularity.LowerOrder`.

Applied on small balls, the `Lʳ` form gives continuity of weak solutions whose right-hand side is
only locally in `Lʳ`, tested against test functions; this is the form in which semilinear
equations, whose right-hand side depends on the solution, are met. On a general
finite-dimensional inner product space the Laplacian case follows by orthonormal coordinates.

## Main declarations

All in the namespace `TauCeti.PDE`.

* `exists_holderOnWith_preciseRepresentative_of_forall_exists_ae_abs_sub_le`: Hölder continuity
  of the precise representative of a function within `K₀ ρ^γ N(B(x, ρ)) / λ` of a homogeneous
  solution, as supplied by a splitting lemma for a datum with norm `N`.
* `min_sub_div_pos`: the Morrey gains `2 - n/r` and `1 - n/q` are positive for `0 ≤ n < 2 r`
  and `n < q`.
* `exists_pos_lt_and_lt_two_sub_div` and `exists_pos_lt_and_lt_two_sub_div_and_lt_one_sub_div`:
  a positive exponent below a given one and the Morrey gain `2 - n/r`, or both Morrey gains.
* `exists_le_one_sub_div`: for `0 < α < 1`, an exponent `q > max 2 n` whose Morrey gain `1 - n/q`
  is at least `α`.
* `exists_forall_energyFormH1_eq_ae_abs_le_divergence`: the Dirichlet problem with datum `∂ᵢFⁱ`
  on an open set of finite measure has a weak solution in `H¹₀` bounded by Stampacchia's estimate.
* `exists_forall_energyFormH1_eq_zero_ae_abs_sub_le` and
  `exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_divergence`: on a ball, a weak solution with
  right-hand side `f` (or `∂ᵢFⁱ`) is a weak solution of the homogeneous equation up to an error
  bounded by `K ρ^(2 - n/r) ‖f‖_{Lʳ} / λ` (or `K ρ^(1 - n/q) ‖F‖_{L^q} / λ`).
* `exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_drift`: the same for
  `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = f` and the homogeneous equation with the drift `b`, on balls with
  `2βρ ≤ λ`.
* `exists_forall_energyFormH1_eq_setIntegral_and_sub_eq_neg_setIntegral_inner`: on an open set of
  finite measure, for the datum `f + ∂ᵢFⁱ` with `f ∈ Lʳ`, `r ≥ 1` and `n (2 - r) < 2 r`,
  subtracting the weak solution `w ∈ H¹₀` of `-∂ᵢ(aⁱʲ ∂ⱼw) = f` leaves the divergence datum alone.
* `exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg` and
  `exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_add_divergence`: the same for the datum
  `f + ∂ᵢFⁱ`, with error `K (ρ^(2 - n/r) ‖f‖_{Lʳ} + ρ^(1 - n/q) ‖F‖_{L^q}) / λ`, for the full
  operator with `c ≥ 0` on balls with `2βρ ≤ λ`, and without lower-order terms on every ball.
* `exists_forall_energyFormH1_nonneg_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg` and
  `exists_forall_energyFormH1_nonneg_ae_abs_sub_le_add_divergence`: the same for a weak
  supersolution, which lies within that error of a weak supersolution of the homogeneous equation.
* `exists_ae_abs_value_le_mul_add_of_memLp` and
  `exists_ae_abs_value_le_mul_add_of_memLp_divergence`: local boundedness,
  `|u| ≤ D (R^(-n/2) ‖u‖_{L²(B_R)} + R^(2 - n/r) ‖f‖_{Lʳ(B_R)} / λ)` on `B_{R/2}`, and its
  counterpart with `R^(1 - n/q) ‖F‖_{L^q(B_R)} / λ`.
* `exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence`: De Giorgi's interior
  oscillation estimate for the datum `f + ∂ᵢFⁱ`, with the same two terms.
* `exists_holderOnWith_preciseRepresentative_of_memLp` and
  `exists_holderOnWith_preciseRepresentative_of_memLp_divergence`: **De Giorgi's theorem with a
  right-hand side**, the Hölder continuity of the precise representative.
* `continuousOn_preciseRepresentative_of_forall_memLp`: for a weak solution with a right-hand
  side in `Lʳ` on compact subsets of `Ω`, `r ≥ 2` and `r > n/2`, the precise representative is
  continuous on `Ω`.
* `exists_continuousOn_ae_eq_of_forall_integral_inner_gradient_eq`: the same for Poisson's equation
  `-Δu = f` on an open subset of a finite-dimensional real inner product space.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.17, 8.22 and 8.24, and Lemma 8.23.
* Q. Han, F. Lin, *Elliptic Partial Differential Equations*, Chapter 4.
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter III, Lemma 2.1.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

namespace PDE

/-! ### Splitting off a datum on balls -/

/-- The common last step of splitting off a right-hand side on a ball `B = B(x₀, ρ) ⊆ Ω`: if
`w ∈ H¹₀(B)` has the same energy form as `u|_B` against `H¹₀(B)` and `|w| ≤ T`, then
`h = u|_B - w` solves the homogeneous equation `-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh + c h = 0` on `B` and
`|u - h| ≤ T`. -/
private theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_of_ae_abs_le
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {lam Lam beta gamma : ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ T : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hB : (⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega)
    (w : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
    (hw : ∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      energyFormH1 a b c (W1p.restrictL hB u) (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) =
        energyFormH1 a b c (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
          (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2))
    (hwbound : ∀ᵐ x ∂mu.restrict (ball x₀ ρ),
      |W1p.value (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x| ≤ T) :
    ∃ g : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        energyFormH1 a b c g (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
      ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value g x| ≤ T := by
  have hBell : UniformlyEllipticOn (ball x₀ ρ) a lam Lam := h.mono_set hB
  have hcoeff := memLp_energyIntegrand_of_bounds hBell.upper_nonneg
    (ha.mono_measure (Measure.restrict_mono hB le_rfl))
    (hb.mono_measure (Measure.restrict_mono hB le_rfl))
    (hc.mono_measure (Measure.restrict_mono hB le_rfl))
    (fun _x hx eta xi => hBell.upper_bound hx eta xi) (fun x hx => hb_bound x (hB hx))
    (fun x hx => hc_bound x (hB hx))
  refine ⟨W1p.restrictL hB u - (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2), fun v => ?_, ?_⟩
  · rw [energyFormH1_sub_left hcoeff, hw v, sub_self]
  filter_upwards [hwbound,
    W1p.value_sub_ae (W1p.restrictL hB u) (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2),
    W1p.value_restrictL_ae hB u] with x hx hxs hxr
  rwa [hxs, Pi.sub_apply, hxr, sub_sub_cancel]

/-- Local boundedness for a function within `K R^γ N / λ` of a solution of the homogeneous
equation on `B(x₀, R)`, as supplied by a splitting lemma: the form of
`TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_ae_abs_sub_le` with the splitting constant `K`
absorbed into `D`. -/
private theorem exists_ae_abs_value_le_mul_add_of_exists_ae_abs_sub_le [Nonempty ι]
    {lam Lam : ℝ} (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι}
      {R γ N : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∃ g : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2,
          energyFormH1 a 0 0 g (v : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ R), |W1p.value u x - W1p.value g x| ≤
          K * R ^ γ * N / lam) →
      0 ≤ N → 0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          R ^ γ * N / lam) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_abs_value_le_mul_add_of_ae_abs_sub_le (mu := mu) (lam := lam) (Lam := Lam)
  refine ⟨D * max 1 K, by positivity, ?_⟩
  intro Omega a u x₀ R γ N h ha hsplit hN hR hball
  have hlam := h.pos
  obtain ⟨g, hg, hug⟩ := hsplit
  filter_upwards [hbound h ha hg hug hR hball] with x hx
  set Q := R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu)
  set P := R ^ γ * N / lam
  have hmax := add_mul_le_max_one_mul_add (c := K) (by positivity : 0 ≤ Q)
    (div_nonneg (mul_nonneg (Real.rpow_nonneg hR.le γ) hN) hlam.le : 0 ≤ P)
  calc |W1p.value u x| ≤ D * (Q + K * P) := hx.trans_eq (by simp only [P]; ring)
    _ ≤ D * (max 1 K * (Q + P)) := by gcongr
    _ = _ := by ring

/-- Hölder continuity for a function within `K₀ ρ^γ N(B(x, ρ)) / λ` of a solution of the
homogeneous equation on every ball `B(x, ρ) ⊆ Ω` with `x ∈ K` and `ρ ≤ R`, as supplied by a
splitting lemma, where the norm `N` of the datum on a set is at most its norm `N(Ω)` on `Ω`: the
form of `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_forall_ae_abs_sub_le` with
`A = K₀ N(Ω) / λ` and the splitting constant `K₀` absorbed into `C`, for every exponent
`0 < α < α₀` with `α ≤ γ`. -/
theorem exists_holderOnWith_preciseRepresentative_of_forall_exists_ae_abs_sub_le
    [Nonempty ι] {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {γ K₀ : ℝ} {α : ℝ≥0}, 0 ≤ K₀ → 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ γ → ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {K : Set (EuclideanSpace ℝ ι)} {R : ℝ} {N : Set (EuclideanSpace ℝ ι) → ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ x ∈ K, ∀ ρ, 0 < ρ → ρ ≤ R → ball x ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∃ g : W1p mu ⟨ball x ρ, isOpen_ball⟩ 2,
          (∀ v : W1p0 mu ⟨ball x ρ, isOpen_ball⟩ 2,
            energyFormH1 a 0 0 g (v : W1p mu ⟨ball x ρ, isOpen_ball⟩ 2) = 0) ∧
          ∀ᵐ y ∂mu.restrict (ball x ρ), |W1p.value u y - W1p.value g y| ≤
            K₀ * ρ ^ γ * N (ball x ρ) / lam) →
      (∀ s ⊆ (Omega : Set (EuclideanSpace ℝ ι)), N s ≤ N Omega) → 0 ≤ N Omega →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            R ^ γ * N Omega / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_forall_ae_abs_sub_le (mu := mu) (lam := lam)
      (Lam := Lam)
  refine ⟨α₀, hα₀, hα₀1, fun {γ K₀ α} hK₀ hα hαα₀ hαγ => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hα hαα₀ hαγ
  refine ⟨C * max 1 K₀, by positivity, ?_⟩
  intro Omega a u K R N h ha hsplit hmono hN hR hRK
  have hlam := h.pos
  -- On every ball `B(x, ρ)`, `x ∈ K`, `ρ ≤ R`, the splitting error is at most
  -- `ρ^γ K₀ N(Ω) / λ`.
  refine (hhol (A := K₀ * N Omega / lam) h ha (fun x hx ρ hρ hρR => ?_) hR hRK).mono_const ?_
  · have hballρ : ball x ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := (ball_subset_ball hρR).trans
      ((ball_subset_thickening hx R).trans ((thickening_subset_cthickening R K).trans hRK))
    obtain ⟨g, hg, hug⟩ := hsplit x hx ρ hρ hρR hballρ
    refine ⟨g, hg, hug.mono fun y hy => hy.trans ?_⟩
    calc K₀ * ρ ^ γ * N (ball x ρ) / lam ≤ K₀ * ρ ^ γ * N Omega / lam := by
          gcongr
          exact hmono _ hballρ
      _ = _ := by ring
  · -- `C (Q + K₀ P) ≤ C max 1 K₀ (Q + P)`.
    refine Real.toNNReal_le_toNNReal ?_
    set Q := R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu)
    set P := R ^ γ * N Omega / lam
    have hmax := add_mul_le_max_one_mul_add (c := K₀) (by positivity : 0 ≤ Q)
      (div_nonneg (mul_nonneg (Real.rpow_nonneg hR.le γ) hN) hlam.le : 0 ≤ P)
    calc C * R ^ (-(α : ℝ)) * (Q + R ^ γ * (K₀ * N Omega / lam)) =
          C * R ^ (-(α : ℝ)) * (Q + K₀ * P) := by simp only [P]; ring
      _ ≤ C * R ^ (-(α : ℝ)) * (max 1 K₀ * (Q + P)) := by gcongr
      _ = _ := by ring

/-! ### A right-hand side in `Lʳ` -/

/-- **Splitting off the right-hand side on a ball, with a drift.** Let `n ≥ 1` be the dimension
and let `r ≥ 1` with `r > n/2`. There is `K > 0`, depending only on `n`, `r` and the normalization
of `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with
constants `λ, Λ`, let `b` be measurable with `‖b‖ ≤ β` on `Ω`, and let `u ∈ H¹(Ω)` be a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = f`, that is `a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, with
`f ∈ Lʳ(B(x₀, ρ))`, `B(x₀, ρ) ⊆ Ω` and `2βρ ≤ λ`. Then on `B = B(x₀, ρ)` there is a weak solution
`h ∈ H¹(B)` of the homogeneous equation `-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh = 0` with

`|u - h| ≤ K ρ^(2 - n/r) ‖f‖_{Lʳ(B)} / λ` almost everywhere on `B`.

This transfers estimates for the homogeneous equation to equations with a right-hand side. The
smallness `2βρ ≤ λ` is that of Stampacchia's bound with a drift on the ball,
`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_ae_abs_le_lowerOrder`. -/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_drift [Nonempty ι] {r : ℝ≥0}
    (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {lam Lam beta : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      MemLp f r (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 2 * beta * ρ ≤ lam →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a b 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal / lam := by
  obtain ⟨K, hK, hsolve⟩ :=
    exists_forall_energyFormH1_eq_setIntegral_ae_abs_le_lowerOrder (mu := mu) hr hrn
  refine ⟨K, hK, ?_⟩
  intro Omega a b lam Lam beta f u x₀ ρ h ha hb hb_bound hf hu hρ hball hsmall
  have hB : (⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega := hball
  -- The weak solution `w ∈ H¹₀(B)` of `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw = f` on `B`, and its bound;
  -- `u|_B - w` is the homogeneous part.
  obtain ⟨w, hw, hwbound⟩ :=
    hsolve (c := 0) (gamma := 0) (h.mono_set hball)
      (ha.mono_measure (Measure.restrict_mono hball le_rfl))
      (hb.mono_measure (Measure.restrict_mono hball le_rfl)) aestronglyMeasurable_const
      (fun x hx => hb_bound x (hball hx)) (fun _ _ => by simp) (fun _ _ => le_rfl) hsmall hf hρ
  exact exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_of_ae_abs_le (gamma := 0) h ha hb
    aestronglyMeasurable_const hb_bound (fun _ _ => by simp) hB w
    (fun v => (energyFormH1_restrictL_eq_setIntegral hB hu v).trans (hw v).symm) hwbound

/-- **Splitting off the right-hand side on a ball.** Let `n ≥ 1` be the dimension and let `r ≥ 1`
with `r > n/2`. There is `K > 0`, depending only on `n`, `r` and the normalization of `mu`, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ, Λ`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, that is
`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, with `f ∈ Lʳ(B(x₀, ρ))` and `B(x₀, ρ) ⊆ Ω`. Then on
`B = B(x₀, ρ)` there is a weak solution `h ∈ H¹(B)` of the homogeneous equation
`-∂ᵢ(aⁱʲ ∂ⱼh) = 0` with

`|u - h| ≤ K ρ^(2 - n/r) ‖f‖_{Lʳ(B)} / λ` almost everywhere on `B`.

This is the case `b = 0` of `TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_drift`.
-/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le [Nonempty ι] {r : ℝ≥0} (hr : 1 ≤ r)
    (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a 0 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal / lam := by
  obtain ⟨K, hK, hmain⟩ := exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_drift (mu := mu) hr hrn
  exact ⟨K, hK, fun h ha hf hu hρ hball => hmain (beta := 0) h ha aestronglyMeasurable_const
    (fun _ _ => by simp) hf hu hρ hball (by simpa using h.pos.le)⟩

/-- **Local boundedness of weak solutions with a right-hand side.** Let `n ≥ 1` be the dimension
and let `r ≥ 1` with `r > n/2`. There is `D > 0`, depending only on `λ`, `Λ`, `n`, `r` and the
normalization of `mu`, such that the following holds. Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f` with `f ∈ Lʳ(B(x₀, R))`. If `B(x₀, R) ⊆ Ω`, then almost everywhere on
`B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} / λ)`.

For `f = 0` this is `TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral`. -/
theorem exists_ae_abs_value_le_mul_add_of_memLp [Nonempty ι] {lam Lam : ℝ} {r : ℝ≥0}
    (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          R ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ R))).toReal / lam) := by
  obtain ⟨K, -, hsplit⟩ := exists_forall_energyFormH1_eq_zero_ae_abs_sub_le (mu := mu) hr hrn
  obtain ⟨D, hD, hbound⟩ := exists_ae_abs_value_le_mul_add_of_exists_ae_abs_sub_le (mu := mu)
    (lam := lam) (Lam := Lam) K
  exact ⟨D, hD, fun h ha hf hu hR hball =>
    hbound h ha (hsplit h ha hf hu hR hball) ENNReal.toReal_nonneg hR hball⟩

/-- **De Giorgi's theorem with a right-hand side.** Let `n ≥ 1` be the dimension. There is an
exponent `α₀ ∈ (0, 1]`, depending only on `λ`, `Λ`, `n` and the normalization of the additive Haar
measure `mu`, with the following property. Let `r ≥ 1` with `r > n/2`, and let `0 < α < α₀` with
`α ≤ 2 - n/r`. There is `C > 0`, depending only on these quantities, such that the following
holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let
`f ∈ Lʳ(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, that is
`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. If the closed `R`-thickening of a set `K` lies in
`Ω`, then the precise representative of `u` is Hölder continuous on `K` with exponent `α` and
constant

`C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + R^(2 - n/r) ‖f‖_{Lʳ(Ω)} / λ)`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). No regularity of the coefficients beyond
measurability is assumed. The exponent `α₀` is that of the homogeneous equation, so it does not
depend on `r`, and the Hölder exponent is limited only by it and by the Morrey gain `2 - n/r`. -/
theorem exists_holderOnWith_preciseRepresentative_of_memLp [Nonempty ι] {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r : ℝ≥0}, 1 ≤ r → (Fintype.card ι : ℝ) < 2 * r →
    ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ → (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r →
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict Omega)).toReal / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_forall_exists_ae_abs_sub_le (mu := mu)
      (lam := lam) (Lam := Lam)
  refine ⟨α₀, hα₀, hα₀1, fun {r} hr hrn {α} hα hαα₀ hαr => ?_⟩
  obtain ⟨K₀, hK₀, hsplit⟩ := exists_forall_energyFormH1_eq_zero_ae_abs_sub_le (mu := mu) hr hrn
  obtain ⟨C, hC, hhol⟩ := hhol hK₀.le hα hαα₀ hαr
  refine ⟨C, hC, fun {Omega a f u K R} h ha hf hu hR hRK => ?_⟩
  exact hhol (N := fun s => (eLpNorm f r (mu.restrict s)).toReal) h ha
    (fun _ _ ρ hρ _ hballρ =>
      hsplit h ha (hf.mono_measure (Measure.restrict_mono hballρ le_rfl)) hu hρ hballρ)
    (fun s hs => ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)))
    ENNReal.toReal_nonneg hR hRK

/-! ### A right-hand side in divergence form -/

/-- **Solving the Dirichlet problem with a divergence datum, with Stampacchia's bound.** Let
`n ≥ 1` be the dimension and let `q > 2` with `q > n`. There is `C > 0`, depending only on `n`,
`q` and the normalization of `mu`, such that the following holds. Let `a` be measurable and
uniformly elliptic on an open set `D` of finite measure with constants `λ, Λ`, and let
`F ∈ L^q(D; ℝⁿ)`. Then `-∂ᵢ(aⁱʲ ∂ⱼw) = ∂ᵢFⁱ` has a weak solution `w ∈ H¹₀(D)`, that is
`a(w, v) = -∫_D ⟪F, ∇v⟫` for every `v ∈ H¹₀(D)`, with

`|w| ≤ C ‖F‖_{L^q(D)} / λ · |D|^(1/n - 1/q)` almost everywhere on `D`.

The solution is given by Lax–Milgram,
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`, applied to
the functional `TauCeti.PDE.divergenceForcing F`, and the bound is
`TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow_divergence`. -/
theorem exists_forall_energyFormH1_eq_ae_abs_le_divergence [Nonempty ι] {q : ℝ≥0}
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}, mu D ≠ ∞ →
      UniformlyEllipticOn (D : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict D) → MemLp F q (mu.restrict D) →
      ∃ w : W1p0 mu D 2, (∀ v : W1p0 mu D 2,
        energyFormH1 a 0 0 (w : W1p mu D 2) (v : W1p mu D 2) =
          -∫ x in D, ⟪F x, W1p.gradient (v : W1p mu D 2) x⟫ ∂mu) ∧
        ∀ᵐ x ∂mu.restrict D, |W1p.value (w : W1p mu D 2) x| ≤
          C * (eLpNorm F q (mu.restrict D)).toReal / lam *
            mu.real D ^ ((Fintype.card ι : ℝ)⁻¹ - (q : ℝ)⁻¹) := by
  obtain ⟨C, hC, hstamp⟩ := exists_ae_abs_value_le_mul_div_mul_rpow_divergence (mu := mu) hq hqn
  refine ⟨C, hC, fun {D a lam Lam F} hD h ha hF => ?_⟩
  have : IsFiniteMeasure (mu.restrict (D : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hD
  -- The weak solution exists since `F ∈ L²(D)`.
  have hF2 : MemLp F 2 (mu.restrict D) :=
    hF.mono_exponent (by exact_mod_cast (show ((2 : ℝ≥0) : ℝ) ≤ q by exact_mod_cast hq.le))
  obtain ⟨w, hw⟩ := h.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top ha hD hF2
  exact ⟨w, hw, hstamp (c := 0) (gamma := 0) hD h ha
    aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hF hw⟩

/-- **Splitting off a right-hand side in divergence form on a ball.** Let `n` be the
dimension and let `q > 2` with `q > n`. There is `K > 0`, depending only on `n`, `q` and the
normalization of `mu`, such that the following holds. Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, that is `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`, with
`F ∈ L^q(B(x₀, ρ); ℝⁿ)` and `B(x₀, ρ) ⊆ Ω`. Then on `B = B(x₀, ρ)` there is a weak solution
`h ∈ H¹(B)` of the homogeneous equation `-∂ᵢ(aⁱʲ ∂ⱼh) = 0` with

`|u - h| ≤ K ρ^(1 - n/q) ‖F‖_{L^q(B)} / λ` almost everywhere on `B`.

The difference `u - h` is the solution in `H¹₀(B)` of the Dirichlet problem on `B` with datum
`∂ᵢFⁱ`, given with its bound by the case `b = 0`, `c = 0` of
`TauCeti.PDE.exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder`. -/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_divergence {q : ℝ≥0}
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a 0 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam := by
  obtain ⟨K, hK, hsolve⟩ :=
    exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder (mu := mu) hq hqn
  refine ⟨K, hK, fun {Omega a lam Lam F u x₀ ρ} h ha hF hu hball => ?_⟩
  have hB : (⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega := hball
  obtain ⟨w, hw, hwb⟩ := hsolve (b := 0) (c := 0) (beta := 0) (gamma := 0) (h.mono_set hball)
    (ha.mono_measure (Measure.restrict_mono hball le_rfl)) aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl)
    (by simpa using h.pos.le) hF
  exact exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_of_ae_abs_le (beta := 0) (gamma := 0) h
    ha aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ => by simp)
    (fun _ _ => by simp) hB w
    (fun v => (energyFormH1_restrictL_eq_neg_setIntegral_inner hB hu v).trans (hw v).symm) hwb

/-- **Local boundedness of weak solutions with a right-hand side in divergence form.** Let
`n ≥ 1` be the dimension and let `q > 2` with `q > n`. There is `D > 0`, depending only on `λ`,
`Λ`, `n`, `q` and the normalization of `mu`, such that the following holds. Let `a` be measurable
and uniformly elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with `F ∈ L^q(B(x₀, R); ℝⁿ)`. If `B(x₀, R) ⊆ Ω`, then almost everywhere on
`B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))} / λ)`. -/
theorem exists_ae_abs_value_le_mul_add_of_memLp_divergence [Nonempty ι] {lam Lam : ℝ}
    {q : ℝ≥0} (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ R))).toReal / lam) := by
  obtain ⟨K, -, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_divergence (mu := mu) hq hqn
  obtain ⟨D, hD, hbound⟩ := exists_ae_abs_value_le_mul_add_of_exists_ae_abs_sub_le (mu := mu)
    (lam := lam) (Lam := Lam) K
  exact ⟨D, hD, fun h ha hF hu hR hball =>
    hbound h ha (hsplit h ha hF hu hball) ENNReal.toReal_nonneg hR hball⟩

/-- **De Giorgi's theorem with a right-hand side in divergence form.** Let `n ≥ 1` be the
dimension. There is an exponent `α₀ ∈ (0, 1]`, depending only on `λ`, `Λ`, `n` and the
normalization of the additive Haar measure `mu`, with the following property. Let `q > 2` with
`q > n`, and let `0 < α < α₀` with `α ≤ 1 - n/q`. There is `C > 0`, depending only on these
quantities, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ, Λ`, let `F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, that is `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If the closed
`R`-thickening of a set `K` lies in `Ω`, then the precise representative of `u` is Hölder
continuous on `K` with exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + R^(1 - n/q) ‖F‖_{L^q(Ω)} / λ)`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). No regularity of the coefficients beyond
measurability is assumed. The exponent `α₀` is that of the homogeneous equation, so it does not
depend on `q`, and the Hölder exponent is limited only by it and by the Morrey gain `1 - n/q`. -/
theorem exists_holderOnWith_preciseRepresentative_of_memLp_divergence [Nonempty ι]
    {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q →
    ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict Omega)).toReal / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_forall_exists_ae_abs_sub_le (mu := mu)
      (lam := lam) (Lam := Lam)
  refine ⟨α₀, hα₀, hα₀1, fun {q} hq hqn {α} hα hαα₀ hαq => ?_⟩
  obtain ⟨K₀, hK₀, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_divergence (mu := mu) hq hqn
  obtain ⟨C, hC, hhol⟩ := hhol hK₀.le hα hαα₀ hαq
  refine ⟨C, hC, fun {Omega a F u K R} h ha hF hu hR hRK => ?_⟩
  exact hhol (N := fun s => (eLpNorm F q (mu.restrict s)).toReal) h ha
    (fun _ _ _ _ _ hballρ =>
      hsplit h ha (hF.mono_measure (Measure.restrict_mono hballρ le_rfl)) hu hballρ)
    (fun s hs => ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)))
    ENNReal.toReal_nonneg hR hRK

/-! ### A right-hand side `f + ∂ᵢFⁱ` -/

/-- The smaller of the scaling exponents `2 - n/r` and `1 - n/q` is positive whenever
`0 ≤ n < 2r` and `n < q`. These are the Morrey gains of a datum in `Lʳ` and of a divergence
datum in `L^q` in dimension `n`, the exponents of `ρ` in the bounds of a solution on a ball of
radius `ρ`. -/
theorem min_sub_div_pos {n : ℝ} {r q : ℝ≥0} (hn : 0 ≤ n) (hrn : n < 2 * r) (hqn : n < q) :
    0 < min (2 - n / r) (1 - n / q) := by
  have hr0 : (0 : ℝ) < r := by linarith only [hrn, hn]
  have hq0 : (0 : ℝ) < q := hn.trans_lt hqn
  exact lt_min (sub_pos.2 ((div_lt_iff₀ hr0).2 (by linarith only [hrn])))
    (sub_pos.2 ((div_lt_one hq0).2 hqn))

/-- Below a positive exponent `α₀` and the Morrey gain `2 - n/r`, for `0 ≤ n < 2r`, there is a
positive exponent `α : ℝ≥0`. -/
theorem exists_pos_lt_and_lt_two_sub_div {n α₀ : ℝ} {r : ℝ≥0} (hα₀ : 0 < α₀) (hn : 0 ≤ n)
    (hrn : n < 2 * r) : ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ) < α₀ ∧ (α : ℝ) < 2 - n / r := by
  have hr0 : (0 : ℝ) < r := by linarith only [hrn, hn]
  have hgain : 0 < 2 - n / r := sub_pos.2 ((div_lt_iff₀ hr0).2 (by linarith only [hrn]))
  obtain ⟨α, hα, hαm⟩ := exists_between (lt_min hα₀ hgain)
  refine ⟨α.toNNReal, Real.toNNReal_pos.2 hα, ?_⟩
  rw [Real.coe_toNNReal _ hα.le]
  simpa only [lt_min_iff] using hαm

/-- Below a positive exponent `α₀` and the Morrey gains `2 - n/r` and `1 - n/q`, for
`0 ≤ n < 2r` and `n < q`, there is a positive exponent `α : ℝ≥0`. -/
theorem exists_pos_lt_and_lt_two_sub_div_and_lt_one_sub_div {n α₀ : ℝ} {r q : ℝ≥0}
    (hα₀ : 0 < α₀) (hn : 0 ≤ n) (hrn : n < 2 * r) (hqn : n < q) :
    ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ) < α₀ ∧ (α : ℝ) < 2 - n / r ∧ (α : ℝ) < 1 - n / q := by
  obtain ⟨α, hα, hαm⟩ := exists_between (lt_min hα₀ (min_sub_div_pos hn hrn hqn))
  refine ⟨α.toNNReal, Real.toNNReal_pos.2 hα, ?_⟩
  rw [Real.coe_toNNReal _ hα.le]
  simpa only [lt_min_iff] using hαm

/-- For `0 < α < 1` some exponent `q > max 2 n` has Morrey gain `1 - n/q ≥ α`, namely
`q = (n + 2) / (1 - α)`. -/
theorem exists_le_one_sub_div {n α : ℝ} (hn : 0 ≤ n) (hα : 0 < α) (hα1 : α < 1) :
    ∃ q : ℝ≥0, 2 < (q : ℝ) ∧ n < q ∧ α ≤ 1 - n / q := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  refine ⟨((n + 2) / (1 - α)).toNNReal, ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h1α]
    nlinarith
  · rw [lt_div_iff₀ h1α]
    nlinarith
  · rw [div_div_eq_mul_div, le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith

/-- **Splitting off a scalar datum.** Let `n ≥ 1` be the dimension and let `r ≥ 1` with
`n (2 - r) < 2 r`, that is `r > 2n/(n+2)`, the range in which `v ↦ ∫_Ω f v` is continuous on
`H¹₀(Ω)`; this holds in particular for `r > n/2`. On `Ω` of finite measure, let `a` be
measurable and uniformly elliptic, let `f ∈ Lʳ(Ω)`, and let `u ∈ H¹(Ω)` satisfy
`a(u, v) = ∫_Ω f v - ∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`, the weak form of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`. Then there is a weak solution `w ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼw) = f`, and
`u - w` satisfies `a(u - w, v) = -∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`: it solves the equation with
the divergence datum alone and has the boundary values of `u`. -/
theorem exists_forall_energyFormH1_eq_setIntegral_and_sub_eq_neg_setIntegral_inner [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hfin : mu (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f r (mu.restrict Omega)) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) :
    ∃ w : W1p0 mu Omega 2,
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (w : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u - (w : W1p mu Omega 2)) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu := by
  obtain ⟨w, hw, -⟩ := h.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp (c := 0)
    (gamma := 0) ha aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hfin hr
    hrn hf
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) h.upper_nonneg ha
      aestronglyMeasurable_const aestronglyMeasurable_const (fun _ hx => h.upper_bound hx)
      (fun _ _ => by simp) (fun _ _ => by simp)
  exact ⟨w, hw, fun v => by rw [energyFormH1_sub_left (b := 0) (c := 0) hcoeff, hu v, hw v]; ring⟩

/-- **Splitting off a right-hand side `f + ∂ᵢFⁱ` on a ball, for the full operator with a
nonnegative mass term.** Let `n ≥ 1` be the dimension, let `r ≥ 1` with `r > n/2`, and let `q > 2`
with `q > n`. There is `K > 0`, depending only on `n`, `r`, `q` and the normalization of `mu`, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ, Λ`, let `b` be measurable with `‖b‖ ≤ β` on `Ω`, let `c` be measurable, bounded and
nonnegative on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`, that is `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every
`v ∈ H¹₀(Ω)`, with `f ∈ Lʳ(B(x₀, ρ))`, `F ∈ L^q(B(x₀, ρ); ℝⁿ)`, `B(x₀, ρ) ⊆ Ω` and `2βρ ≤ λ`. Then
on `B = B(x₀, ρ)` there is a weak solution `h ∈ H¹(B)` of the homogeneous equation
`-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh + c h = 0` with

`|u - h| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` almost everywhere on `B`.

The difference `u - h` is the solution in `H¹₀(B)` of the Dirichlet problem with the datum
`f + ∂ᵢFⁱ`,
`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder`.
-/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ ρ)) → MemLp F q (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 2 * beta * ρ ≤ lam →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a b c h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
            ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam := by
  obtain ⟨K, hK, hsolve⟩ :=
    exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder
      (mu := mu) hr hrn hq hqn
  refine ⟨K, hK, ?_⟩
  intro Omega a b c lam Lam beta gamma f F u x₀ ρ h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu
    hball hsmall
  have hres : mu.restrict (ball x₀ ρ) ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  obtain ⟨w, hw, hwb⟩ := hsolve (h.mono_set hball) (ha.mono_measure hres) (hb.mono_measure hres)
    (hc.mono_measure hres) (fun x hx => hb_bound x (hball hx)) (fun x hx => hc_bound x (hball hx))
    (fun x hx => hc_nonneg x (hball hx)) hsmall hf hF
  exact exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_of_ae_abs_le h ha hb hc hb_bound hc_bound
    hball w (fun v => by
      rw [energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner hball hu v, hw v]
      simp only [Opens.coe_mk]) hwb

/-- **Splitting off a right-hand side `f + ∂ᵢFⁱ` on a ball.** Let `n ≥ 1` be the dimension, let
`r ≥ 1` with `r > n/2`, and let `q > 2` with `q > n`. There is `K > 0`, depending only on `n`,
`r`, `q` and the normalization of `mu`, such that the following holds. Let `a` be measurable and
uniformly elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`, that is `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`, with
`f ∈ Lʳ(B(x₀, ρ))`, `F ∈ L^q(B(x₀, ρ); ℝⁿ)` and `B(x₀, ρ) ⊆ Ω`. Then on `B = B(x₀, ρ)` there is a
weak solution `h ∈ H¹(B)` of the homogeneous equation `-∂ᵢ(aⁱʲ ∂ⱼh) = 0` with

`|u - h| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` almost everywhere on `B`.

This is the case `b = 0`, `c = 0` of
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`.
-/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ ρ)) → MemLp F q (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a 0 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
            ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam := by
  obtain ⟨K, hK, hmain⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
      (mu := mu) hr hrn hq hqn
  exact ⟨K, hK, fun h ha hf hF hu hball => hmain (b := 0) (c := 0) (beta := 0) (gamma := 0) h
    ha aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => le_rfl) hf hF hu hball (by simpa using h.pos.le)⟩

/-- **Splitting off a right-hand side `f + ∂ᵢFⁱ` from a supersolution on a ball, for the full
operator with a nonnegative mass term.** Let `n ≥ 1` be the dimension, let `r ≥ 1` with `r > n/2`,
and let `q > 2` with `q > n`. There is `K > 0`, depending only on `n`, `r`, `q` and the
normalization of `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic
on `Ω` with constants `λ, Λ`, let `b` be measurable with `‖b‖ ≤ β` on `Ω`, let `c` be measurable,
bounded and nonnegative on `Ω`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every
nonnegative `v ∈ H¹₀(Ω)`, with `f ∈ Lʳ(B(x₀, ρ))`, `F ∈ L^q(B(x₀, ρ); ℝⁿ)`, `B(x₀, ρ) ⊆ Ω` and
`2βρ ≤ λ`. Then on `B = B(x₀, ρ)` there is a weak supersolution `h ∈ H¹(B)` of the homogeneous
equation, `a(h, v) ≥ 0` for every nonnegative `v ∈ H¹₀(B)`, with

`|u - h| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` almost everywhere on `B`.

The difference `u - h` is the solution in `H¹₀(B)` of the Dirichlet problem with the datum
`f + ∂ᵢFⁱ`,
`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder`.
-/
theorem exists_forall_energyFormH1_nonneg_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ ρ)) → MemLp F q (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
              energyFormH1 a b c u (v : W1p mu Omega 2)) →
      ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 2 * beta * ρ ≤ lam →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          (∀ᵐ x ∂mu.restrict (ball x₀ ρ),
            0 ≤ W1p.value (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x) →
          0 ≤ energyFormH1 a b c h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
            ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam := by
  obtain ⟨K, hK, hsolve⟩ :=
    exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder
      (mu := mu) hr hrn hq hqn
  refine ⟨K, hK, ?_⟩
  intro Omega a b c lam Lam beta gamma f F u x₀ ρ h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu
    hball hsmall
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hres : mu.restrict (ball x₀ ρ) ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have hBell : UniformlyEllipticOn (ball x₀ ρ) a lam Lam := h.mono_set hball
  have hbB : ∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta := fun x hx => hb_bound x (hball hx)
  have hcB : ∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma := fun x hx => hc_bound x (hball hx)
  obtain ⟨w, hw, hwb⟩ := hsolve hBell (ha.mono_measure hres) (hb.mono_measure hres)
    (hc.mono_measure hres) hbB hcB (fun x hx => hc_nonneg x (hball hx)) hsmall hf hF
  have hcoeff := memLp_energyIntegrand_of_bounds (Omega := B) hBell.upper_nonneg
    (ha.mono_measure hres) (hb.mono_measure hres) (hc.mono_measure hres)
    (fun _x hx eta xi => hBell.upper_bound hx eta xi) hbB hcB
  -- `h = u|_B - w` is a supersolution of the homogeneous equation, and `u - h = w` on `B`.
  refine ⟨W1p.restrictL hB u - (w : W1p mu B 2), fun v hv => ?_, ?_⟩
  · rw [energyFormH1_sub_left hcoeff, hw v, sub_nonneg]
    exact setIntegral_sub_setIntegral_inner_le_energyFormH1_restrictL hB hu v hv
  filter_upwards [hwb, W1p.value_sub_ae (W1p.restrictL hB u) (w : W1p mu B 2),
    W1p.value_restrictL_ae hB u] with x hx hxs hxr
  rwa [hxs, Pi.sub_apply, hxr, sub_sub_cancel]

/-- **Splitting off a right-hand side `f + ∂ᵢFⁱ` from a supersolution on a ball.** Let `n ≥ 1` be
the dimension, let `r ≥ 1` with `r > n/2`, and let `q > 2` with `q > n`. There is `K > 0`,
depending only on `n`, `r`, `q` and the normalization of `mu`, such that the following holds. Let
`a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a
weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≥ f + ∂ᵢFⁱ`, that is
`∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every nonnegative `v ∈ H¹₀(Ω)`, with
`f ∈ Lʳ(B(x₀, ρ))`, `F ∈ L^q(B(x₀, ρ); ℝⁿ)` and `B(x₀, ρ) ⊆ Ω`. Then on `B = B(x₀, ρ)` there is a
weak supersolution `h ∈ H¹(B)` of the homogeneous equation, `a(h, v) ≥ 0` for every nonnegative
`v ∈ H¹₀(B)`, with

`|u - h| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` almost everywhere on `B`.

This is the case `b = 0`, `c = 0` of
`TauCeti.PDE.exists_forall_energyFormH1_nonneg_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`.
-/
theorem exists_forall_energyFormH1_nonneg_ae_abs_sub_le_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ ρ)) → MemLp F q (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
              energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          (∀ᵐ x ∂mu.restrict (ball x₀ ρ),
            0 ≤ W1p.value (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x) →
          0 ≤ energyFormH1 a 0 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
            ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam := by
  obtain ⟨K, hK, hmain⟩ :=
    exists_forall_energyFormH1_nonneg_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
      (mu := mu) hr hrn hq hqn
  exact ⟨K, hK, fun h ha hf hF hu hball => hmain (b := 0) (c := 0) (beta := 0) (gamma := 0) h
    ha aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => le_rfl) hf hF hu hball (by simpa using h.pos.le)⟩

/-- The splitting `TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_add_divergence`
on every ball `B(x₀, ρ)` with `ρ ≤ R` inside a set `S` carrying `f` and `F`, bounded through the
norms of `f` and `F` on `S` and the power `ρ^γ` of the smaller Morrey gain
`γ = min (2 - n/r) (1 - n/q)`: the comparison hypothesis of
`TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_forall_ae_abs_sub_le` and
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_forall_ae_abs_sub_le`. -/
private theorem exists_forall_exists_ae_abs_sub_le_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ} {S : Set (EuclideanSpace ℝ ι)},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict S) → MemLp F q (mu.restrict S) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      ball x₀ R ⊆ S → S ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ ρ, 0 < ρ → ρ ≤ R → ∃ g : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a 0 0 g (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value g x| ≤
          ρ ^ min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q) *
            (K * (R ^ (2 - (Fintype.card ι : ℝ) / r -
                  min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)) *
                (eLpNorm f r (mu.restrict S)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q -
                  min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)) *
                (eLpNorm F q (mu.restrict S)).toReal) / lam) := by
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_add_divergence (mu := mu) hr hrn hq hqn
  refine ⟨K, hK, fun {Omega a lam Lam f F u x₀ R S} h ha hf hF hu hball hS ρ hρ hρR => ?_⟩
  have hρS : ball x₀ ρ ⊆ S := (ball_subset_ball hρR).trans hball
  obtain ⟨g, hg, hug⟩ := hsplit h ha (hf.mono_measure (Measure.restrict_mono hρS le_rfl))
    (hF.mono_measure (Measure.restrict_mono hρS le_rfl)) hu (hρS.trans hS)
  refine ⟨g, hg, ?_⟩
  have hfρ : (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal ≤
      (eLpNorm f r (mu.restrict S)).toReal :=
    lpNorm_mono_measure hf (Measure.restrict_mono hρS le_rfl)
  have hFρ : (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal ≤
      (eLpNorm F q (mu.restrict S)).toReal :=
    lpNorm_mono_measure hF (Measure.restrict_mono hρS le_rfl)
  -- `ρ^δ ≤ R^(δ - γ) ρ^γ` for both gains `δ ≥ γ`.
  set γ := min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)
  have hpow : ∀ δ, γ ≤ δ → ρ ^ δ ≤ R ^ (δ - γ) * ρ ^ γ := fun δ hδ =>
    Real.rpow_le_rpow_sub_mul_rpow hρ (Real.rpow_le_rpow hρ.le hρR (sub_nonneg.2 hδ))
  have h₁ := hpow _ (min_le_left _ _)
  have h₂ := hpow _ (min_le_right _ _)
  have := h.pos
  have hR : 0 < R := hρ.trans_le hρR
  filter_upwards [hug] with x hx
  refine hx.trans ?_
  calc _ ≤ K * (R ^ (2 - (Fintype.card ι : ℝ) / r - γ) * ρ ^ γ *
          (eLpNorm f r (mu.restrict S)).toReal + R ^ (1 - (Fintype.card ι : ℝ) / q - γ) *
            ρ ^ γ * (eLpNorm F q (mu.restrict S)).toReal) / lam := by gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
/-- The bound of `TauCeti.PDE.exists_forall_exists_ae_abs_sub_le_of_memLp_add_divergence` at
`ρ = R`: the factors `R^(δ - γ)` recombine with `R^γ` into the Morrey gains. -/
private theorem rpow_min_mul_eq {r q : ℝ≥0} {K R lam A₁ A₂ : ℝ} (hR : 0 < R) :
    R ^ min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q) *
      (K * (R ^ (2 - (Fintype.card ι : ℝ) / r -
            min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)) * A₁ +
          R ^ (1 - (Fintype.card ι : ℝ) / q -
            min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)) * A₂) / lam) =
    K * ((R ^ (2 - (Fintype.card ι : ℝ) / r) * A₁ +
      R ^ (1 - (Fintype.card ι : ℝ) / q) * A₂) / lam) := by
  set γ := min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)
  have hpow : ∀ δ, R ^ (δ - γ) * R ^ γ = R ^ δ := fun δ => by
    rw [← Real.rpow_add hR, sub_add_cancel]
  calc _ = K * (R ^ (2 - (Fintype.card ι : ℝ) / r - γ) * R ^ γ * A₁ +
        R ^ (1 - (Fintype.card ι : ℝ) / q - γ) * R ^ γ * A₂) / lam := by ring
    _ = _ := by rw [hpow, hpow]; ring

/-- **De Giorgi's interior oscillation estimate with a right-hand side `f + ∂ᵢFⁱ`.** Let `n ≥ 1`
be the dimension. There is an exponent `α₀ ∈ (0, 1]`, depending only on `λ`, `Λ`, `n` and the
normalization of `mu`, with the following property. Let `r ≥ 1` with `r > n/2`, let `q > 2` with
`q > n`, and let `0 < α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is `C > 0`, depending
only on these quantities, such that the following holds. Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with `f ∈ Lʳ(B(x₀, R))` and `F ∈ L^q(B(x₀, R); ℝⁿ)`. If `B(x₀, R) ⊆ Ω`
and `0 < s ≤ R/2`, then almost everywhere on `B(x₀, s)` the function `u` takes values in an
interval of length

`C (s / R)^α (R^(-n/2) ‖u‖_{L²(B(x₀, R))} +`
`(R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} + R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`.

So the oscillation decays with every exponent below De Giorgi's exponent `α₀` of the homogeneous
equation and at most the Morrey gains `2 - n/r` and `1 - n/q` of the data. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence [Nonempty ι]
    {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 ≤ r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ}, 0 < α → α < α₀ →
    α ≤ 2 - (Fintype.card ι : ℝ) / r → α ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R s : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < s → s ≤ R / 2 → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ s), W1p.value u x ∈ Icc m' (m' + C * (s / R) ^ α *
        (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam)) := by
  obtain ⟨α₀, hα₀, hα₀1, hosc⟩ :=
    exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_forall_ae_abs_sub_le (mu := mu) (lam := lam)
      (Lam := Lam)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨K, -, hcmp⟩ :=
    exists_forall_exists_ae_abs_sub_le_of_memLp_add_divergence (mu := mu) hr hrn hq hqn
  -- The comparison error carries the smaller Morrey gain `min (2 - n/r) (1 - n/q) ≥ α`.
  obtain ⟨C, hC, hosc⟩ := hosc hα hαα₀ (le_min hαr hαq)
  refine ⟨C * max 1 K, by positivity, ?_⟩
  intro Omega a f F u x₀ R s h ha hf hF hu hs hsR hball
  have hR : 0 < R := by linarith only [hs, hsR]
  obtain ⟨m', hm'⟩ := hosc h ha (hcmp h ha hf hF hu subset_rfl hball) hs hsR hball
  refine ⟨m', ?_⟩
  set Q := R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu)
  set P := (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
    R ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam
  have hlen : C * (s / R) ^ α * (Q + K * P) ≤ C * max 1 K * (s / R) ^ α * (Q + P) :=
    (mul_le_mul_of_nonneg_left (add_mul_le_max_one_mul_add (by positivity)
      (by have := h.pos; positivity)) (by positivity)).trans_eq (by ring)
  filter_upwards [hm'] with x hx
  rw [rpow_min_mul_eq hR] at hx
  exact ⟨hx.1, hx.2.trans (by linarith only [hlen])⟩

/-! ### Continuity for a locally integrable right-hand side -/

open scoped Distributions

/-- **Continuity of weak solutions with a locally integrable right-hand side.** Let `n ≥ 1` be the
dimension and let `r ≥ 2` with `r > n/2`. Let `a` be measurable and uniformly elliptic on `Ω`, and
let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f` against test functions, `a(u, φ) = ∫_Ω f φ`, where `f`
lies in `Lʳ` on every compact subset of `Ω`. Then the precise representative of `u`, which agrees
with `u` almost everywhere on `Ω` (`TauCeti.W1p.ae_eq_preciseRepresentative`), is continuous on
`Ω`.

No integrability of `f` on all of `Ω` is assumed. On each ball `B` whose closure lies in `Ω`, the
equation holds against all of `H¹₀(B)` (`TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral`,
which uses `f ∈ L²(B)`), and De Giorgi's theorem with a right-hand side,
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp`, makes the restriction of `u`
Hölder continuous on the concentric ball of half the radius. -/
theorem continuousOn_preciseRepresentative_of_forall_memLp [Nonempty ι] {lam Lam : ℝ}
    {r : ℝ≥0} (hr : 2 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {u : W1p mu Omega 2}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hf : ∀ K, IsCompact K → K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      MemLp f r (mu.restrict K))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu) :
    ContinuousOn (preciseRepresentative mu (W1p.value u)) Omega := by
  -- Any exponent below De Giorgi's `α₀` and the Morrey gain `2 - n/r` will do.
  obtain ⟨α₀, hα₀, -, hhol⟩ := exists_holderOnWith_preciseRepresentative_of_memLp
    (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨α, hα, hαα₀, hαr⟩ := exists_pos_lt_and_lt_two_sub_div hα₀ (Nat.cast_nonneg _) hrn
  obtain ⟨C, -, hhol⟩ := hhol (one_le_two.trans hr) hrn hα hαα₀ hαr.le
  intro x hx
  -- Work on a ball `B = B(x, ε)` whose closure lies in `Ω`.
  obtain ⟨ε, hε, hεΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x ε, isOpen_ball⟩
  have hBΩ : B ≤ Omega := ball_subset_closedBall.trans hεΩ
  have : IsFiniteMeasure (mu.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hfB : MemLp f r (mu.restrict B) := (hf _ (isCompact_closedBall x ε) hεΩ).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hB : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam := h.mono_set hBΩ
  have haB : AEStronglyMeasurable a (mu.restrict B) :=
    ha.mono_measure (Measure.restrict_mono hBΩ le_rfl)
  have huB := forall_energyFormH1_restrictL_eq_setIntegral hBΩ
    (memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0) hB.upper_nonneg
      haB aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hy eta xi => hB.upper_bound hy eta xi) (fun _ _ => by simp) (fun _ _ => by simp))
    hu (hfB.mono_exponent (by exact_mod_cast hr))
  -- De Giorgi's theorem on `B`, on the closed ball of radius `ε / 2`.
  have hK : cthickening (ε / 4) (closedBall x (ε / 2)) ⊆ (B : Set (EuclideanSpace ℝ ι)) := by
    rw [cthickening_closedBall (by positivity) (by positivity)]
    exact closedBall_subset_ball (by linarith)
  have hcont : ContinuousAt (preciseRepresentative mu (W1p.value (W1p.restrictL hBΩ u))) x :=
    ((hhol hB haB hfB huB (by positivity) hK).continuousOn hα).continuousAt
      (closedBall_mem_nhds x (by positivity))
  -- Near `x`, the precise representatives of `u` and of its restriction to `B` agree.
  have heq : preciseRepresentative mu (W1p.value (W1p.restrictL hBΩ u)) =ᶠ[𝓝 x]
      preciseRepresentative mu (W1p.value u) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with y hy
    exact preciseRepresentative_congr_ae_nhds (isOpen_ball.mem_nhds hy)
      (W1p.value_restrictL_ae hBΩ u)
  exact (hcont.congr heq).continuousWithinAt

open InnerProductSpace in
open scoped Gradient InnerProductSpace in
/-- **Continuity of weak solutions of Poisson's equation.** Let `E` be a real inner product space
of finite dimension `n ≥ 1` with its volume, and let `r ≥ 2` with `r > n/2`. If `u ∈ H¹(Ω)` solves
`-Δu = f` weakly, `∫_Ω ⟪∇u, ∇φ⟫ = ∫_Ω f φ` for every test function `φ` on `Ω`, where `f` lies in
`Lʳ` on every compact subset of `Ω`, then `u` agrees almost everywhere on `Ω` with a function that
is continuous on `Ω`.

This is the case `a = 1` of `TauCeti.PDE.continuousOn_preciseRepresentative_of_forall_memLp`,
transported to `E` through the coordinates of an orthonormal basis. -/
theorem exists_continuousOn_ae_eq_of_forall_integral_inner_gradient_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] {r : ℝ≥0} (hr : 2 ≤ r) (hrn : (finrank ℝ E : ℝ) < 2 * r)
    {Omega : Opens E} {f : E → ℝ} {u : W1p volume Omega 2}
    (hf : ∀ K, IsCompact K → K ⊆ (Omega : Set E) → MemLp f r (volume.restrict K))
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x in Omega, f x * φ x) :
    ∃ g : E → ℝ, ContinuousOn g Omega ∧ W1p.value u =ᵐ[volume.restrict Omega] g := by
  set n := finrank ℝ E
  have : Nonempty (Fin n) := ⟨⟨0, Module.finrank_pos⟩⟩
  -- Orthonormal coordinates `e : E ≃ ℝⁿ`, with inverse `g`, and `Ω' = e(Ω)`.
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  let g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] E := e.symm.toAffineIsometryEquiv
  have heg : ∀ x, g (e x) = x := fun x => by simp [g]
  let Ω' : Opens (EuclideanSpace ℝ (Fin n)) := ⟨g ⁻¹' Omega, Omega.isOpen.preimage g.continuous⟩
  have hΩ : (Omega : Set E) = e ⁻¹' Ω' := by ext x; simp [Ω', heg]
  have hg : MeasurePreserving g volume volume := by
    simpa [g] using e.symm.measurePreserving
  set u' := W1p.compAffineIsometryEquivL g (U := Ω') rfl u
  have hf' : ∀ K, IsCompact K → K ⊆ (Ω' : Set (EuclideanSpace ℝ (Fin n))) →
      MemLp (f ∘ g) r (volume.restrict K) := fun _ hK hKΩ =>
    g.toHomeomorph.memLp_comp_restrict_of_forall_isCompact hg hf hK hKΩ
  have hu' : ∀ φ' : 𝓓(Ω', ℝ), energyFormH1 (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u'
      (W1p.ofTestFunctionₗ volume Ω' 2 φ') = ∫ y in Ω', (f ∘ g) y * φ' y := by
    -- The weak equation on `Ω'` is the one on `Ω` read in the coordinates `g`.
    intro φ'
    rw [energyFormH1_one_zero_zero_eq_inner, L2.inner_def]
    refine (integral_congr_ae ?_).trans
      (W1p.setIntegral_inner_gradient_compAffineIsometryEquivL_eq_setIntegral_mul e.symm rfl u hu
        φ')
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω') 2 φ'] with y hφy
    rw [W1p.gradient_ofTestFunctionₗ, hφy]
  have hw := continuousOn_preciseRepresentative_of_forall_memLp (mu := volume)
    (a := fun _ => 1) (f := f ∘ g) (u := u') hr (by simpa [n] using hrn)
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hf' hu'
  set w := preciseRepresentative volume (W1p.value u' : EuclideanSpace ℝ (Fin n) → ℝ)
  have huw : W1p.value u' =ᵐ[volume.restrict Ω'] w := W1p.ae_eq_preciseRepresentative u'
  refine ⟨w ∘ e, hw.comp e.continuous.continuousOn fun x hx => by rwa [hΩ] at hx, ?_⟩
  -- Pull the identity `u ∘ g = w` on `Ω'` back along `e`.
  have hres : MeasurePreserving e (volume.restrict Omega) (volume.restrict Ω') := by
    rw [hΩ]
    exact e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  filter_upwards [hres.quasiMeasurePreserving.ae_eq_comp
    ((W1p.value_compAffineIsometryEquivL_ae g (U := Ω') rfl u).symm.trans huw)] with x hx
  simpa [heg] using hx

end PDE

end TauCeti
