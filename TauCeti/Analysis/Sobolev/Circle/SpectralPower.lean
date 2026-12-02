/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Sobolev.Circle.Laplacian
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Spectral powers of `1 - ∂²` on the circle

On the circle `AddCircle T`, `T ≠ 0`, the operator `L = 1 + Δ = 1 - ∂²` multiplies the Fourier
monomial `e^{2πinx/T}` by `1 + (2πn/T)² ≥ 1`. This file realizes `L` as an unbounded operator on
the Fourier-coefficient space `H⁰` with domain `H²` (`TauCeti.CircleSobolev.oneAddLaplacian`), the
model on the simplest closed manifold of the realization of `1 + ∇*∇` on a compact base, and
computes the spectral powers `L^{-s}` and `L^s` of `LinearPMap.negPow` and `LinearPMap.posPow`
explicitly.

* `L` is self-adjoint (`TauCeti.CircleSobolev.isSelfAdjoint_oneAddLaplacian`), it has compact
  resolvent when the values lie in a finite-dimensional space
  (`TauCeti.CircleSobolev.hasCompactResolvent_oneAddLaplacian`, by Rellich's theorem for
  `H² → H⁰`), and it is strictly positive: `‖u‖² ≤ re ⟪L u, u⟫`
  (`TauCeti.CircleSobolev.norm_sq_le_re_inner_oneAddLaplacian`), so its kernel is zero.
* Its eigenvalues are the numbers `1 + (2πn/T)²`, `n ∈ ℤ`
  (`TauCeti.CircleSobolev.exists_oneAddLaplacian_eq_smul_iff`), with the Fourier monomials as
  eigenvectors (`TauCeti.CircleSobolev.oneAddLaplacian_single`).
* For real `s ≥ 0` the Fourier monomials are eigenvectors of `L^{-s}` and `L^s`, for the
  eigenvalues `(1 + (2πn/T)²)^{∓s}` (`TauCeti.CircleSobolev.negPow_oneAddLaplacian_single`,
  `TauCeti.CircleSobolev.posPow_oneAddLaplacian_single`), and `L^{-s}` is the Fourier multiplier
  with symbol `(1 + (2πn/T)²)^{-s}`, which maps `H⁰` into `H^{2s}`
  (`TauCeti.CircleSobolev.negPow_oneAddLaplacian_eq`,
  `TauCeti.CircleSobolev.coeff_negPow_oneAddLaplacian`). This symbol is elliptic of order `-2s`
  (`TauCeti.CircleSobolev.isTheta_one_add_laplacianSymbol_rpow`), so the domain of `L^s` is
  exactly `H^{2s}` (`TauCeti.CircleSobolev.mem_domain_posPow_oneAddLaplacian_iff`), on which `L^s`
  multiplies the Fourier coefficients by `(1 + (2πn/T)²)^s`
  (`TauCeti.CircleSobolev.coeff_posPow_oneAddLaplacian`).

On the circle of length `2π`, `L` has the eigenvalues `1 + k²`, which are `1, 2, 5` for
`k = 0, 1, 2`, and `L^{-1/2}` multiplies `e^{ikx}` by `(1 + k²)^{-1/2}`
(`TauCeti.CircleSobolev.negPow_one_half_oneAddLaplacian_two_pi_single`), which is `1, 1/√2, 1/√5`
for `k = 0, 1, 2`
(`TauCeti.CircleSobolev.negPow_one_half_oneAddLaplacian_two_pi_single_zero_one_two`).
At the constant mode `k = 0` the eigenvalue of `L` is `1`, not the eigenvalue `0` of `Δ`, so every
power of `L` fixes the constants.

## Main definitions

* `TauCeti.CircleSobolev.oneAddLaplacian T`: the operator `1 - ∂²` on `H⁰` with domain `H²`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4 (Sobolev
  spaces, including those of the torus through Fourier series).
-/

public section

noncomputable section

open Asymptotics Complex Filter Real
open scoped NNReal InnerProductSpace

namespace TauCeti.CircleSobolev

variable {T : ℝ}

/-! ### The operator `1 - ∂²` on `H⁰` -/

section Operator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable (F) in
/-- The bounded operator `1 + Δ : H² → H⁰`. -/
private def laplacianAddInclusion (T : ℝ) : CircleSobolev 2 F →L[ℂ] CircleSobolev 0 F :=
  laplacian T (by norm_num) + inclusion zero_le_two

variable (F) in
/-- **The operator `L = 1 - ∂²` on `H⁰`**, an unbounded operator with domain `H²`: the
Fourier coefficients of `L u` are those of `u` multiplied by `1 + (2πn/T)²`
(`CircleSobolev.coeff_oneAddLaplacian_apply`). It is the bounded operator
`1 + Δ : H² → H⁰` read through the inclusion `H² → H⁰`. -/
def oneAddLaplacian (T : ℝ) : CircleSobolev 0 F →ₗ.[ℂ] CircleSobolev 0 F :=
  LinearMap.domainOperator (inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2)).toLinearMap
    (laplacianAddInclusion F T).toLinearMap (inclusion_injective zero_le_two)

/-- `1 - ∂²` is the bounded operator `1 + Δ : H² → H⁰` read through the inclusion `H² → H⁰`. -/
theorem oneAddLaplacian_def :
    oneAddLaplacian F T =
      LinearMap.domainOperator (inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2)).toLinearMap
        ((laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) + inclusion zero_le_two :
          CircleSobolev 2 F →L[ℂ] CircleSobolev 0 F)).toLinearMap
        (inclusion_injective zero_le_two) :=
  (rfl)

/-- The domain of `1 - ∂²` is `H²`. -/
theorem mem_domain_oneAddLaplacian_iff {f : CircleSobolev 0 F} :
    f ∈ (oneAddLaplacian F T).domain ↔ ∃ a : CircleSobolev 2 F, inclusion zero_le_two a = f :=
  LinearMap.mem_domain_domainOperator_iff _ _ _

/-- Every element of `H²` lies in the domain of `1 - ∂²`. -/
theorem inclusion_mem_domain_oneAddLaplacian (a : CircleSobolev 2 F) :
    inclusion zero_le_two a ∈ (oneAddLaplacian F T).domain :=
  mem_domain_oneAddLaplacian_iff.2 ⟨a, rfl⟩

/-- On `H²`, `1 - ∂²` is `Δ + 1`. -/
@[simp]
theorem oneAddLaplacian_apply_inclusion (a : CircleSobolev 2 F)
    (ha : inclusion zero_le_two a ∈ (oneAddLaplacian F T).domain) :
    oneAddLaplacian F T ⟨inclusion zero_le_two a, ha⟩ =
      laplacian T (by norm_num) a + inclusion zero_le_two a :=
  LinearMap.domainOperator_apply_mk _ _ _ a ha

/-- `1 - ∂²` multiplies the `n`-th Fourier coefficient by `1 + (2πn/T)²`. -/
@[simp]
theorem coeff_oneAddLaplacian_apply (u : (oneAddLaplacian F T).domain) (n : ℤ) :
    (oneAddLaplacian F T u).coeff n =
      ((1 + (2 * π * n / T) ^ 2 : ℝ) : ℂ) • (u : CircleSobolev 0 F).coeff n := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨a, rfl⟩ := mem_domain_oneAddLaplacian_iff.1 hu
  simp [add_smul, add_comm]

/-- Every Fourier monomial lies in the domain of `1 - ∂²`. -/
theorem single_mem_domain_oneAddLaplacian (n : ℤ) (x : F) :
    single n x ∈ (oneAddLaplacian F T).domain := by
  simpa using inclusion_mem_domain_oneAddLaplacian (T := T) (single n x)

/-- The Fourier monomial `x e^{2πinx/T}` is an eigenvector of `1 - ∂²` for the eigenvalue
`1 + (2πn/T)²`. -/
theorem oneAddLaplacian_single (n : ℤ) (x : F) :
    oneAddLaplacian F T ⟨single n x, single_mem_domain_oneAddLaplacian n x⟩ =
      ((1 + (2 * π * n / T) ^ 2 : ℝ) : ℂ) • single n x :=
  CircleSobolev.ext (funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hm
    · simp
    · simp [hm])

/-- **The eigenvalues of `1 - ∂²`** are the numbers `1 + (2πn/T)²` for `n ∈ ℤ`. -/
theorem exists_oneAddLaplacian_eq_smul_iff [Nontrivial F] {μ : ℂ} :
    (∃ u : (oneAddLaplacian F T).domain,
      (u : CircleSobolev 0 F) ≠ 0 ∧ oneAddLaplacian F T u = μ • (u : CircleSobolev 0 F)) ↔
      ∃ n : ℤ, μ = ((1 + (2 * π * n / T) ^ 2 : ℝ) : ℂ) := by
  constructor
  · rintro ⟨u, hu0, hu⟩
    obtain ⟨n, hn⟩ : ∃ n, (u : CircleSobolev 0 F).coeff n ≠ 0 := by
      by_contra! h
      exact hu0 (CircleSobolev.ext (funext h))
    refine ⟨n, ?_⟩
    have h := congr_arg (fun v : CircleSobolev 0 F ↦ v.coeff n) hu
    simp only [coeff_oneAddLaplacian_apply, coeff_smul, Pi.smul_apply] at h
    exact (smul_left_injective ℂ hn h).symm
  · rintro ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : F)
    refine ⟨⟨single n x, single_mem_domain_oneAddLaplacian n x⟩, fun h ↦ hx ?_,
      oneAddLaplacian_single n x⟩
    simpa using congr_arg (fun v : CircleSobolev 0 F ↦ v.coeff n) h

/-- `1 + Δ : H² → H⁰` is symmetric for the inner product of `H⁰`. -/
private theorem inner_laplacianAddInclusion_comm (T : ℝ) (a b : CircleSobolev 2 F) :
    ⟪laplacianAddInclusion F T a, inclusion zero_le_two b⟫_ℂ =
      ⟪inclusion zero_le_two a, laplacianAddInclusion F T b⟫_ℂ := by
  rw [laplacianAddInclusion, inner_eq_tsum, inner_eq_tsum]
  congr 1
  ext n
  simp only [add_apply, coeff_add, Pi.add_apply, coeff_laplacian,
    coeff_inclusion, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_ofReal]

/-- For `T ≠ 0`, `1 + Δ : H² → H⁰` is invertible. -/
private theorem isInvertible_laplacianAddInclusion (hT : T ≠ 0) :
    (laplacianAddInclusion F T).IsInvertible :=
  ⟨laplacianAddInclusionEquiv T hT (by norm_num),
    ContinuousLinearMap.ext fun a ↦ by simp [laplacianAddInclusion]⟩

/-- **`1 - ∂²` is self-adjoint** on `H⁰` with domain `H²`, for `T ≠ 0`. -/
theorem isSelfAdjoint_oneAddLaplacian [CompleteSpace F] (hT : T ≠ 0) :
    IsSelfAdjoint (oneAddLaplacian F T) := by
  rw [oneAddLaplacian_def]
  exact ContinuousLinearMap.isSelfAdjoint_domainOperator_of_isInvertible
    (inner_laplacianAddInclusion_comm T) (isInvertible_laplacianAddInclusion hT)

/-- **`1 - ∂²` has compact resolvent** on `H⁰` with domain `H²`, for `T ≠ 0` and
finite-dimensional values: its inverse is `H⁰ → H²` followed by the compact inclusion `H² → H⁰`. -/
theorem hasCompactResolvent_oneAddLaplacian [FiniteDimensional ℂ F] (hT : T ≠ 0) :
    (oneAddLaplacian F T).HasCompactResolvent := by
  rw [oneAddLaplacian_def]
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator (c := 0)
    (isCompactOperator_inclusion (E := F) (by norm_num : (0 : ℝ) < 2)) (by
      rw [zero_smul, zero_sub]
      exact ContinuousLinearMap.isInvertible_neg_iff.2 (isInvertible_laplacianAddInclusion hT))

/-- **`1 - ∂²` is bounded below by `1`**: `‖u‖² ≤ re ⟪L u, u⟫` on its domain. -/
theorem norm_sq_le_re_inner_oneAddLaplacian (u : (oneAddLaplacian F T).domain) :
    ‖(u : CircleSobolev 0 F)‖ ^ 2 ≤
      RCLike.re ⟪oneAddLaplacian F T u, (u : CircleSobolev 0 F)⟫_ℂ := by
  have hre := (hasSum_inner (oneAddLaplacian F T u) (u : CircleSobolev 0 F)).mapL reCLM
  refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq (u : CircleSobolev 0 F)) hre
  simp only [mul_zero, weight_zero_left, one_mul, ofReal_one, coeff_oneAddLaplacian_apply,
    inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K, reCLM_apply]
  norm_cast
  rw [re_ofReal_mul, ← RCLike.re_to_complex, RCLike.ofReal_re]
  nlinarith [sq_nonneg (2 * π * n / T), sq_nonneg ‖(u : CircleSobolev 0 F).coeff n‖]

/-- `1 - ∂²` has nonnegative quadratic form. -/
theorem re_inner_oneAddLaplacian_nonneg (u : (oneAddLaplacian F T).domain) :
    0 ≤ RCLike.re ⟪oneAddLaplacian F T u, (u : CircleSobolev 0 F)⟫_ℂ :=
  (sq_nonneg _).trans (norm_sq_le_re_inner_oneAddLaplacian u)

/-- `1 - ∂²` is injective. -/
theorem ker_oneAddLaplacian : (oneAddLaplacian F T).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  obtain ⟨u, rfl, hu⟩ := LinearPMap.mem_ker_iff.1 hf
  have h := norm_sq_le_re_inner_oneAddLaplacian u
  rw [hu, inner_zero_left, map_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- Powers `(1 + (2πn/T)²) ^ r` and `(1 + (2πn/T)²) ^ r'` with `r + r' = 0` cancel. -/
private theorem rpow_smul_rpow_smul_of_add_eq_zero (n : ℤ) {r r' : ℝ} (h : r + r' = 0) (c : F) :
    (((1 + (2 * π * n / T) ^ 2) ^ r : ℝ) : ℂ) • (((1 + (2 * π * n / T) ^ 2) ^ r' : ℝ) : ℂ) • c =
      c := by
  rw [smul_smul, ← ofReal_mul, ← Real.rpow_add (by positivity), h, Real.rpow_zero, ofReal_one,
    one_smul]

end Operator

/-! ### The spectral powers -/

section Power

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

/-- `L^{-s}` multiplies the Fourier monomial `x e^{2πinx/T}` by `(1 + (2πn/T)²)^{-s}`. -/
theorem negPow_oneAddLaplacian_single {hA : IsSelfAdjoint (oneAddLaplacian F T)}
    {h : (oneAddLaplacian F T).HasCompactResolvent} (s : ℝ≥0) (n : ℤ) (x : F) :
    (oneAddLaplacian F T).negPow hA h s (single n x) =
      (((1 + (2 * π * n / T) ^ 2) ^ (-(s : ℝ)) : ℝ) : ℂ) • single n x :=
  LinearPMap.negPow_apply_of_apply_eq_smul re_inner_oneAddLaplacian_nonneg s
    ⟨single n x, single_mem_domain_oneAddLaplacian n x⟩ (by positivity)
    (oneAddLaplacian_single n x)

/-- **The negative powers of `1 - ∂²` are Fourier multipliers.** For `T ≠ 0` and real `s ≥ 0`,
`L^{-s}` multiplies the `n`-th Fourier coefficient by `(1 + (2πn/T)²)^{-s}`; it maps `H⁰` into
`H^{2s}`, gaining `2s` orders. -/
theorem negPow_oneAddLaplacian_eq (hT : T ≠ 0) (s : ℝ≥0) :
    (oneAddLaplacian F T).negPow (isSelfAdjoint_oneAddLaplacian hT)
        (hasCompactResolvent_oneAddLaplacian hT) s =
      (inclusion (by positivity : (0 : ℝ) ≤ 2 * s)).comp
        (fourierMultiplier (fun n : ℤ ↦ (((1 + (2 * π * n / T) ^ 2) ^ (-(s : ℝ)) : ℝ) : ℂ))
          (isTheta_one_add_laplacianSymbol_rpow hT _).1 (by linarith)) := by
  refine continuousLinearMap_ext_single fun n x ↦ ?_
  rw [negPow_oneAddLaplacian_single]
  simp

/-- `L^{-s}` multiplies the `n`-th Fourier coefficient by `(1 + (2πn/T)²)^{-s}`. -/
@[simp]
theorem coeff_negPow_oneAddLaplacian (hT : T ≠ 0) (s : ℝ≥0) (f : CircleSobolev 0 F) (n : ℤ) :
    ((oneAddLaplacian F T).negPow (isSelfAdjoint_oneAddLaplacian hT)
        (hasCompactResolvent_oneAddLaplacian hT) s f).coeff n =
      (((1 + (2 * π * n / T) ^ 2) ^ (-(s : ℝ)) : ℝ) : ℂ) • f.coeff n := by
  rw [negPow_oneAddLaplacian_eq hT, ContinuousLinearMap.comp_apply, coeff_inclusion,
    coeff_fourierMultiplier]

/-- **The domain of `L^s` is `H^{2s}`.** For `T ≠ 0` and real `s ≥ 0`, an element of `H⁰` lies in
the domain of the spectral power `(1 - ∂²)^s` exactly when it lies in `H^{2s}`. -/
theorem mem_domain_posPow_oneAddLaplacian_iff (hT : T ≠ 0) (s : ℝ≥0) {f : CircleSobolev 0 F} :
    f ∈ ((oneAddLaplacian F T).posPow (isSelfAdjoint_oneAddLaplacian hT)
        (hasCompactResolvent_oneAddLaplacian hT) s).domain ↔
      ∃ b : CircleSobolev (2 * s) F, inclusion (by positivity) b = f := by
  rw [LinearPMap.posPow_domain, LinearMap.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (congr_arg (· g) (negPow_oneAddLaplacian_eq hT s)).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨fourierMultiplier (fun n : ℤ ↦ (((1 + (2 * π * n / T) ^ 2) ^ (s : ℝ) : ℝ) : ℂ))
      (isTheta_one_add_laplacianSymbol_rpow hT _).1 (by linarith) b, ?_⟩
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rw [ContinuousLinearMap.coe_coe, coeff_negPow_oneAddLaplacian hT, coeff_fourierMultiplier,
      rpow_smul_rpow_smul_of_add_eq_zero n (neg_add_cancel _), coeff_inclusion]

/-- **The positive powers of `1 - ∂²` are Fourier multipliers.** For `T ≠ 0` and real `s ≥ 0`,
`L^s` multiplies the `n`-th Fourier coefficient by `(1 + (2πn/T)²)^s`. -/
@[simp]
theorem coeff_posPow_oneAddLaplacian (hT : T ≠ 0) (s : ℝ≥0)
    (u : ((oneAddLaplacian F T).posPow (isSelfAdjoint_oneAddLaplacian hT)
        (hasCompactResolvent_oneAddLaplacian hT) s).domain) (n : ℤ) :
    ((oneAddLaplacian F T).posPow (isSelfAdjoint_oneAddLaplacian hT)
        (hasCompactResolvent_oneAddLaplacian hT) s u).coeff n =
      (((1 + (2 * π * n / T) ^ 2) ^ (s : ℝ) : ℝ) : ℂ) • (u : CircleSobolev 0 F).coeff n := by
  have hu := LinearPMap.negPow_posPow re_inner_oneAddLaplacian_nonneg ker_oneAddLaplacian s u
  conv_rhs => rw [← hu, coeff_negPow_oneAddLaplacian hT,
    rpow_smul_rpow_smul_of_add_eq_zero n (add_neg_cancel _)]

/-- Every Fourier monomial lies in the domain of `L^s`. -/
theorem single_mem_domain_posPow_oneAddLaplacian {hA : IsSelfAdjoint (oneAddLaplacian F T)}
    {h : (oneAddLaplacian F T).HasCompactResolvent} (s : ℝ≥0) (n : ℤ) (x : F) :
    single n x ∈ ((oneAddLaplacian F T).posPow hA h s).domain :=
  (LinearPMap.posPow_apply_of_apply_eq_smul re_inner_oneAddLaplacian_nonneg ker_oneAddLaplacian s
    ⟨single n x, single_mem_domain_oneAddLaplacian n x⟩ (by positivity)
    (oneAddLaplacian_single n x)).1

/-- `L^s` multiplies the Fourier monomial `x e^{2πinx/T}` by `(1 + (2πn/T)²)^s`. -/
theorem posPow_oneAddLaplacian_single {hA : IsSelfAdjoint (oneAddLaplacian F T)}
    {h : (oneAddLaplacian F T).HasCompactResolvent} (s : ℝ≥0) (n : ℤ) (x : F) :
    (oneAddLaplacian F T).posPow hA h s
        ⟨single n x, single_mem_domain_posPow_oneAddLaplacian s n x⟩ =
      (((1 + (2 * π * n / T) ^ 2) ^ (s : ℝ) : ℝ) : ℂ) • single n x :=
  (LinearPMap.posPow_apply_of_apply_eq_smul re_inner_oneAddLaplacian_nonneg ker_oneAddLaplacian s
    ⟨single n x, single_mem_domain_oneAddLaplacian n x⟩ (by positivity)
    (oneAddLaplacian_single n x)).2

/-! ### The circle of length `2π` -/

omit [FiniteDimensional ℂ F] in
/-- On the circle of length `2π`, `L = 1 - ∂²` multiplies the Fourier monomial `x e^{ikx}` by
`1 + k²`. -/
theorem oneAddLaplacian_two_pi_single (k : ℤ) (x : F) :
    oneAddLaplacian F (2 * π) ⟨single k x, single_mem_domain_oneAddLaplacian k x⟩ =
      ((1 + (k : ℝ) ^ 2 : ℝ) : ℂ) • single k x := by
  rw [oneAddLaplacian_single, mul_div_cancel_left₀ _ two_pi_pos.ne']

variable {hA : IsSelfAdjoint (oneAddLaplacian F (2 * π))}
  {h : (oneAddLaplacian F (2 * π)).HasCompactResolvent}

/-- On the circle of length `2π`, `L^{-s}` multiplies `x e^{ikx}` by `(1 + k²)^{-s}`. -/
theorem negPow_oneAddLaplacian_two_pi_single (s : ℝ≥0) (k : ℤ) (x : F) :
    (oneAddLaplacian F (2 * π)).negPow hA h s (single k x) =
      (((1 + (k : ℝ) ^ 2) ^ (-(s : ℝ)) : ℝ) : ℂ) • single k x := by
  rw [negPow_oneAddLaplacian_single, mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- On the circle of length `2π`, `L^{-1/2}` multiplies `x e^{ikx}` by `1 / √(1 + k²)`. -/
theorem negPow_one_half_oneAddLaplacian_two_pi_single (k : ℤ) (x : F) :
    (oneAddLaplacian F (2 * π)).negPow hA h (1 / 2) (single k x) =
      ((√(1 + (k : ℝ) ^ 2))⁻¹ : ℂ) • single k x := by
  rw [negPow_oneAddLaplacian_two_pi_single, Real.sqrt_eq_rpow, ← ofReal_inv,
    ← Real.rpow_neg (by positivity)]
  norm_num

/-- On the circle of length `2π`, the eigenvalues `1, 1/√2, 1/√5` of `L^{-1/2}` at the modes
`k = 0, 1, 2`. At the constant mode the value is `1`. -/
theorem negPow_one_half_oneAddLaplacian_two_pi_single_zero_one_two (x : F) :
    (oneAddLaplacian F (2 * π)).negPow hA h (1 / 2) (single 0 x) = single 0 x ∧
      (oneAddLaplacian F (2 * π)).negPow hA h (1 / 2) (single 1 x) =
        ((√2)⁻¹ : ℂ) • single 1 x ∧
      (oneAddLaplacian F (2 * π)).negPow hA h (1 / 2) (single 2 x) =
        ((√5)⁻¹ : ℂ) • single 2 x := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [negPow_one_half_oneAddLaplacian_two_pi_single] <;> norm_num

end Power

end TauCeti.CircleSobolev
