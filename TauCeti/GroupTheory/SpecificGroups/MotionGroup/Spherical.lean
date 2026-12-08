/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Basic

/-!
# The spherical functions of the motion group

For `λ ∈ ℂ` define the radial formula `φ_λ(a, k) = Ω_n(λ, |a|)` on the motion group
`M(n) = ℝⁿ ⋊ SO(n)`, with `Ω_n` the zonal Bessel function `TauCeti.besselZonal`. For `n ≥ 2`,
this is the spherical function of the Gel'fand pair `(M(n), SO(n))` with parameter `λ`
(Dieudonné, §16, (188)–(192), pp. 55–56;
Vilenkin–Klimyk, Vol. 2, §9.3.2 (8)–(10), p. 48). It depends only on the length of the
translation part and equals `1` at the identity for `n ≥ 1`. For `n ≥ 1`, the parameter is
determined up to sign: `φ_λ = φ_μ` exactly when `λ² = μ²`, since `Ω_n(λ, ·)` has second
derivative `-λ²/n` at `0`.

## Main definitions

* `TauCeti.motionSphericalFunction n λ`: the function `φ_λ(a, k) = Ω_n(λ, |a|)` on `M(n)`.

## Main results

* `TauCeti.motionSphericalFunction_mk`, `TauCeti.motionSphericalFunction_inl`:
  `φ_λ(a, k) = Ω_n(λ, |a|)`.
* `TauCeti.motionSphericalFunction_one`: `φ_λ(1) = 1` for `n ≥ 1`.
* `TauCeti.motionSphericalFunction_inv`, `TauCeti.motionSphericalFunction_inr_mul`,
  `TauCeti.motionSphericalFunction_mul_inr`: `φ_λ` is invariant under inversion and under
  multiplication by rotations on either side.
* `TauCeti.motionSphericalFunction_inj`: for `n ≥ 1`, `φ_λ = φ_μ` exactly when `λ² = μ²`.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS 42, AMS, 1980,
  §16, pp. 55–57.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2, p. 48.

The definition and the injectivity statement are adapted from B. Braams, `lean-SFVK`, file
`SFVK/MotionGroups/Spherical.lean` (`motionSphericalFunction`, `motionSphericalFunction_inj`)
(<https://github.com/bjbraams/lean-SFVK>).
-/

public section

namespace TauCeti

/-- The radial formula `φ_λ(a, k) = Ω_n(λ, |a|)` on the motion group `M(n)` with parameter
`λ ∈ ℂ`, where `Ω_n` is the zonal Bessel function. For `n ≥ 2`, this is a spherical function
of `(M(n), SO(n))`. -/
noncomputable def motionSphericalFunction (n : ℕ) (lam : ℂ) (g : MotionGroup n) : ℂ :=
  besselZonal n lam ‖g.left.toAdd‖

/-- Unfolding `motionSphericalFunction`. -/
theorem motionSphericalFunction_def (n : ℕ) (lam : ℂ) (g : MotionGroup n) :
    motionSphericalFunction n lam g = besselZonal n lam ‖g.left.toAdd‖ := (rfl)

/-- `φ_λ = 0` in dimension zero. -/
@[simp]
theorem motionSphericalFunction_zero (lam : ℂ) (g : MotionGroup 0) :
    motionSphericalFunction 0 lam g = 0 := by
  simp only [motionSphericalFunction_def, besselZonal_zero]

/-- `φ_0(g) = 1` for `n ≥ 1`. -/
@[simp]
theorem motionSphericalFunction_zero_left {n : ℕ} (hn : 1 ≤ n) (g : MotionGroup n) :
    motionSphericalFunction n 0 g = 1 := by
  simp only [motionSphericalFunction_def, besselZonal_zero_left hn]

/-- The radial formula is even in the frequency: `φ_{-λ}(g) = φ_λ(g)`. -/
@[simp]
theorem motionSphericalFunction_neg (n : ℕ) (lam : ℂ) (g : MotionGroup n) :
    motionSphericalFunction n (-lam) g = motionSphericalFunction n lam g := by
  simp only [motionSphericalFunction_def, besselZonal_neg_left]

/-- `φ_λ(a, k) = Ω_n(λ, |a|)` at an explicit motion. This is not a simp lemma: simp rewrites
`⟨a, k⟩` to `inl a * inr k` (`SemidirectProduct.mk_eq_inl_mul_inr`), which
`TauCeti.motionSphericalFunction_mul_inr` and `TauCeti.motionSphericalFunction_inl` evaluate. -/
theorem motionSphericalFunction_mk (n : ℕ) (lam : ℂ) (a : EuclideanSpace ℝ (Fin n))
    (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    motionSphericalFunction n lam ⟨Multiplicative.ofAdd a, k⟩ = besselZonal n lam ‖a‖ := (rfl)

/-- `φ_λ(a, 1) = Ω_n(λ, |a|)` at a pure translation. -/
@[simp]
theorem motionSphericalFunction_inl (n : ℕ) (lam : ℂ) (a : EuclideanSpace ℝ (Fin n)) :
    motionSphericalFunction n lam (SemidirectProduct.inl (Multiplicative.ofAdd a)) =
      besselZonal n lam ‖a‖ := by
  rw [motionSphericalFunction_def, SemidirectProduct.left_inl, toAdd_ofAdd]

/-- `φ_λ(g⁻¹) = φ_λ(g)`. -/
@[simp]
theorem motionSphericalFunction_inv (n : ℕ) (lam : ℂ) (g : MotionGroup n) :
    motionSphericalFunction n lam g⁻¹ = motionSphericalFunction n lam g := by
  rw [motionSphericalFunction_def, motionSphericalFunction_def, MotionGroup.inv_left_toAdd,
    norm_neg, Matrix.SpecialUnitaryGroup.norm_toEuclideanLin]

/-- `φ_λ(k g) = φ_λ(g)` for a rotation `k`. -/
@[simp]
theorem motionSphericalFunction_inr_mul (n : ℕ) (lam : ℂ)
    (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : MotionGroup n) :
    motionSphericalFunction n lam (SemidirectProduct.inr k * g) =
      motionSphericalFunction n lam g := by
  rw [motionSphericalFunction_def, motionSphericalFunction_def, MotionGroup.mul_left_toAdd,
    SemidirectProduct.left_inr, SemidirectProduct.right_inr, toAdd_one, zero_add,
    Matrix.SpecialUnitaryGroup.norm_toEuclideanLin]

/-- `φ_λ(g k) = φ_λ(g)` for a rotation `k`. -/
@[simp]
theorem motionSphericalFunction_mul_inr (n : ℕ) (lam : ℂ) (g : MotionGroup n)
    (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    motionSphericalFunction n lam (g * SemidirectProduct.inr k) =
      motionSphericalFunction n lam g := by
  rw [motionSphericalFunction_def, motionSphericalFunction_def, MotionGroup.mul_left_toAdd,
    SemidirectProduct.left_inr, toAdd_one, map_zero, add_zero]

/-- `φ_λ(1) = 1` for `n ≥ 1`. -/
@[simp]
theorem motionSphericalFunction_one {n : ℕ} (hn : 1 ≤ n) (lam : ℂ) :
    motionSphericalFunction n lam 1 = 1 := by
  rw [motionSphericalFunction_def, MotionGroup.one_left_toAdd, norm_zero,
    besselZonal_zero_right hn]

/-- `φ_λ(k) = 1` for a pure rotation in dimension `n ≥ 1`. -/
@[simp]
theorem motionSphericalFunction_inr {n : ℕ} (hn : 1 ≤ n) (lam : ℂ)
    (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    motionSphericalFunction n lam (SemidirectProduct.inr k) = 1 := by
  simpa only [one_mul, motionSphericalFunction_one hn] using
    motionSphericalFunction_mul_inr n lam 1 k

/-- **The parameter is determined up to sign**: for `n ≥ 1`, `φ_λ = φ_μ` exactly when
`λ² = μ²`. -/
@[simp]
theorem motionSphericalFunction_inj {n : ℕ} (hn : 1 ≤ n) (lam μ : ℂ) :
    motionSphericalFunction n lam = motionSphericalFunction n μ ↔ lam ^ 2 = μ ^ 2 := by
  refine ⟨fun h => ?_, fun h => funext fun g => by
    rw [motionSphericalFunction_def, motionSphericalFunction_def, besselZonal_congr_sq n h]⟩
  -- the motions translating by `r e₀` give `Ω_n(λ, ·) = Ω_n(μ, ·)`
  have hΩ : besselZonal n lam = besselZonal n μ := funext fun r => by
    have hr := congrFun h
      (⟨Multiplicative.ofAdd (EuclideanSpace.single ⟨0, hn⟩ r), 1⟩ : MotionGroup n)
    simpa only [motionSphericalFunction_mk, PiLp.norm_single, Real.norm_eq_abs,
      besselZonal_abs] using hr
  exact (besselZonal_eq_besselZonal_iff hn).1 hΩ

end TauCeti
