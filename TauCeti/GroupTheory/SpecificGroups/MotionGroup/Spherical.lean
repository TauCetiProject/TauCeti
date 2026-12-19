/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.PositiveDefinite
public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Basic

/-!
# Zonal Bessel functions on the motion group

For `λ ∈ ℂ` define the radial formula `φ_λ(a, k) = Ω_n(λ, |a|)` on the motion group
`M(n) = ℝⁿ ⋊ SO(n)`, with `Ω_n` the zonal Bessel function `TauCeti.besselZonal`. For `n ≥ 2`,
this is the spherical function of the Gel'fand pair `(M(n), SO(n))` with parameter `λ`
(Dieudonné, §16, (188)–(192), pp. 55–56, and
Vilenkin–Klimyk, Vol. 2, §9.3.2 (8)–(10), p. 48). It depends only on the length of the
translation part and equals `1` at the identity for `n ≥ 1`. For `n ≥ 1`, the parameter is
determined up to sign. `φ_λ = φ_μ` exactly when `λ² = μ²`, since `Ω_n(λ, ·)` has second
derivative `-λ²/n` at `0`.

## Main definitions

* `TauCeti.motionSphericalFunction n λ`: the function `φ_λ(a, k) = Ω_n(λ, |a|)` on `M(n)`.

## Main results

* `TauCeti.motionSphericalFunction_inl`: `φ_λ(a, 1) = Ω_n(λ, |a|)`.
* `TauCeti.motionSphericalFunction_one`: `φ_λ(1) = 1` for `n ≥ 1`.
* `TauCeti.motionSphericalFunction_inv`, `TauCeti.motionSphericalFunction_inr_mul`,
  `TauCeti.motionSphericalFunction_mul_inr`: `φ_λ` is invariant under inversion and under
  multiplication by rotations on either side.
* `TauCeti.motionSphericalFunction_eq_iff_sq_eq`: for `n ≥ 1`, `φ_λ = φ_μ` exactly when `λ² = μ²`.
* `TauCeti.posSemidef_motionSphericalFunction_iff_isBounded`: the kernel
  `(g, h) ↦ φ_λ(g⁻¹ h)` is positive semidefinite exactly when `φ_λ` is bounded. In positive
  dimension this is equivalent to reality of the frequency, by
  `TauCeti.isBounded_range_motionSphericalFunction_iff`.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS 42, AMS, 1980,
  §16, pp. 55–57.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2, p. 48.

The definition and the parameter comparison are adapted from B. Braams, `lean-SFVK`, file
`SFVK/MotionGroups/Spherical.lean` (`motionSphericalFunction`, `motionSphericalFunction_inj`)
(<https://github.com/bjbraams/lean-SFVK>). The evaluation and parameter lemmas are adapted
from the Tau Ceti contributors, <https://github.com/TauCetiProject/TauCeti/pull/54071>.
-/

public section

namespace TauCeti

open scoped ComplexOrder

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

/-- The radial formula is even in the frequency. `φ_{-λ}(g) = φ_λ(g)`. -/
@[simp]
theorem motionSphericalFunction_neg (n : ℕ) (lam : ℂ) (g : MotionGroup n) :
    motionSphericalFunction n (-lam) g = motionSphericalFunction n lam g := by
  simp only [motionSphericalFunction_def, besselZonal_neg_left]

/-- `φ_λ(a, 1) = Ω_n(λ, |a|)` at a pure translation. -/
@[simp]
theorem motionSphericalFunction_inl (n : ℕ) (lam : ℂ) (a : EuclideanSpace ℝ (Fin n)) :
    motionSphericalFunction n lam (SemidirectProduct.inl (Multiplicative.ofAdd a)) =
      besselZonal n lam ‖a‖ := by
  rw [motionSphericalFunction_def, SemidirectProduct.left_inl, toAdd_ofAdd]

/-- At a relative motion, the radial function depends only on the distance between the
two translation vectors. -/
theorem motionSphericalFunction_inv_mul (n : ℕ) (lam : ℂ) (g h : MotionGroup n) :
    motionSphericalFunction n lam (g⁻¹ * h) =
      besselZonal n lam ‖g.left.toAdd - h.left.toAdd‖ := by
  rw [motionSphericalFunction_def, MotionGroup.norm_inv_mul_left_toAdd, norm_sub_rev]

/-- `φ_λ(g⁻¹) = φ_λ(g)`. -/
@[simp]
theorem motionSphericalFunction_inv (n : ℕ) (lam : ℂ) (g : MotionGroup n) :
    motionSphericalFunction n lam g⁻¹ = motionSphericalFunction n lam g := by
  simpa only [mul_one, MotionGroup.one_left_toAdd, sub_zero, motionSphericalFunction_def] using
    motionSphericalFunction_inv_mul n lam g 1

/-- `φ_λ(k g) = φ_λ(g)` for a rotation `k`. -/
@[simp]
theorem motionSphericalFunction_inr_mul (n : ℕ) (lam : ℂ)
    (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) (g : MotionGroup n) :
    motionSphericalFunction n lam (SemidirectProduct.inr k * g) =
      motionSphericalFunction n lam g := by
  simpa only [← map_inv, inv_inv, SemidirectProduct.left_inr, toAdd_one, zero_sub, norm_neg,
    motionSphericalFunction_def] using
    motionSphericalFunction_inv_mul n lam (SemidirectProduct.inr k⁻¹) g

/-- `φ_λ(g k) = φ_λ(g)` for a rotation `k`. -/
@[simp]
theorem motionSphericalFunction_mul_inr (n : ℕ) (lam : ℂ) (g : MotionGroup n)
    (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    motionSphericalFunction n lam (g * SemidirectProduct.inr k) =
      motionSphericalFunction n lam g := by
  simp [motionSphericalFunction_def]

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

/-- The parameter is determined up to sign. for `n ≥ 1`, `φ_λ = φ_μ` exactly when
`λ² = μ²`. -/
@[simp]
theorem motionSphericalFunction_eq_iff_sq_eq {n : ℕ} (hn : 1 ≤ n) (lam μ : ℂ) :
    motionSphericalFunction n lam = motionSphericalFunction n μ ↔ lam ^ 2 = μ ^ 2 := by
  refine ⟨fun h => ?_, fun h => funext fun g => by
    rw [motionSphericalFunction_def, motionSphericalFunction_def, besselZonal_congr_sq n h]⟩
  -- the motions translating by `r e₀` give `Ω_n(λ, ·) = Ω_n(μ, ·)`
  have hΩ : besselZonal n lam = besselZonal n μ := funext fun r => by
    have hr := congrFun h
      (SemidirectProduct.inl (Multiplicative.ofAdd (EuclideanSpace.single ⟨0, hn⟩ r)))
    simpa only [motionSphericalFunction_inl, PiLp.norm_single, Real.norm_eq_abs,
      besselZonal_abs] using hr
  exact (besselZonal_eq_besselZonal_iff hn).1 hΩ

/-- The radial formula on the motion group is bounded exactly at real frequencies in
positive dimension. -/
@[simp]
theorem isBounded_range_motionSphericalFunction_iff {n : ℕ} (hn : 1 ≤ n) (lam : ℂ) :
    Bornology.IsBounded (Set.range (motionSphericalFunction n lam)) ↔ lam.im = 0 := by
  rw [isBounded_iff_forall_norm_le, ← bounded_besselZonal_iff hn lam]
  simp only [Set.forall_mem_range]
  apply exists_congr
  intro C
  constructor
  · intro h r hr
    have htr := h (SemidirectProduct.inl (Multiplicative.ofAdd
      (EuclideanSpace.single ⟨0, hn⟩ r)))
    simpa only [motionSphericalFunction_inl, PiLp.norm_single, Real.norm_of_nonneg hr] using htr
  · intro h g
    rw [motionSphericalFunction_def]
    exact h _ (norm_nonneg _)

/-- Within the family `φ_λ`, the positive-definite functions are exactly the bounded ones.
The kernel on the motion group is the Euclidean distance kernel on the translation coordinates,
and restricting to translations recovers the whole Euclidean kernel. -/
theorem posSemidef_motionSphericalFunction_iff_isBounded (n : ℕ) (lam : ℂ) :
    (Matrix.of fun g h : MotionGroup n => motionSphericalFunction n lam (g⁻¹ * h)).PosSemidef ↔
      Bornology.IsBounded (Set.range (motionSphericalFunction n lam)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : motionSphericalFunction 0 lam = fun _ => 0 :=
      funext (motionSphericalFunction_zero lam)
    rw [hzero]
    exact iff_of_true Matrix.PosSemidef.zero (by simp)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  rw [isBounded_range_motionSphericalFunction_iff hn,
    ← isPositiveDefiniteSub_besselZonal_iff (E := EuclideanSpace ℝ (Fin n)),
    finrank_euclideanSpace_fin, isPositiveDefiniteSub_iff_posSemidef]
  simp_rw [motionSphericalFunction_inv_mul]
  constructor
  · intro h
    let tr (x : EuclideanSpace ℝ (Fin n)) : MotionGroup n :=
      SemidirectProduct.inl (Multiplicative.ofAdd x)
    -- The translation coordinate of tr x is x by definition of inl and the type tag.
    exact h.submatrix tr
  · intro h
    -- The kernel on motions is the submatrix indexed by their translation coordinates.
    exact h.submatrix (fun g : MotionGroup n => g.left.toAdd)

end TauCeti
