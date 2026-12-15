/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Shift
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The principal branch of the Gauss hypergeometric function

`Complex.regularizedGaussHypergeometric` is Olver's function `𝐅(a, b; c; z)` on the cut plane
`ℂ \ [1, ∞)`. It is characterized there by agreement with Euler's integral for `0 < re b < re c`
and separate holomorphy in `b` and `c`. This characterization works even at the poles of `Γ(c)`,
where one cannot recover `𝐅` by dividing the ordinary function `Complex.gaussHypergeometric`
by `Γ(c)`.

* `Complex.IsEulerContinuation.eq` gives uniqueness by the identity theorem, first in `c`, then
  in `b`.
* `Complex.exists_isEulerContinuation` glues the compatible functions `Complex.eulerIntegralShift`.
  Near each point one fixed pair of shift counts suffices. This gives joint holomorphy in all
  four variables, not just the two required for uniqueness.
* `Complex.regularizedGaussHypergeometric_eq_regularizedGaussHGFun` and
  `Complex.gaussHypergeometric_eq_ordinaryHypergeometric` identify the branches with Mathlib's
  series on the unit disk, the latter away from the poles of `Γ(c)`.

## References

* N. N. Lebedev, *Special Functions and Their Applications*, §§9.1, 9.4 (continuation by shifts).
* NIST Digital Library of Mathematical Functions, §§15.2, 15.5, 15.6.
-/

public section

noncomputable section

open Set

namespace Complex

/-- A continuation of Euler's integral is separately entire in `b` and `c` at each point of the
cut plane, and agrees with the integral where `0 < re b < re c`. No condition is imposed on the
values on the cut. -/
structure IsEulerContinuation (G : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop where
  /-- Entire dependence on the second upper parameter. -/
  differentiable_b (a c z : ℂ) : 1 - z ∈ slitPlane → Differentiable ℂ (fun b ↦ G a b c z)
  /-- Entire dependence on the lower parameter. -/
  differentiable_c (a b z : ℂ) : 1 - z ∈ slitPlane → Differentiable ℂ (fun c ↦ G a b c z)
  /-- Agreement with Euler's integral (DLMF 15.6.1). -/
  eq_eulerIntegral {a b c z : ℂ} : 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re →
    G a b c z = eulerIntegral a b c z

/-- The three conditions characterizing a continuation of Euler's integral. -/
theorem isEulerContinuation_iff {G : ℂ → ℂ → ℂ → ℂ → ℂ} :
    IsEulerContinuation G ↔
      (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ (fun b ↦ G a b c z)) ∧
      (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ (fun c ↦ G a b c z)) ∧
      (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re → G a b c z = eulerIntegral a b c z) :=
  ⟨fun h ↦ ⟨h.differentiable_b, h.differentiable_c, @h.eq_eulerIntegral⟩,
    fun ⟨hb, hc, he⟩ ↦ ⟨hb, hc, fun {_ _ _ _} ↦ he _ _ _ _⟩⟩

/-- Two continuations of Euler's integral agree everywhere on the cut plane. -/
theorem IsEulerContinuation.eq {G₁ G₂ : ℂ → ℂ → ℂ → ℂ → ℂ} (h₁ : IsEulerContinuation G₁)
    (h₂ : IsEulerContinuation G₂) {a b c z : ℂ} (hz : 1 - z ∈ slitPlane) :
    G₁ a b c z = G₂ a b c z := by
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr (h₁.differentiable_b a c z hz))
    (analyticOnNhd_univ_iff_differentiable.mpr (h₂.differentiable_b a c z hz)) (z₀ := 1) ?_) b
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by simp : (0 : ℝ) < (1 : ℂ).re)] with u hu
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr (h₁.differentiable_c a u z hz))
    (analyticOnNhd_univ_iff_differentiable.mpr (h₂.differentiable_c a u z hz)) (z₀ := u + 1) ?_) c
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by simp : u.re < (u + 1).re)] with v hv
  exact (h₁.eq_eulerIntegral hz hu hv).trans (h₂.eq_eulerIntegral hz hu hv).symm

private theorem analyticOnNhd_of_eq_eulerIntegralShift {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : ∀ a b c z p q, (a, b, c, z) ∈ eulerIntegralShiftRegion p q →
      G a b c z = eulerIntegralShift p q a b c z) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ × ℂ × ℂ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) := by
  rintro ⟨a, b, c, z⟩ ⟨-, -, -, hz⟩
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
  refine (analyticOnNhd_eulerIntegralShift p q _ hx).congr ?_
  filter_upwards [(isOpen_eulerIntegralShiftRegion p q).mem_nhds hx] with y hy
  exact (hG _ _ _ _ p q hy).symm

private theorem exists_isEulerContinuation_eq_eulerIntegralShift :
    ∃ G, IsEulerContinuation G ∧ ∀ a b c z p q, (a, b, c, z) ∈ eulerIntegralShiftRegion p q →
      G a b c z = eulerIntegralShift p q a b c z := by
  classical
  let F := iUnionLift (fun i : ℕ × ℕ ↦ eulerIntegralShiftRegion i.1 i.2)
    (fun i x ↦ eulerIntegralShift i.1 i.2 x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)
    (fun _ _ _ hx hy ↦ eulerIntegralShift_eq_eulerIntegralShift hx hy)
    {x | 1 - x.2.2.2 ∈ slitPlane} (by
      rintro ⟨a, b, c, z⟩ hz
      obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c (z := z) hz
      exact mem_iUnion.mpr ⟨(p, q), hx⟩)
  let G (a b c z : ℂ) := if hz : 1 - z ∈ slitPlane then F ⟨(a, b, c, z), hz⟩ else 0
  have hG (a b c z : ℂ) (p q : ℕ) (hx : (a, b, c, z) ∈ eulerIntegralShiftRegion p q) :
      G a b c z = eulerIntegralShift p q a b c z := by
    simp only [G, dite_eq_left (mem_eulerIntegralShiftRegion.mp hx).2.2]
    exact iUnionLift_of_mem _ (i := (p, q)) hx
  have ha (a b c z : ℂ) (hz : 1 - z ∈ slitPlane) :=
    analyticOnNhd_of_eq_eulerIntegralShift hG (a, b, c, z) ⟨trivial, trivial, trivial, hz⟩
  refine ⟨G, ⟨?_, ?_, ?_⟩, hG⟩
  · intro a c z hz b
    exact ((ha a b c z hz).comp (f := fun u ↦ (a, u, c, z)) (by fun_prop)).differentiableAt
  · intro a b z hz c
    exact ((ha a b c z hz).comp (f := fun v ↦ (a, b, v, z)) (by fun_prop)).differentiableAt
  · intro a b c z hz hb hbc
    obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
    exact (hG a b c z p q hx).trans (eulerIntegralShift_eq_eulerIntegral hx hb hbc)

/-- Euler's integral admits a continuation to arbitrary complex parameters on the cut plane. -/
theorem exists_isEulerContinuation : ∃ G, IsEulerContinuation G := by
  obtain ⟨G, hG, -⟩ := exists_isEulerContinuation_eq_eulerIntegralShift
  exact ⟨G, hG⟩

open scoped Classical in
/-- Olver's regularized Gauss function `𝐅(a, b; c; z)` on its principal branch (DLMF 15.2.2).
On the cut plane it is the unique continuation of Euler's integral in `b` and `c`. Its value
on the cut `[1, ∞)` is set to zero, not to a boundary value. -/
def regularizedGaussHypergeometric (a b c z : ℂ) : ℂ :=
  if 1 - z ∈ slitPlane then exists_isEulerContinuation.choose a b c z else 0

/-- The principal branch of `F(a, b; c; z)` (DLMF 15.2.1). The value is set to zero on the cut
and at nonpositive integral `c`, where `Gamma c` is zero by convention. -/
def gaussHypergeometric (a b c z : ℂ) : ℂ := Gamma c * regularizedGaussHypergeometric a b c z

/-- The ordinary Gauss function is `Γ(c)` times Olver's regularized function. -/
theorem gaussHypergeometric_def (a b c z : ℂ) :
    gaussHypergeometric a b c z = Gamma c * regularizedGaussHypergeometric a b c z := (rfl)

open scoped Classical in
/-- The principal branch uses the chosen continuation only off the cut. -/
theorem regularizedGaussHypergeometric_def (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      if 1 - z ∈ slitPlane then exists_isEulerContinuation.choose a b c z else 0 := (rfl)

/-- The regularized principal branch continues Euler's integral. -/
theorem isEulerContinuation_regularizedGaussHypergeometric :
    IsEulerContinuation regularizedGaussHypergeometric := by
  have h := exists_isEulerContinuation.choose_spec
  constructor
  · intro a c z hz
    simpa only [regularizedGaussHypergeometric_def, ite_eq_left hz] using
      h.differentiable_b a c z hz
  · intro a b z hz
    simpa only [regularizedGaussHypergeometric_def, ite_eq_left hz] using
      h.differentiable_c a b z hz
  · intro a b c z hz hb hbc
    rw [regularizedGaussHypergeometric_def, ite_eq_left hz, h.eq_eulerIntegral hz hb hbc]

/-- DLMF 15.6.1: Euler's integral represents the regularized branch where `0 < re b < re c`. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegral {a b c z : ℂ} (hz : 1 - z ∈ slitPlane)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    regularizedGaussHypergeometric a b c z = eulerIntegral a b c z :=
  isEulerContinuation_regularizedGaussHypergeometric.eq_eulerIntegral hz hb hbc

/-- Every admissible pair of shift counts computes the principal branch. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegralShift {p q : ℕ} {a b c z : ℂ}
    (hx : (a, b, c, z) ∈ eulerIntegralShiftRegion p q) :
    regularizedGaussHypergeometric a b c z = eulerIntegralShift p q a b c z := by
  obtain ⟨G, hG, he⟩ := exists_isEulerContinuation_eq_eulerIntegralShift
  have hz := (mem_eulerIntegralShiftRegion.mp hx).2.2
  exact (isEulerContinuation_regularizedGaussHypergeometric.eq hG hz).trans (he a b c z p q hx)

/-- Joint holomorphy in all four variables, without any restriction on the parameters. -/
theorem analyticOnNhd_regularizedGaussHypergeometric :
    AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ × ℂ × ℂ ↦ regularizedGaussHypergeometric x.1 x.2.1 x.2.2.1 x.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) :=
  analyticOnNhd_of_eq_eulerIntegralShift fun _ _ _ _ _ _ hx ↦
    regularizedGaussHypergeometric_eq_eulerIntegralShift hx

/-- Joint complex differentiability of `𝐅` on the product of parameter space and the cut plane. -/
theorem differentiableOn_regularizedGaussHypergeometric :
    DifferentiableOn ℂ
      (fun x : ℂ × ℂ × ℂ × ℂ ↦ regularizedGaussHypergeometric x.1 x.2.1 x.2.2.1 x.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) :=
  analyticOnNhd_regularizedGaussHypergeometric.differentiableOn

/-- The regularized branch is zero by convention on the cut. -/
@[simp]
theorem regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∉ slitPlane) : regularizedGaussHypergeometric a b c z = 0 := by
  rw [regularizedGaussHypergeometric_def, ite_eq_right hz]

/-- The ordinary branch is zero by convention on the cut. -/
@[simp]
theorem gaussHypergeometric_of_one_sub_notMem_slitPlane (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∉ slitPlane) : gaussHypergeometric a b c z = 0 := by
  simp [gaussHypergeometric_def, hz]

/-- The ordinary branch has the junk value zero at a pole of `Γ(c)`. -/
@[simp]
theorem gaussHypergeometric_neg_natCast_lower (a b : ℂ) (n : ℕ) (z : ℂ) :
    gaussHypergeometric a b (-n) z = 0 := by
  simp [gaussHypergeometric_def, Gamma_neg_nat_eq_zero]

/-- At lower parameter zero the ordinary branch is zero by convention. -/
@[simp]
theorem gaussHypergeometric_zero_lower (a b z : ℂ) : gaussHypergeometric a b 0 z = 0 := by
  simp [gaussHypergeometric_def]

/-- The regularized shift in `c` (DLMF 15.5.15). On the cut both sides are zero. -/
theorem regularizedGaussHypergeometric_shift_c (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      (c - a) * regularizedGaussHypergeometric a b (c + 1) z +
        a * regularizedGaussHypergeometric (a + 1) b (c + 1) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
    have hy : (a, b, c, z) ∈ eulerIntegralShiftRegion p (q + 1) :=
      eulerIntegralShiftRegion_subset le_rfl (by omega) hx
    rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hy,
      regularizedGaussHypergeometric_eq_eulerIntegralShift
        (mem_eulerIntegralShiftRegion_shift_c a hy),
      regularizedGaussHypergeometric_eq_eulerIntegralShift
        (mem_eulerIntegralShiftRegion_shift_c (a + 1) hy), eulerIntegralShift_succ_right]
  · simp [hz]

/-- The regularized shift in `b` (DLMF 15.5.16_5). On the cut both sides are zero. -/
theorem regularizedGaussHypergeometric_shift_b (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      regularizedGaussHypergeometric a (b + 1) c z -
        a * z * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
    have hy : (a, b, c, z) ∈ eulerIntegralShiftRegion (p + 1) (q + 1) :=
      eulerIntegralShiftRegion_subset (Nat.le_succ p) (by omega) hx
    rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hy,
      regularizedGaussHypergeometric_eq_eulerIntegralShift
        (mem_eulerIntegralShiftRegion_shift_b a hy),
      regularizedGaussHypergeometric_eq_eulerIntegralShift
        (mem_eulerIntegralShiftRegion_shift_bc (a + 1) hy), eulerIntegralShift_succ_left]
  · simp [hz]

/-- DLMF 15.2.2: on the unit disk, the regularized branch equals the sum of its series for
all complex parameters. -/
theorem regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) : regularizedGaussHypergeometric a b c z = regularizedGaussHGFun a b c z := by
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c
    (one_sub_mem_slitPlane_of_norm_lt_one hz)
  obtain ⟨hb, hbc, -⟩ := mem_eulerIntegralShiftRegion.mp hx
  exact (regularizedGaussHypergeometric_eq_eulerIntegralShift hx).trans
    (eulerIntegralShift_eq_regularizedGaussHGFun hb hbc hz)

/-- DLMF 15.2.1: on the unit disk, the ordinary branch equals the sum of its series when `c`
is not a nonpositive integer. -/
theorem gaussHypergeometric_eq_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) : gaussHypergeometric a b c z = ₂F₁ a b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hz,
    Gamma_mul_regularizedGaussHGFun hc]

/-- At the origin only the constant term of the regularized series remains. -/
@[simp]
theorem regularizedGaussHypergeometric_zero (a b c : ℂ) :
    regularizedGaussHypergeometric a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (by simp),
    regularizedGaussHGFun_zero]

/-- The ordinary branch is normalized to one at the origin away from the poles of `Γ(c)`. -/
@[simp]
theorem gaussHypergeometric_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    gaussHypergeometric a b c 0 = 1 := by
  rw [gaussHypergeometric_eq_ordinaryHypergeometric a b hc (by simp), ordinaryHypergeometric_zero]

end Complex
