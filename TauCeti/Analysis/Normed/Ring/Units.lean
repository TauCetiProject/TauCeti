/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.IsOpenUnits
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Ring.Commutator

/-!
# Units of normed rings

In a normed ring with summable geometric series, the units form an open subspace with continuous
inversion (`NormedRing.instIsOpenUnits`), so the results of
`TauCeti.Topology.Algebra.IsOpenUnits` and `TauCeti.Topology.Algebra.Ring.MaximalIdeals` apply:
`Ring.inverse` is continuous wherever the nonunits form an open set, and the Jacobson radical is
closed. Inversion is continuous on the set of units of any seminormed ring
(`NormedRing.continuousOn_inverse`), so the units have the subspace topology
(`NormedRing.isEmbedding_unitsVal`).

The Neumann series also gives explicit bounds: `‖(1 - x)⁻¹‖ ≤ ‖1‖ - 1 + (1 - ‖x‖)⁻¹` when
`‖x‖ < 1`, and `‖(u + t)⁻¹‖ ≤ ‖u⁻¹‖ / (1 - ‖u⁻¹‖ * ‖t‖)` for a unit `u` with
`‖u⁻¹‖ * ‖t‖ < 1`; in particular `(1 - w) * u + d` is a unit with
`‖((1 - w) * u + d)⁻¹‖ ≤ M / (1 - ‖w‖ - M * ‖d‖)` when `‖u⁻¹‖ ≤ M` and `M * ‖d‖ < 1 - ‖w‖`
(which forces `‖w‖ < 1`).
Dually, if `a` is a unit and `a + t` is not, then `‖a⁻¹‖⁻¹ ≤ ‖t‖`
(`NormedRing.inv_norm_inverse_le_norm_of_not_isUnit_add`).
An element `x` with `‖x y - 1‖ < 1` and `‖y x - 1‖ < 1` for some `y` is a unit
(`NormedRing.isUnit_of_norm_mul_sub_one_lt`), and if `U V = 1` then `‖P Q - 1‖` is controlled by
`‖P - U‖` and `‖Q - V‖` (`NormedRing.norm_mul_sub_one_le_of_mul_eq_one`).
Mathlib records these inverses only through asymptotic `O`-bounds such as
`NormedRing.inverse_add_norm`; the explicit constants are needed for inductive constructions
that perturb a unit infinitely often, such as Cohen–Hewitt factorization.

If a perturbed unit `u + D` is a unit and `θ = ‖u⁻¹ * D‖ < 1`, then the relative inverse
satisfies `‖(u + D)⁻¹ * u - 1‖ ≤ θ / (1 - θ)`. This follows from the same bound on the
displacement of a left inverse of `1 + E` with `‖E‖ = θ` (which also specializes directly to
`NormedRing.norm_units_inv_sub_one_le` and `NormedRing.norm_units_inv_sub_one_lt_one` for a unit
near `1`). If geometric series are summable, the bound `θ < 1` ensures that `u + D` is a unit.
A companion bound controls a right factor: if `t` and `t * a` are within `δ < 1` and `ε` of
`1`, then `‖a - 1‖ ≤ (δ + ε) / (1 - δ)` (`NormedRing.norm_sub_one_le_of_norm_mul_sub_one_le`).

For `‖u - 1‖ < 1 / 2`, right multiplication by the inverse at most doubles the norm
(`Units.norm_mul_inv_le_two_mul`). If `g` and `h` are both within distance `1 / 2` of one,
`Units.norm_commutator_sub_one_le` gives `‖⁅g, h⁆ - 1‖ ≤ 8 * ‖g - 1‖ * ‖h - 1‖`.
If also `‖g - 1‖ < 1 / 16`, then `Units.norm_commutator_sub_one_le_half` bounds the left
side by `‖h - 1‖ / 2`. This contraction gives small centralizing elements in discrete
linear groups.

In a proper normed ring, `‖x‖ ^ 2 + ‖x⁻¹‖ ^ 2` attains its minimum on every nonempty closed set of
units (`Units.exists_forall_norm_sq_add_norm_inv_sq_le`).

The perturbation factorization is adapted from [Axiom Math's `AreaLaw2D`](https://github.com/AxiomMath/AreaLaw2D/blob/7768136b2e90d736e5de25a6d857b2ea4fdea7b2/AreaLawForMathlib/Analysis/Normed/Ring/NeumannInverse.lean#L45-L86), credited there to the TNLean contributors and LionSR/QICLean.

When the ring is moreover a real normed space, its unit group is an open subset of a normed space,
hence locally path connected (`Units.instLocallyPathConnectedSpace`), so the path component of `1`
is the identity component `Subgroup.connectedComponentOfOne Rˣ`. Every `g` with `‖g - 1‖ < 1` is a
unit and the segment from `1` to `g` stays in that ball, so these units form a connected
neighbourhood of `1` (`TauCeti.isConnected_setOf_norm_sub_one_lt`), which therefore generates the
identity component (`TauCeti.closure_setOf_norm_sub_one_lt_eq_connectedComponentOfOne`); see
G. Horváth and T. Kania, *Twisting exponential spectra*, Lemma 2.1.
-/

public section

open Filter Topology

namespace NormedRing

section

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R]

/-- In a normed ring with summable geometric series, the units form an open subspace with
continuous inversion. -/
instance (priority := 100) instIsOpenUnits : IsOpenUnits R where
  isOpenEmbedding_unitsVal := Units.isOpenEmbedding_val

/-- The Neumann-series bound for the inverse of `1 - x` when `‖x‖ < 1`. The identity need not have
norm one; when it does, the bound reads `‖(1 - x)⁻¹‖ ≤ (1 - ‖x‖)⁻¹`. -/
theorem norm_inverse_one_sub_le {x : R} (hx : ‖x‖ < 1) :
    ‖Ring.inverse (1 - x)‖ ≤ ‖(1 : R)‖ - 1 + (1 - ‖x‖)⁻¹ := by
  rw [inverse_one_sub x hx]
  exact tsum_geometric_le_of_norm_lt_one x hx

omit [HasSummableGeomSeries R] in
/-- In a normed ring, perturbing a unit `u` by `t` with `‖u⁻¹‖ * ‖t‖ < 1` gives an element whose
inverse has norm at most `‖u⁻¹‖ / (1 - ‖u⁻¹‖ * ‖t‖)`. No completeness or summability hypothesis is
assumed: `u + t` need not be a unit, in which case `Ring.inverse (u + t) = 0`. -/
theorem norm_inverse_add_le (u : Rˣ) {t : R}
    (ht : ‖(↑u⁻¹ : R)‖ * ‖t‖ < 1) :
    ‖Ring.inverse (↑u + t)‖ ≤ ‖(↑u⁻¹ : R)‖ / (1 - ‖(↑u⁻¹ : R)‖ * ‖t‖) := by
  -- a non-unit has inverse `0`; a unit `v` has inverse satisfying the resolvent identity
  have hden : 0 < 1 - ‖(↑u⁻¹ : R)‖ * ‖t‖ := by linarith
  by_cases hunit : IsUnit (↑u + t : R)
  · obtain ⟨v, hv⟩ := hunit
    have hy : (↑v⁻¹ : R) = ↑u⁻¹ - ↑u⁻¹ * t * ↑v⁻¹ := by
      calc (↑v⁻¹ : R) = ↑u⁻¹ * ↑u * ↑v⁻¹ := by simp
        _ = ↑u⁻¹ * (↑v - t) * ↑v⁻¹ := by rw [hv, add_sub_cancel_right]
        _ = ↑u⁻¹ - ↑u⁻¹ * t * ↑v⁻¹ := by simp [mul_sub, sub_mul, mul_assoc]
    have h1 : ‖(↑v⁻¹ : R)‖ ≤ ‖(↑u⁻¹ : R)‖ + ‖(↑u⁻¹ : R)‖ * ‖t‖ * ‖(↑v⁻¹ : R)‖ := by
      conv_lhs => rw [hy]
      refine (norm_sub_le _ _).trans ?_
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    rw [← hv, Ring.inverse_unit, le_div_iff₀ hden]
    nlinarith
  · rw [Ring.inverse_non_unit _ hunit, norm_zero]
    exact div_nonneg (norm_nonneg _) hden.le

end

section

variable {R : Type*} [SeminormedRing R]

/-- A left inverse of `1 + E` differs from `1` by at most `‖E‖ / (1 - ‖E‖)`. -/
theorem norm_sub_one_le_div_of_mul_one_add_eq_one
    {X E : R} (h : X * (1 + E) = 1) (hE : ‖E‖ < 1) :
    ‖X - 1‖ ≤ ‖E‖ / (1 - ‖E‖) := by
  rw [mul_add, mul_one] at h
  have hdiff : X - 1 = -E - (X - 1) * E := by
    calc
      X - 1 = -(X * E) := by rw [← h]; abel
      _ = -E - (X - 1) * E := by noncomm_ring
  have hle : ‖X - 1‖ ≤ ‖E‖ + ‖X - 1‖ * ‖E‖ := calc
    ‖X - 1‖ = ‖-E - (X - 1) * E‖ := congrArg (fun r : R ↦ ‖r‖) hdiff
    _ ≤ ‖-E‖ + ‖(X - 1) * E‖ := norm_sub_le _ _
    _ ≤ ‖E‖ + ‖X - 1‖ * ‖E‖ := add_le_add (le_of_eq (norm_neg E)) (_root_.norm_mul_le (X - 1) E)
  rw [le_div_iff₀ (sub_pos.mpr hE)]
  linarith only [hle]

/-- If `t` and `t * a` are within `δ < 1` and `ε` of `1`, then `a` is within `(δ + ε) / (1 - δ)` of
`1`. -/
theorem norm_sub_one_le_of_norm_mul_sub_one_le {t a : R} {δ ε : ℝ} (hδ : δ < 1)
    (ht : ‖t - 1‖ ≤ δ) (hta : ‖t * a - 1‖ ≤ ε) : ‖a - 1‖ ≤ (δ + ε) / (1 - δ) := by
  have e : a - 1 = (t * a - 1) - (t - 1) - (t - 1) * (a - 1) := by noncomm_ring
  have h : ‖a - 1‖ ≤ ε + δ + δ * ‖a - 1‖ := by
    conv_lhs => rw [e]
    exact norm_sub_le_of_le (norm_sub_le_of_le hta ht) (norm_mul_le_of_le ht le_rfl)
  rw [le_div_iff₀ (sub_pos.mpr hδ)]
  linarith

/-- If the perturbation of a unit is already known to be a unit, the relative inverse
displacement is controlled by the norm of the relative perturbation. -/
theorem norm_inverse_add_mul_sub_one_le (u : Rˣ) {D : R}
    (huD : IsUnit ((u : R) + D)) (h : ‖(↑u⁻¹ : R) * D‖ < 1) :
    ‖Ring.inverse ((u : R) + D) * (u : R) - 1‖ ≤
      ‖(↑u⁻¹ : R) * D‖ / (1 - ‖(↑u⁻¹ : R) * D‖) := by
  apply norm_sub_one_le_div_of_mul_one_add_eq_one _ h
  have hfactor : (u : R) * (1 + (↑u⁻¹ : R) * D) = (u : R) + D := by
    simp [mul_add, ← mul_assoc]
  rw [mul_assoc, hfactor]
  exact Ring.inverse_mul_cancel _ huD

/-- **Inversion is continuous on the units of a seminormed ring**, complete or not. When geometric
series are summable, `NormedRing.inverse_continuousAt` gives continuity at the units in the whole
ring. -/
theorem continuousOn_inverse : ContinuousOn Ring.inverse {x : R | IsUnit x} := by
  rintro _ ⟨u, rfl⟩
  -- The relative inverse `x⁻¹ * u` tends to `1`.
  have hθ : Tendsto (fun x : R ↦ ‖(↑u⁻¹ : R) * (x - u)‖) (𝓝[{x : R | IsUnit x}] u) (𝓝 0) := by
    have h : Continuous fun x : R ↦ ‖(↑u⁻¹ : R) * (x - u)‖ := by fun_prop
    simpa using (h.tendsto (u : R)).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : R ↦ Ring.inverse x * u) (𝓝[{x : R | IsUnit x}] u) (𝓝 1) := by
    have hdiv : Tendsto (fun x : R ↦ ‖(↑u⁻¹ : R) * (x - u)‖ / (1 - ‖(↑u⁻¹ : R) * (x - u)‖))
        (𝓝[{x : R | IsUnit x}] u) (𝓝 0) := by
      simpa [Pi.div_def] using hθ.div (hθ.const_sub 1) (by simp)
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hdiv)
    filter_upwards [hθ.eventually_lt_const one_pos, self_mem_nhdsWithin] with x hx hxu
    simpa using norm_inverse_add_mul_sub_one_le u (D := x - u) (by simpa using hxu) hx
  simpa [ContinuousWithinAt, mul_assoc] using h1.mul_const (↑u⁻¹ : R)

/-- The units of a seminormed ring, complete or not, have the subspace topology. When geometric
series are summable they are moreover open, by `Units.isOpenEmbedding_val`. -/
theorem isEmbedding_unitsVal : IsEmbedding (Units.val : Rˣ → R) :=
  Units.isEmbedding_val_mk' continuousOn_inverse Ring.inverse_unit

/-- If a unit `u` in a seminormed ring satisfies `‖(u : R) - 1‖ < 1`, then
`‖(↑u⁻¹ : R) - 1‖ ≤ ‖(u : R) - 1‖ / (1 - ‖(u : R) - 1‖)`. -/
theorem norm_units_inv_sub_one_le (u : Rˣ) (hu : ‖(u : R) - 1‖ < 1) :
    ‖(↑u⁻¹ : R) - 1‖ ≤ ‖(u : R) - 1‖ / (1 - ‖(u : R) - 1‖) :=
  norm_sub_one_le_div_of_mul_one_add_eq_one (by rw [add_sub_cancel, Units.inv_mul]) hu

/-- If a unit `u` in a seminormed ring satisfies `‖(u : R) - 1‖ < 2⁻¹`, then
`‖(↑u⁻¹ : R) - 1‖ < 1`. -/
theorem norm_units_inv_sub_one_lt_one (u : Rˣ) (hu : ‖(u : R) - 1‖ < 2⁻¹) :
    ‖(↑u⁻¹ : R) - 1‖ < 1 := by
  refine (norm_units_inv_sub_one_le u (hu.trans (by norm_num))).trans_lt ?_
  rw [div_lt_one (by linarith)]
  linarith

/-- Multiplication on the right by the inverse of a unit within distance
`1 / 2` of `1` at most doubles the norm, even when `‖1‖ ≠ 1`. -/
theorem _root_.Units.norm_mul_inv_le_two_mul (u : Rˣ) (hu : ‖(u : R) - 1‖ < 2⁻¹) (x : R) :
    ‖x * (↑u⁻¹ : R)‖ ≤ 2 * ‖x‖ := by
  have h := norm_units_inv_sub_one_lt_one u hu
  rw [two_mul]
  refine (norm_le_norm_sub_add _ x).trans (add_le_add ?_ le_rfl)
  rw [← mul_sub_one]
  exact (_root_.norm_mul_le x ((↑u⁻¹ : R) - 1)).trans
    (mul_le_of_le_one_right (norm_nonneg x) h.le)

end

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R]

/-- In a normed ring with summable geometric series, a unit remains a unit under an
additive perturbation whose relative norm is less than one. -/
theorem isUnit_add_of_norm_inv_mul_lt_one
    (u : Rˣ) {D : R} (h : ‖(↑u⁻¹ : R) * D‖ < 1) : IsUnit ((u : R) + D) := by
  have hnorm : ‖-((↑u⁻¹ : R) * D)‖ < 1 := by rwa [norm_neg]
  have hnear : IsUnit (1 + (↑u⁻¹ : R) * D) := by
    simpa only [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one hnorm
  simpa [mul_add, ← mul_assoc] using u.isUnit.mul hnear

/-- A perturbation `t` that makes `a + t` a nonunit, for a unit `a`, has norm at least
`‖a⁻¹‖⁻¹`: the units contain the open ball of radius `‖a⁻¹‖⁻¹` about `a`. -/
theorem inv_norm_inverse_le_norm_of_not_isUnit_add {a t : R} (ha : IsUnit a)
    (h : ¬IsUnit (a + t)) : ‖Ring.inverse a‖⁻¹ ≤ ‖t‖ := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit]
  by_contra! ht
  exact h (by simpa only [Units.val_add] using (u.add t ht).isUnit)

/-- Perturbing a unit `a` with `‖a⁻¹‖ ≤ M` to `(1 - w) * a + d`, where `M * ‖d‖ < 1 - ‖w‖`, gives a
unit whose inverse has norm at most `M / (1 - ‖w‖ - M * ‖d‖)`. The hypothesis forces `‖w‖ < 1`,
since `M ≥ ‖a⁻¹‖ ≥ 0`. -/
theorem isUnit_one_sub_mul_add_and_norm_inverse_le {a w d : R} {M : ℝ}
    (ha : IsUnit a) (hM : ‖Ring.inverse a‖ ≤ M) (hd : M * ‖d‖ < 1 - ‖w‖) :
    IsUnit ((1 - w) * a + d) ∧
      ‖Ring.inverse ((1 - w) * a + d)‖ ≤ M / (1 - ‖w‖ - M * ‖d‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hw : ‖w‖ < 1 := by nlinarith [norm_nonneg d]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨isUnit_of_subsingleton _, by simpa [norm_of_subsingleton] using hM0⟩
  have hw₀ : 0 < 1 - ‖w‖ := by linarith
  obtain ⟨v, hv⟩ := IsUnit.one_sub_of_norm_lt_one hw
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit] at hM
  have hN : ‖(↑(v * u)⁻¹ : R)‖ * (1 - ‖w‖) ≤ M := by
    set S := ∑' i : ℕ, (· * w)^[i] w
    have hvS : (↑v⁻¹ : R) = 1 + S := by
      rw [← Ring.inverse_unit, hv, ← geom_series_eq_inverse w hw,
        (summable_geometric_of_norm_lt_one hw).tsum_eq_zero_add]
      simp [S, mul_right_iterate_apply_self]
    have hS : ‖S‖ ≤ ‖w‖ / (1 - ‖w‖) := tsum_iterate_mul_le_of_norm_lt_one w hw
    have h : ‖(↑(v * u)⁻¹ : R)‖ ≤ M * (1 - ‖w‖)⁻¹ := by
      rw [mul_inv_rev, Units.val_mul, hvS, mul_add, mul_one]
      refine (norm_add_le _ _).trans ?_
      calc _ ≤ M + M * (‖w‖ / (1 - ‖w‖)) := by
            gcongr
            exact (norm_mul_le _ _).trans (by gcongr)
        _ = M * (1 - ‖w‖)⁻¹ := by field_simp; ring
    rwa [← div_eq_mul_inv, le_div_iff₀ hw₀] at h
  set N := ‖(↑(v * u)⁻¹ : R)‖
  have hNd : N * ‖d‖ < 1 := by nlinarith [norm_nonneg d, norm_nonneg w]
  have hkey : (1 - w) * ↑u + d = ↑(v * u) + d := by rw [Units.val_mul, hv]
  rw [hkey]
  refine ⟨?_, ?_⟩
  · have hpos := Units.norm_pos (v * u)⁻¹
    have h := ((v * u).add d (by rw [inv_eq_one_div, lt_div_iff₀ hpos, mul_comm]; exact hNd)).isUnit
    rwa [Units.val_add] at h
  · refine (norm_inverse_add_le (v * u) hNd).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [norm_nonneg d]

/-- An element `x` of a normed ring with summable geometric series is a unit if `x y` and `y x`
are within distance `1` of the identity for some `y`. -/
theorem isUnit_of_norm_mul_sub_one_lt {x y : R} (h₁ : ‖x * y - 1‖ < 1) (h₂ : ‖y * x - 1‖ < 1) :
    IsUnit x := by
  have hu (p : R) (hp : ‖p - 1‖ < 1) : IsUnit p := by
    have := isUnit_one_sub_of_norm_lt_one (x := 1 - p) (by rwa [norm_sub_rev])
    rwa [sub_sub_cancel] at this
  obtain ⟨p, hp⟩ := hu _ h₁
  obtain ⟨q, hq⟩ := hu _ h₂
  refine isUnit_iff_exists_and_exists.mpr ⟨⟨y * ↑p⁻¹, ?_⟩, ⟨↑q⁻¹ * y, ?_⟩⟩
  · rw [← mul_assoc, ← hp, Units.mul_inv]
  · rw [mul_assoc, ← hq, Units.inv_mul]

omit [HasSummableGeomSeries R] in
/-- If `U V = 1`, `‖P - U‖ ≤ η` and `‖Q - V‖ ≤ η`, then `‖P Q - 1‖ ≤ η (‖U‖ + ‖V‖ + η)`. -/
theorem norm_mul_sub_one_le_of_mul_eq_one {U V P Q : R} (hUV : U * V = 1) {η : ℝ}
    (hP : ‖P - U‖ ≤ η) (hQ : ‖Q - V‖ ≤ η) : ‖P * Q - 1‖ ≤ η * (‖U‖ + ‖V‖ + η) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hP
  have hQ' : ‖Q‖ ≤ ‖V‖ + η := by
    have := norm_add_le (Q - V) V
    rw [sub_add_cancel] at this
    linarith
  have e : P * Q - 1 = (P - U) * Q + U * (Q - V) := by
    rw [sub_mul, mul_sub, hUV]
    abel
  rw [e]
  calc ‖(P - U) * Q + U * (Q - V)‖ ≤ ‖P - U‖ * ‖Q‖ + ‖U‖ * ‖Q - V‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ η * (‖V‖ + η) + ‖U‖ * η := by gcongr
    _ = η * (‖U‖ + ‖V‖ + η) := by ring

end NormedRing

open scoped commutatorElement

namespace Units

variable {R : Type*} [SeminormedRing R]

/-- For units `g` and `h` within distance `1 / 2` of `1`, the Zassenhaus bound is
`‖⁅g, h⁆ - 1‖ ≤ 8 * ‖g - 1‖ * ‖h - 1‖`. -/
theorem norm_commutator_sub_one_le {g h : Rˣ} (hg : ‖(g : R) - 1‖ < 2⁻¹)
    (hh : ‖(h : R) - 1‖ < 2⁻¹) :
    ‖(↑⁅g, h⁆ : R) - 1‖ ≤ 8 * ‖(g : R) - 1‖ * ‖(h : R) - 1‖ := by
  -- This adapts Mathlib's `norm_commutator_units_sub_one_le`. The estimate
  -- `Units.norm_mul_inv_le_two_mul` replaces the two inverse norm factors.
  set a := (g : R) - 1
  set b := (h : R) - 1
  have hab := (norm_sub_le (a * b) (b * a)).trans
    (add_le_add (norm_mul_le a b) (norm_mul_le b a))
  rw [mul_comm ‖b‖ ‖a‖] at hab
  have hg' := g.norm_mul_inv_le_two_mul hg (a * b - b * a)
  have hh' := h.norm_mul_inv_le_two_mul hh ((a * b - b * a) * (↑g⁻¹ : R))
  rw [Units.val_commutatorElement_sub_one_eq_mul_sub_mul]
  linarith only [hh', hg', hab]

/-- A commutator with a first element within distance `1 / 16` of `1` contracts
the distance of the second element to `1` by a factor of at least two. -/
theorem norm_commutator_sub_one_le_half {g h : Rˣ} (hg : ‖(g : R) - 1‖ < 1 / 16)
    (hh : ‖(h : R) - 1‖ < 2⁻¹) :
    ‖(↑⁅g, h⁆ : R) - 1‖ ≤ ‖(h : R) - 1‖ / 2 := by
  refine (norm_commutator_sub_one_le (g := g) (h := h) (hg.trans (by norm_num)) hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hg.le (norm_nonneg ((h : R) - 1))]

/-- In a proper normed ring, a nonempty closed set of units contains a unit `x` for which
`‖x‖ ^ 2 + ‖x⁻¹‖ ^ 2` is least. -/
theorem exists_forall_norm_sq_add_norm_inv_sq_le {A : Type*} [NormedRing A] [ProperSpace A]
    {S : Set Aˣ} (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ‖(x : A)‖ ^ 2 + ‖(↑x⁻¹ : A)‖ ^ 2 ≤ ‖(y : A)‖ ^ 2 + ‖(↑y⁻¹ : A)‖ ^ 2 := by
  let f : Aˣ → ℝ := fun x ↦ ‖(x : A)‖ ^ 2 + ‖(↑x⁻¹ : A)‖ ^ 2
  have hf : Continuous f := (continuous_val.norm.pow 2).add (continuous_coe_inv.norm.pow 2)
  obtain ⟨x₀, hx₀⟩ := hne
  -- outside the compact set of the `x` with `‖x‖, ‖x⁻¹‖ ≤ √(f x₀)`, the value is at least `f x₀`
  have hB := isCompact_closedBall (0 : A) √(f x₀)
  refine hf.continuousOn.exists_isMinOn' hS hx₀ (Filter.Eventually.filter_mono inf_le_left
    (mem_cocompact.2 ⟨_, isClosedEmbedding_embedProduct.isCompact_preimage
      (hB.prod (hB.image MulOpposite.continuous_op)), fun x hx ↦ le_of_not_ge fun h ↦ hx ?_⟩))
  rw [Set.mem_preimage, embedProduct_apply]
  refine Set.mk_mem_prod ?_ (Set.mem_image_of_mem _ ?_)
  · exact mem_closedBall_zero_iff.2
      (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans h))
  · exact mem_closedBall_zero_iff.2
      (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h))

end Units

namespace TauCeti

variable {A : Type*} [NormedRing A]

private theorem one_mem_setOf_norm_sub_one_lt : (1 : Aˣ) ∈ {u : Aˣ | ‖(u : A) - 1‖ < 1} := by
  simp only [Set.mem_ofPred_eq, Units.val_one, sub_self, norm_zero, zero_lt_one]

variable [HasSummableGeomSeries A] [NormedSpace ℝ A]

/-- The units at distance less than one from `1` in a real normed algebra with summable geometric
series form a connected set. -/
theorem isConnected_setOf_norm_sub_one_lt : IsConnected {u : Aˣ | ‖(u : A) - 1‖ < 1} := by
  refine ⟨⟨1, one_mem_setOf_norm_sub_one_lt⟩, ?_⟩
  -- The coercion is an embedding which maps this set onto the convex unit ball about `1`.
  have himage : (Units.val : Aˣ → A) '' {u | ‖(u : A) - 1‖ < 1} = Metric.ball 1 1 := by
    ext a
    refine ⟨fun ⟨u, hu, hua⟩ ↦ by simpa [← hua, dist_eq_norm] using hu, fun ha ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha
    refine ⟨Units.oneSub (1 - a) (by simpa [norm_sub_rev] using ha), ?_, by simp⟩
    simpa using ha
  rw [← Units.isOpenEmbedding_val.isEmbedding.isInducing.isPreconnected_image, himage]
  exact (convex_ball 1 1).isPreconnected

/-- **The unit ball about `1` generates the identity component of the unit group of a Banach
algebra.** More generally this holds for a real normed algebra with summable geometric series. -/
theorem closure_setOf_norm_sub_one_lt_eq_connectedComponentOfOne :
    Subgroup.closure {u : Aˣ | ‖(u : A) - 1‖ < 1} = Subgroup.connectedComponentOfOne Aˣ := by
  refine Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset ?_
    (isConnected_setOf_norm_sub_one_lt.isPreconnected.subset_connectedComponent
      one_mem_setOf_norm_sub_one_lt)
  have hopen : IsOpen {u : Aˣ | ‖(u : A) - 1‖ < 1} :=
    isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
  exact hopen.mem_nhds one_mem_setOf_norm_sub_one_lt

end TauCeti
