/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
public import TauCeti.Analysis.PDE.Regularity.SharpFunctionMethod
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Krylov's sharp function method at a flat boundary

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space of `ℝ^{n+1}`, `ν ≠ 0`, let `σ` be the reflection
in its boundary hyperplane, and let `T` be a linear isometric involution of a Banach space `V`.
Let `1 ≤ γ < p < ∞`, let `g : ℝ^{n+1} → V` be odd under the reflection, `g ∘ σ = -T ∘ g`, and let
`G` satisfy `‖G ∘ σ‖ = ‖G‖`, both in `Lᵖ`. This file proves that `‖g‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ}` as soon
as `g` satisfies two families of mean oscillation estimates in `L^γ`, the form in which Krylov's
estimates for the gradient or the Hessian of a solution of an elliptic equation near a flat
boundary come
(`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_rpow_le`):

* **on balls inside `H`**, for `0 < ρ ≤ t` and `B(c, t) ⊆ H`,
  `⨍_{B(c, ρ)} ‖g - g_{B(c, ρ)}‖^γ ≤ C_I (ρ/t)^γ ⨍_{B(c, t)} ‖g - g_{B(c, t)}‖^γ`
  `  + C_I (t/ρ)^(n+1) (⨍_{B(c, t)} ‖G‖^γ + D (⨍_{B(c, t)} ‖g‖^(γq))^(1/q))`;
* **on half-balls centred on the hyperplane**, for `⟪z, ν⟫ = c₀` and `0 < s ≤ r`, there is `P`
  with `T P = -P` and
  `⨍_{B(z, s) ∩ H} ‖g - P‖^γ ≤ C_B (s/r)^γ ⨍_{B(z, r) ∩ H} ‖g‖^γ`
  `  + C_B (r/s)^(n+1) (⨍_{B(z, r) ∩ H} ‖G‖^γ + D (⨍_{B(z, r) ∩ H} ‖g‖^(γq))^(1/q))`,

for every pair of Hölder conjugate exponents `q, q'` with `γq ≤ p`, where
`D = (L^(γq' - 1) δ)^(1/q')` and `δ` is small enough, depending only on `n`, `γ`, `p`, `C_I`, `C_B`
and `L`. In the applications `g` is the odd reflection of the gradient or of the tangential columns
of the Hessian of a solution on `H`, `G` is the reflected datum, `δ` bounds the mean deviation of
the coefficients from frozen elliptic matrices and `L` bounds that deviation pointwise. Only the
values on `H` enter the half-ball estimates; the frozen matrices need not be invariant under the
reflection, which coefficients of vanishing mean oscillation need not be. For `γ = 2` these are
the square mean oscillation estimates that energy methods give, and they reach `2 < p < ∞`; mean
oscillation in `L^γ` with `γ` close to `1` is what reaches exponents `p ≤ 2`, as on the whole
space.

## The argument

Krylov's sharp function method on the whole space
(`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le`) applies to `g` once the
`L^γ` mean oscillation of `g` on every ball `B(c, ρ)` is bounded by averages over `B(c, κρ)`,
`κ ≥ 1`, with a factor `κ^(-γ)` on the average of `‖g‖^γ`.

* **Balls centred on the hyperplane.** Since `T P = -P`, the oddness of `g` makes `‖g - P‖^γ`,
  `‖g‖^γ` and `‖G‖^γ` invariant under `σ`, so their averages over a ball centred on the hyperplane
  are the averages over its upper half.
* **The case split.** For a centre `c` at distance `d` from the hyperplane and `κ ≥ 8`: if
  `d ≥ κρ/4` the interior estimate on `B(c, κρ/4) ⊆ H` suffices; if `d ≤ ρ` the boundary estimate at
  the foot `z` of the perpendicular from `c` applies on `B(z, 2ρ) ⊇ B(c, ρ)`; otherwise the interior
  estimate on `B(c, d) ⊆ H` is followed by the boundary estimate on `B(z, 2d) ⊇ B(c, d)`. Small
  `κ` is trivial, and centres below the hyperplane reduce to their reflections. The deviation from
  a constant `P` controls the oscillation about the average up to the factor `2^γ`
  (`TauCeti.setAverage_norm_sub_setAverage_rpow_le`).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics **96**, AMS, 2008 (the sharp function method, and half-space problems).
* H. Dong, D. Kim, *Elliptic equations in divergence form with partially BMO coefficients*, Arch.
  Ration. Mech. Anal. **196** (2010), 25–70 (mean oscillation estimates on balls centred on a flat
  boundary, combined with interior ones).
* H. Dong, D. Kim, *On the `Lₚ`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. **199** (2011), 889–941 (mean oscillation estimates
  in `L^γ`, `γ > 1`).
-/

public section

open InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Half-ball averages as ball averages.** Let `z` lie on the boundary hyperplane of
`H = {c₀ < ⟪x, ν⟫}`. If `φ` is invariant under the reflection `σ` in the hyperplane and integrable
on `B(z, t)`, its average there is its average over the half-ball `B(z, t) ∩ H`. -/
private theorem setAverage_ball_inter_eq_setAverage_ball {H : Set E} {ν : E} (hν : ν ≠ 0)
    {c₀ : ℝ} (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {z : E} (hz : ⟪z, ν⟫_ℝ = c₀) {φ : E → ℝ}
    (hφ : ∀ x, φ (hyperplaneReflection ν c₀ x) = φ x) {t : ℝ} (hi : IntegrableOn φ (ball z t)) :
    ⨍ x in ball z t ∩ H, φ x = ⨍ x in ball z t, φ x := by
  have hHs : H = {x | c₀ < ⟪x, ν⟫_ℝ} := Set.ext hH
  rw [setAverage_ball_eq_setAverage_setOf_lt_inner_inter_ball hν hz hφ hi, ← hHs, inter_comm H]

/-- **The boundary step.** On a ball `B(z, s)` centred on the boundary hyperplane, the half-ball
estimate for an odd `g`, `g ∘ σ = -T g`, and a `G` with `‖G ∘ σ‖ = ‖G‖`, read on whole balls: the
symmetries turn the averages over half-balls into averages over balls. -/
private theorem exists_setAverage_ball_norm_sub_rpow_le_of_boundary {γ CB D q q' : ℝ} {H : Set E}
    {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (hγ : 0 < γ)
    (hγp : ENNReal.ofReal γ ≤ p) (hgp : MemLp g p volume) (hGp : MemLp G p volume)
    (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (γ * q) ≤ p) {z : E} {s r : ℝ}
    (hz : ⟪z, ν⟫_ℝ = c₀)
    (hB : ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ γ ≤
      CB * (s / r) ^ γ * (⨍ x in ball z r ∩ H, ‖g x‖ ^ γ) +
        CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ γ) +
          D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (γ * q)) ^ q⁻¹)) :
    ∃ P : V, ⨍ x in ball z s, ‖g x - P‖ ^ γ ≤
      CB * (s / r) ^ γ * (⨍ x in ball z r, ‖g x‖ ^ γ) +
        CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r, ‖G x‖ ^ γ) +
          D * (⨍ x in ball z r, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  obtain ⟨P, hTP, hP⟩ := hB
  refine ⟨P, ?_⟩
  have hgnorm (x : E) : ‖g (hyperplaneReflection ν c₀ x) - P‖ = ‖g x - P‖ := by
    rw [hgσ, show -T (g x) - P = -T (g x - P) by rw [map_sub, hTP]; abel, norm_neg,
      LinearIsometryEquiv.norm_map]
  have hgnorm0 (x : E) : ‖g (hyperplaneReflection ν c₀ x)‖ = ‖g x‖ := by
    rw [hgσ, norm_neg, LinearIsometryEquiv.norm_map]
  rw [setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖g x - P‖ ^ γ)
      (fun x => by simp only [hgnorm])
      ((hgp.restrict (ball z s)).integrableOn_norm_sub_rpow_of_subset hγ hγp subset_rfl
        measure_ball_lt_top.ne P),
    setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖g x‖ ^ γ)
      (fun x => by simp only [hgnorm0])
      ((hgp.restrict (ball z r)).integrableOn_norm_rpow_of_subset hγ hγp subset_rfl
        measure_ball_lt_top.ne),
    setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖G x‖ ^ γ)
      (fun x => by simp only [hGσ])
      ((hGp.restrict (ball z r)).integrableOn_norm_rpow_of_subset hγ hγp subset_rfl
        measure_ball_lt_top.ne),
    setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖g x‖ ^ (γ * q))
      (fun x => by simp only [hgnorm0])
      ((hgp.restrict (ball z r)).integrableOn_norm_rpow_of_subset (mul_pos hγ hq.pos) hqp
        subset_rfl measure_ball_lt_top.ne)] at hP
  exact hP

omit [NormedSpace ℝ V] in
/-- **Averages over an inner ball of half the radius.** If `B(z, R/2) ⊆ B(c, R)`, the averages over
`B(z, R/2)` of `‖g‖^γ` and `‖G‖^γ`, and the `1/q`-th power of that of `‖g‖^(γq)`, are at most
`2^(n+1)` times the corresponding quantities over `B(c, R)`. -/
private theorem setAverage_ball_half_le {g : E → V} {G : E → W} {p : ℝ≥0∞} {γ q q' : ℝ}
    (hγ : 0 < γ) (hγp : ENNReal.ofReal γ ≤ p) (hgp : MemLp g p volume) (hGp : MemLp G p volume)
    (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (γ * q) ≤ p) {z c : E} {R : ℝ} (hR : 0 < R)
    (hsub : ball z (R / 2) ⊆ ball c R) :
    ⨍ x in ball z (R / 2), ‖g x‖ ^ γ ≤ 2 ^ (n + 1) * ⨍ x in ball c R, ‖g x‖ ^ γ ∧
      ⨍ x in ball z (R / 2), ‖G x‖ ^ γ ≤ 2 ^ (n + 1) * ⨍ x in ball c R, ‖G x‖ ^ γ ∧
      (⨍ x in ball z (R / 2), ‖g x‖ ^ (γ * q)) ^ q⁻¹ ≤
        2 ^ (n + 1) * (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹ := by
  have hR2 : R / (R / 2) = 2 := by field_simp
  have hX := (volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
    (.of_forall (fun x => by positivity : ∀ x, 0 ≤ ‖g x‖ ^ γ)) (by linarith : 0 ≤ R / 2) hsub
    ((hgp.restrict (ball c R)).integrableOn_norm_rpow_of_subset hγ hγp subset_rfl
        measure_ball_lt_top.ne)
  have hY := (volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
    (.of_forall (fun x => by positivity : ∀ x, 0 ≤ ‖G x‖ ^ γ)) (by linarith : 0 ≤ R / 2) hsub
    ((hGp.restrict (ball c R)).integrableOn_norm_rpow_of_subset hγ hγp subset_rfl
        measure_ball_lt_top.ne)
  have hZ := (volume : Measure E).rpow_setAverage_ball_le_div_pow_rpow_mul
    (.of_forall (fun x => by positivity : ∀ x, 0 ≤ ‖g x‖ ^ (γ * q))) (by linarith : 0 ≤ R / 2) hsub
    ((hgp.restrict (ball c R)).integrableOn_norm_rpow_of_subset (mul_pos hγ hq.pos) hqp
        subset_rfl measure_ball_lt_top.ne)
    (inv_nonneg.2 hq.pos.le)
  rw [hR2, finrank_euclideanSpace_fin] at hX hY hZ
  -- Weaken the factor `(2^(n+1))^(1/q)` to `2^(n+1)`, as `q ≥ 1`.
  exact ⟨hX, hY, hZ.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (one_le_pow₀ one_le_two) (inv_le_one_of_one_le₀ hq.lt.le))
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))⟩

/-- The arithmetic of the boundary bound: the constants of the boundary estimate on `B(z, 2t)`,
read through `B(z, R/2) ⊆ B(c, R)` and the comparison of the oscillation about the average with
the deviation from `P`, combine into `8^γ · 4^(n+1) · C_B`. -/
private theorem le_of_le_two_pow_mul {γ CB D t R O Q X Y Z X' Y' Z' : ℝ} (hγ : 0 < γ)
    (hCB : 0 < CB) (hD : 0 ≤ D) (ht : 0 < t) (hR : 0 < R) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z)
    (hX : X' ≤ 2 ^ (n + 1) * X) (hY : Y' ≤ 2 ^ (n + 1) * Y) (hZ : Z' ≤ 2 ^ (n + 1) * Z)
    (h1 : O ≤ 2 ^ γ * (2 ^ (n + 1) * Q))
    (hP : Q ≤ CB * (2 * t / (R / 2)) ^ γ * X' + CB * (R / 2 / (2 * t)) ^ (n + 1) * (Y' + D * Z')) :
    O ≤ 8 ^ γ * 4 ^ (n + 1) * CB * (t / R) ^ γ * X +
      8 ^ γ * 4 ^ (n + 1) * CB * (R / t) ^ (n + 1) * (Y + D * Z) := by
  have h4 : (2 * t / (R / 2)) ^ γ = 4 ^ γ * (t / R) ^ γ := by
    rw [show 2 * t / (R / 2) = 4 * (t / R) by field_simp; ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have h8 : (8 : ℝ) ^ γ = 2 ^ γ * 4 ^ γ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hRt : (R / 2 / (2 * t)) ^ (n + 1) * (2 ^ (n + 1) * 2 ^ (n + 1)) = (R / t) ^ (n + 1) := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [h4] at hP
  calc O ≤ 2 ^ γ * (2 ^ (n + 1) * (CB * (4 ^ γ * (t / R) ^ γ) * (2 ^ (n + 1) * X) +
          CB * (R / 2 / (2 * t)) ^ (n + 1) * (2 ^ (n + 1) * Y + D * (2 ^ (n + 1) * Z)))) := by
        refine h1.trans ?_
        gcongr
        exact hP.trans (by gcongr)
    _ = 2 ^ γ * 4 ^ γ * (2 ^ (n + 1) * 2 ^ (n + 1)) * CB * (t / R) ^ γ * X +
          2 ^ γ * CB * ((R / 2 / (2 * t)) ^ (n + 1) * (2 ^ (n + 1) * 2 ^ (n + 1))) *
            (Y + D * Z) := by
        ring
    _ ≤ 8 ^ γ * 4 ^ (n + 1) * CB * (t / R) ^ γ * X +
          8 ^ γ * 4 ^ (n + 1) * CB * (R / t) ^ (n + 1) * (Y + D * Z) := by
        rw [hRt, ← h8, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
        gcongr
        exact (mul_one ((2 : ℝ) ^ γ)).symm.le.trans (mul_le_mul
          (Real.rpow_le_rpow (by norm_num) (by norm_num) hγ.le) (one_le_pow₀ (by norm_num))
          zero_le_one (by positivity))

/-- **The boundary bound.** Let `c` lie in the closed half-space at distance `d` from the
hyperplane, and let `d ≤ t` and `4t ≤ R`. The `L^γ` mean oscillation of `g` on `B(c, t)` is
bounded by the averages over `B(c, R)` of `‖g‖^γ`, `‖G‖^γ` and `‖g‖^(γq)`, by the boundary step at
the foot `z` of the perpendicular from `c`, since `B(c, t) ⊆ B(z, 2t)` and `B(z, R/2) ⊆ B(c, R)`. -/
private theorem setAverage_ball_norm_sub_setAverage_rpow_le_of_boundary [CompleteSpace V]
    {γ CB D q q' : ℝ} (hγ : 1 ≤ γ) (hCB : 0 < CB) (hD : 0 ≤ D) {H : Set E} {ν : E} {c₀ : ℝ}
    {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (hγp : ENNReal.ofReal γ ≤ p)
    (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (γ * q) ≤ p)
    (hB : ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ γ ≤
        CB * (s / r) ^ γ * (⨍ x in ball z r ∩ H, ‖g x‖ ^ γ) +
          CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ γ) +
            D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    {c : E} {t R : ℝ} (hc : c₀ ≤ ⟪c, ν⟫_ℝ) (ht : 0 < t) (hdt : (⟪c, ν⟫_ℝ - c₀) / ‖ν‖ ≤ t)
    (htR : 4 * t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ ≤
      8 ^ γ * 4 ^ (n + 1) * CB * (t / R) ^ γ * (⨍ x in ball c R, ‖g x‖ ^ γ) +
        8 ^ γ * 4 ^ (n + 1) * CB * (R / t) ^ (n + 1) *
          ((⨍ x in ball c R, ‖G x‖ ^ γ) + D * (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hR : 0 < R := by linarith
  obtain ⟨z, hz, hcz⟩ := exists_inner_eq_and_dist_eq hν c c₀
  rw [abs_of_nonneg (sub_nonneg.2 hc)] at hcz
  -- The balls involved: `B(c, t) ⊆ B(z, 2t)` and `B(z, R/2) ⊆ B(c, R)`.
  have hsub₁ : ball c t ⊆ ball z (2 * t) := fun x hx => by
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x c z]
  have hsub₂ : ball z (R / 2) ⊆ ball c R := fun x hx => by
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x z c, dist_comm c z]
  obtain ⟨P, hP⟩ := exists_setAverage_ball_norm_sub_rpow_le_of_boundary hν hH hgσ hGσ hγ0 hγp hgp
    hGp hq hqp hz (hB z (2 * t) (R / 2) hz (by linarith) (by linarith))
  -- The oscillation on `B(c, t)` is at most `2^γ` times the deviation from `P`, and that is at most
  -- `2^(n+1)` times the deviation from `P` on `B(z, 2t)`.
  have h1 := (setAverage_norm_sub_setAverage_rpow_le
    ((hgp.restrict (ball c t)).integrableOn_of_subset ((ENNReal.one_le_ofReal.2 hγ).trans hγp)
      subset_rfl measure_ball_lt_top.ne) hγ
    ((hgp.restrict (ball c t)).integrableOn_norm_sub_rpow_of_subset hγ0 hγp subset_rfl
      measure_ball_lt_top.ne P)).trans
    (mul_le_mul_of_nonneg_left ((volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
      (.of_forall fun x => by positivity) ht.le hsub₁
      ((hgp.restrict (ball z (2 * t))).integrableOn_norm_sub_rpow_of_subset hγ0 hγp subset_rfl
        measure_ball_lt_top.ne P)) (by positivity))
  rw [show 2 * t / t = 2 by field_simp, finrank_euclideanSpace_fin] at h1
  -- Pass from `B(z, R/2)` to `B(c, R)`.
  obtain ⟨hX, hY, hZ⟩ := setAverage_ball_half_le hγ0 hγp hgp hGp hq hqp hR hsub₂
  exact le_of_le_two_pow_mul hγ0 hCB hD ht hR (average_nonneg fun x => by positivity)
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _) hX hY hZ h1 hP

/-- **Chaining the interior estimate.** On a ball `B(c, t) ⊆ H` with `ρ ≤ t ≤ R`, a bound for the
`L^γ` mean oscillation of `g` on `B(c, t)` by the averages over `B(c, R)` gives one on `B(c, ρ)`,
through the interior estimate. -/
private theorem setAverage_ball_norm_sub_setAverage_rpow_le_of_interior {γ CI D q q' α β : ℝ}
    (hγ : 0 < γ) (hD : 0 ≤ D) {g : E → V} {G : E → W} {p : ℝ≥0∞} (hγp : ENNReal.ofReal γ ≤ p)
    (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (γ * q) ≤ p) {c : E} {ρ t R : ℝ} (hρ : 0 < ρ) (hρt : ρ ≤ t)
    (htR : t ≤ R)
    (hI : ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
      CI * (ρ / t) ^ γ * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ) +
        CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ γ) +
          D * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    (hCI : 0 ≤ CI) (hβ : 0 ≤ β)
    (hbound : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ ≤
      α * (t / R) ^ γ * (⨍ x in ball c R, ‖g x‖ ^ γ) +
        β * (R / t) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ γ) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹)) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
      CI * α * (ρ / R) ^ γ * (⨍ x in ball c R, ‖g x‖ ^ γ) +
        CI * (β + 1) * (R / ρ) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ γ) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  have ht : 0 < t := hρ.trans_le hρt
  have hR : 0 < R := ht.trans_le htR
  -- Pass from `B(c, t)` to `B(c, R)` in the forcing terms.
  have hY := (volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
    (.of_forall (fun x => by positivity : ∀ x, 0 ≤ ‖G x‖ ^ γ)) ht.le (ball_subset_ball htR)
    ((hGp.restrict (ball c R)).integrableOn_norm_rpow_of_subset hγ hγp subset_rfl
        measure_ball_lt_top.ne)
  have hZ := (volume : Measure E).rpow_setAverage_ball_le_div_pow_rpow_mul
    (.of_forall (fun x => by positivity : ∀ x, 0 ≤ ‖g x‖ ^ (γ * q))) ht.le
    (ball_subset_ball htR)
    ((hgp.restrict (ball c R)).integrableOn_norm_rpow_of_subset (mul_pos hγ hq.pos) hqp
        subset_rfl measure_ball_lt_top.ne)
    (inv_nonneg.2 hq.pos.le)
  rw [finrank_euclideanSpace_fin] at hY hZ
  -- Weaken the factor `((R/t)^(n+1))^(1/q)` to `(R/t)^(n+1)`, as `t ≤ R` and `q ≥ 1`.
  replace hZ := hZ.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (one_le_pow₀ ((one_le_div ht).2 htR))
      (inv_le_one_of_one_le₀ hq.lt.le))
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))
  set X := ⨍ x in ball c R, ‖g x‖ ^ γ
  set W' := (⨍ x in ball c R, ‖G x‖ ^ γ) + D * (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹
  have hW : 0 ≤ W' := by
    have : 0 ≤ ⨍ x in ball c R, ‖G x‖ ^ γ := average_nonneg fun x => by positivity
    have : 0 ≤ (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹ :=
      Real.rpow_nonneg (average_nonneg fun x => by positivity) _
    positivity
  -- The forcing averages over `B(c, t)` are at most `(R/t)^(n+1)` times those over `B(c, R)`.
  have hforce : (⨍ x in ball c t, ‖G x‖ ^ γ) + D * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹ ≤
      (R / t) ^ (n + 1) * W' :=
    (add_le_add hY (mul_le_mul_of_nonneg_left hZ hD)).trans_eq (by ring)
  have hρt' : (ρ / t) ^ γ ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one ht).2 hρt) hγ.le
  have hρtR : (ρ / t) ^ γ * (t / R) ^ γ = (ρ / R) ^ γ := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ ht.ne']
  have hRt : (R / t) ^ (n + 1) ≤ (R / ρ) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by linarith) hρ hρt) _
  calc ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ
      ≤ CI * (ρ / t) ^ γ * (α * (t / R) ^ γ * X + β * (R / t) ^ (n + 1) * W') +
          CI * (t / ρ) ^ (n + 1) * ((R / t) ^ (n + 1) * W') := by
        refine hI.trans ?_
        gcongr
    _ = CI * α * ((ρ / t) ^ γ * (t / R) ^ γ) * X +
          CI * (β * ((ρ / t) ^ γ * (R / t) ^ (n + 1)) + (t / ρ * (R / t)) ^ (n + 1)) * W' := by
        ring
    _ ≤ CI * α * (ρ / R) ^ γ * X + CI * (β * (1 * (R / ρ) ^ (n + 1)) + (R / ρ) ^ (n + 1)) * W' := by
        rw [hρtR, show t / ρ * (R / t) = R / ρ by field_simp]
        gcongr
    _ = _ := by ring

/-- The constant `16^γ 16^(n+3) (C_I + 1) (C_B' + 1)` dominates every product `a b c` with
`a ≤ 16^γ`, `b ≤ 16^(n+3)` and `c ≤ (C_I + 1) (C_B' + 1)`, the form of every constant arising in the
case split of `setAverage_ball_norm_sub_setAverage_rpow_le_of_closedHalfSpace`. -/
private theorem mul_mul_le_sixteen_rpow_mul {γ CI CB a b c : ℝ} (ha : a ≤ 16 ^ γ)
    (hb0 : 0 ≤ b) (hb : b ≤ 16 ^ (n + 3)) (hc0 : 0 ≤ c) (hc : c ≤ (CI + 1) * (CB + 1)) :
    a * b * c ≤ 16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (CB + 1) := by
  rw [mul_assoc _ (CI + 1)]
  gcongr

/-- **The interior case of the case split.** If `B(c, R/4) ⊆ H` and `4ρ ≤ R`, the trivial bound on
`B(c, R/4)` followed by the interior estimate bounds the `L^γ` mean oscillation of `g` on
`B(c, ρ)` by the averages over `B(c, R)`. -/
private theorem setAverage_ball_norm_sub_setAverage_rpow_le_of_ball_subset [CompleteSpace V]
    {γ CI D q q' : ℝ} (hγ : 1 ≤ γ) (hCI : 0 ≤ CI) (hD : 0 ≤ D) {H : Set E} {g : E → V}
    {G : E → W} {p : ℝ≥0∞} (hγp : ENNReal.ofReal γ ≤ p) (hgp : MemLp g p volume)
    (hGp : MemLp G p volume) (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (γ * q) ≤ p)
    (hI : ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
        CI * (ρ / t) ^ γ * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ) +
          CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ γ) +
            D * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    {c : E} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : 4 * ρ ≤ R) (hball : ball c (R / 4) ⊆ H) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
      CI * (8 ^ γ * 4 ^ (n + 1)) * (ρ / R) ^ γ * (⨍ x in ball c R, ‖g x‖ ^ γ) +
        CI * (0 + 1) * (R / ρ) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ γ) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hR : 0 < R := by linarith
  have hρt : ρ ≤ R / 4 := by linarith
  -- The trivial bound on `B(c, R/4)`: `2^γ 4^(n+1) = 8^γ 4^(n+1) (1/4)^γ`.
  have h8 : (8 : ℝ) ^ γ * (4 : ℝ)⁻¹ ^ γ = 2 ^ γ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have htriv : ⨍ x in ball c (R / 4), ‖g x - ⨍ y in ball c (R / 4), g y‖ ^ γ ≤
      (8 ^ γ * 4 ^ (n + 1)) * (R / 4 / R) ^ γ * (⨍ x in ball c R, ‖g x‖ ^ γ) +
        0 * (R / (R / 4)) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ γ) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
    refine (setAverage_norm_sub_setAverage_rpow_le_mul hγ
      ((hgp.restrict (ball c R)).integrableOn_norm_rpow_of_subset hγ0 hγp subset_rfl
        measure_ball_lt_top.ne) (by linarith) (by linarith : R / 4 ≤ R)).trans (le_of_eq ?_)
    rw [finrank_euclideanSpace_fin, zero_mul, zero_mul, add_zero,
      show R / (R / 4) = 4 by field_simp, show R / 4 / R = 4⁻¹ by field_simp, ← h8]
    ring
  exact setAverage_ball_norm_sub_setAverage_rpow_le_of_interior hγ0 hD hγp hgp hGp hq hqp hρ hρt
    (by linarith) (hI c ρ (R / 4) hρ hρt hball) hCI le_rfl htriv

/-- The conversion closing the case split: a bound `α (ρ/R)^γ X + β (R/ρ)^(n+1) W` with
`α, β ≤ M` and `R = κρ` is a bound `M κ^(-γ) X + M κ^(n+1) W`. -/
private theorem le_div_rpow_mul_add_of_exists {γ O X W M κ ρ : ℝ} (hκ : 1 ≤ κ) (hρ : 0 < ρ)
    (hX : 0 ≤ X) (hW : 0 ≤ W) (h : ∃ α β : ℝ, α ≤ M ∧ β ≤ M ∧
      O ≤ α * (ρ / (κ * ρ)) ^ γ * X + β * (κ * ρ / ρ) ^ (n + 1) * W) :
    O ≤ M / κ ^ γ * X + M * κ ^ (n + 1) * W := by
  obtain ⟨α, β, hα, hβ, hbound⟩ := h
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  rw [show ρ / (κ * ρ) = κ⁻¹ by field_simp, show κ * ρ / ρ = κ by field_simp,
    Real.inv_rpow hκ0.le] at hbound
  calc O ≤ M * (κ ^ γ)⁻¹ * X + M * κ ^ (n + 1) * W := hbound.trans (by gcongr)
    _ = _ := by rw [div_eq_mul_inv]

/-- **The case split for `κ ≥ 8`.** For `c` with `c₀ ≤ ⟪c, ν⟫` and `κ ≥ 8`, the `L^γ` mean
oscillation of `g` on `B(c, ρ)` is at most `α (ρ/R)^γ X + β (R/ρ)^(n+1) W` with `R = κρ`, `X` and
`W` the averages over `B(c, R)` and `α, β ≤ 16^γ 16^(n+3) (C_I + 1) (C_B' + 1)`. The proof splits
according to the distance `d` from `c` to the hyperplane: if `d ≥ κρ/4` the interior estimate
applies on `B(c, κρ/4) ⊆ H`; if `d ≤ ρ` the boundary bound applies to `B(c, ρ)`; otherwise the
interior estimate on `B(c, d) ⊆ H` is followed by the boundary bound for `B(c, d)`. -/
private theorem exists_setAverage_ball_norm_sub_setAverage_rpow_le_of_eight_le [CompleteSpace V]
    {γ CI CB D q q' : ℝ} (hγ : 1 ≤ γ) (hCI : 0 < CI) (hCB : 0 < CB) (hD : 0 ≤ D) {H : Set E}
    {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (hγp : ENNReal.ofReal γ ≤ p)
    (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (γ * q) ≤ p)
    (hI : ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
        CI * (ρ / t) ^ γ * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ) +
          CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ γ) +
            D * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    (hB : ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ γ ≤
        CB * (s / r) ^ γ * (⨍ x in ball z r ∩ H, ‖g x‖ ^ γ) +
          CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ γ) +
            D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    {c : E} {ρ κ : ℝ} (hc : c₀ ≤ ⟪c, ν⟫_ℝ) (hρ : 0 < ρ) (hκ8 : 8 ≤ κ) :
    ∃ α β : ℝ, α ≤ 16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) ∧
      β ≤ 16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) ∧
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
        α * (ρ / (κ * ρ)) ^ γ * (⨍ x in ball c (κ * ρ), ‖g x‖ ^ γ) +
          β * (κ * ρ / ρ) ^ (n + 1) * ((⨍ x in ball c (κ * ρ), ‖G x‖ ^ γ) +
            D * (⨍ x in ball c (κ * ρ), ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- The factors that occur below, against the bounds `16^γ`, `16^(n+3)` and `(C_I + 1)(C_B' + 1)`,
  -- where `C_B' = 8^γ 4^(n+1) C_B`.
  have h816 : (8 : ℝ) ^ γ ≤ 16 ^ γ := Real.rpow_le_rpow (by norm_num) (by norm_num) hγ0.le
  have h116 : (1 : ℝ) ≤ 16 ^ γ := Real.one_le_rpow (by norm_num) hγ0.le
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 16 ^ (n + 3) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : (1 : ℝ) ≤ 16 ^ (n + 3) := one_le_pow₀ (by norm_num)
  have hX : 0 < 8 ^ γ * 4 ^ (n + 1) * CB := by positivity
  have hCB' : CB ≤ 8 ^ γ * 4 ^ (n + 1) * CB := le_mul_of_one_le_left hCB.le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hγ0.le)
      (one_le_pow₀ (by norm_num)))
  have hIB {a : ℝ} (ha : a ≤ 8 ^ γ * 4 ^ (n + 1) * CB + 1) :
      CI * a ≤ (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) := by nlinarith
  have hCI1 : CI ≤ (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) := by nlinarith
  set R := κ * ρ with hR_def
  set d := (⟪c, ν⟫_ℝ - c₀) / ‖ν‖
  -- A ball about `c` of radius at most `d`, the distance from `c` to the hyperplane, lies in `H`.
  have hballH {r : ℝ} (hr : r ≤ d) : ball c r ⊆ H := fun x hx =>
    (hH x).2 (ball_subset_setOf_lt_inner hν
      (by linarith [(le_div_iff₀ (norm_pos_iff.2 hν)).1 hr]) hx)
  rcases le_or_gt (R / 4) d with hd | hd
  · -- `d ≥ R/4`: the interior estimate on `B(c, R/4) ⊆ H`, after the trivial bound there.
    refine ⟨CI * (8 ^ γ * 4 ^ (n + 1)), CI * (0 + 1), ?_, ?_,
      setAverage_ball_norm_sub_setAverage_rpow_le_of_ball_subset hγ hCI.le hD hγp hgp hGp hq hqp
        hI hρ (by nlinarith) (hballH hd)⟩
    · exact (mul_mul_le_sixteen_rpow_mul h816 (by positivity) h4 hCI.le hCI1).trans_eq'
        (by ring)
    · exact (mul_mul_le_sixteen_rpow_mul h116 zero_le_one h1 hCI.le hCI1).trans_eq' (by ring)
  rcases le_or_gt d ρ with hdρ | hdρ
  · -- `d ≤ ρ`: the boundary bound on `B(c, ρ)`.
    have hMB := mul_mul_le_sixteen_rpow_mul h816 (by positivity) h4 hCB.le
      (show CB ≤ (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) by nlinarith)
    exact ⟨_, _, hMB, hMB, setAverage_ball_norm_sub_setAverage_rpow_le_of_boundary hγ hCB hD
      hν hH hgσ hGσ hγp hgp hGp hq hqp hB (R := R) hc hρ hdρ (by rw [hR_def]; nlinarith)⟩
  · -- `ρ < d < R/4`: the interior estimate on `B(c, d)`, then the boundary bound there.
    have hb := setAverage_ball_norm_sub_setAverage_rpow_le_of_boundary hγ hCB hD hν hH hgσ hGσ
      hγp hgp hGp hq hqp hB (R := R) hc (hρ.trans hdρ) le_rfl (by linarith)
    refine ⟨_, _, ?_, ?_, setAverage_ball_norm_sub_setAverage_rpow_le_of_interior hγ0 hD hγp hgp
      hGp hq hqp hρ hdρ.le (by linarith) (hI c ρ d hρ hdρ.le (hballH le_rfl)) hCI.le hX.le hb⟩
    · exact (mul_mul_le_sixteen_rpow_mul h816 (by positivity) h4 (by positivity)
        (hIB (a := CB) (by linarith))).trans_eq' (by ring)
    · exact (mul_mul_le_sixteen_rpow_mul h116 zero_le_one h1 (by positivity)
        (hIB le_rfl)).trans_eq' (by ring)

/-- **The mean oscillation bound on balls centred in the closed half-space.** For `c` with
`c₀ ≤ ⟪c, ν⟫` and `κ ≥ 1`, the `L^γ` mean oscillation of `g` on `B(c, ρ)` is bounded by the
averages over `B(c, κρ)`, in the form Krylov's sharp function method consumes. For `κ < 8` the
trivial bound `2^γ κ^(n+1) ⨍_{B(c, κρ)} ‖g‖^γ` suffices; for `κ ≥ 8` this is the case split of
`exists_setAverage_ball_norm_sub_setAverage_rpow_le_of_eight_le`. -/
private theorem setAverage_ball_norm_sub_setAverage_rpow_le_of_closedHalfSpace [CompleteSpace V]
    {γ CI CB D q q' : ℝ} (hγ : 1 ≤ γ) (hCI : 0 < CI) (hCB : 0 < CB) (hD : 0 ≤ D) {H : Set E}
    {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (hγp : ENNReal.ofReal γ ≤ p)
    (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (γ * q) ≤ p)
    (hI : ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
        CI * (ρ / t) ^ γ * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ) +
          CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ γ) +
            D * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    (hB : ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ γ ≤
        CB * (s / r) ^ γ * (⨍ x in ball z r ∩ H, ‖g x‖ ^ γ) +
          CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ γ) +
            D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    {c : E} {ρ κ : ℝ} (hc : c₀ ≤ ⟪c, ν⟫_ℝ) (hρ : 0 < ρ) (hκ : 1 ≤ κ) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
      16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) / κ ^ γ *
          (⨍ x in ball c (κ * ρ), ‖g x‖ ^ γ) +
        16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) * κ ^ (n + 1) *
          ((⨍ x in ball c (κ * ρ), ‖G x‖ ^ γ) +
            D * (⨍ x in ball c (κ * ρ), ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  refine le_div_rpow_mul_add_of_exists hκ hρ (average_nonneg fun x => by positivity)
    (add_nonneg (average_nonneg fun x => by positivity)
      (mul_nonneg hD (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))) ?_
  rcases lt_or_ge κ 8 with hκ8 | hκ8
  swap
  · exact exists_setAverage_ball_norm_sub_setAverage_rpow_le_of_eight_le hγ hCI hCB hD hν hH hgσ
      hGσ hγp hgp hGp hq hqp hI hB hc hρ hκ8
  -- `κ < 8`: the oscillation is at most `2^γ ⨍_{B(c, ρ)} ‖g‖^γ ≤ 2^γ κ^(n+1) ⨍_{B(c, κρ)} ‖g‖^γ`.
  refine ⟨2 ^ γ * κ ^ γ * κ ^ (n + 1) * 1, 0, mul_mul_le_sixteen_rpow_mul ?_ (by positivity)
      ((pow_le_pow_left₀ hκ0.le hκ8.le _).trans ((pow_le_pow_left₀ (by norm_num) (by norm_num)
        _).trans (pow_le_pow_right₀ (by norm_num) (by omega)))) zero_le_one
      (one_le_mul_of_one_le_of_one_le (by linarith)
        (by linarith [show 0 ≤ 8 ^ γ * 4 ^ (n + 1) * CB by positivity])),
      by positivity, ?_⟩
  · rw [← Real.mul_rpow (by norm_num) hκ0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hγ0.le
  refine (setAverage_norm_sub_setAverage_rpow_le_mul hγ
    ((hgp.restrict (ball c (κ * ρ))).integrableOn_norm_rpow_of_subset hγ0 hγp subset_rfl
      measure_ball_lt_top.ne) hρ.le (le_mul_of_one_le_left hρ.le hκ)).trans (le_of_eq ?_)
  rw [finrank_euclideanSpace_fin, zero_mul, zero_mul, add_zero, show ρ / (κ * ρ) = κ⁻¹ by
    field_simp, show κ * ρ / ρ = κ by field_simp, Real.inv_rpow hκ0.le]
  field_simp

/-- **The mean oscillation bound on every ball.** Up to the factor `2^γ`, the bound of
`setAverage_ball_norm_sub_setAverage_rpow_le_of_closedHalfSpace` holds for balls centred anywhere:
below the hyperplane, the reflection carries `B(c, ρ)` and `B(c, κρ)` onto the balls about `σ c`,
and the symmetries of `g` and `G` preserve every average involved. -/
private theorem setAverage_ball_norm_sub_setAverage_rpow_le_of_reflection [CompleteSpace V]
    {γ CI CB D q q' : ℝ} (hγ : 1 ≤ γ) (hCI : 0 < CI) (hCB : 0 < CB) (hD : 0 ≤ D) {H : Set E}
    {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hT : ∀ v, T (T v) = v)
    (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (hγp : ENNReal.ofReal γ ≤ p)
    (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (γ * q) ≤ p)
    (hI : ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
        CI * (ρ / t) ^ γ * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ) +
          CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ γ) +
            D * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    (hB : ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ γ ≤
        CB * (s / r) ^ γ * (⨍ x in ball z r ∩ H, ‖g x‖ ^ γ) +
          CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ γ) +
            D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (γ * q)) ^ q⁻¹))
    (c : E) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 1 ≤ κ) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
      2 ^ γ * (16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) / κ ^ γ *
          (⨍ x in ball c (κ * ρ), ‖g x‖ ^ γ) +
        16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1) * κ ^ (n + 1) *
          ((⨍ x in ball c (κ * ρ), ‖G x‖ ^ γ) +
            D * (⨍ x in ball c (κ * ρ), ‖g x‖ ^ (γ * q)) ^ q⁻¹)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  rcases le_or_gt c₀ ⟪c, ν⟫_ℝ with hc | hc
  · have h := setAverage_ball_norm_sub_setAverage_rpow_le_of_closedHalfSpace hγ hCI hCB hD hν hH
      hgσ hGσ hγp hgp hGp hq hqp hI hB hc hρ hκ
    exact h.trans (le_mul_of_one_le_left ((average_nonneg fun x => by positivity).trans h)
      (Real.one_le_rpow one_le_two hγ0.le))
  -- Below the hyperplane, reflect to the centre `c' = σ c`.
  set σ := hyperplaneReflection ν c₀
  set c' := σ c
  have hc' : c₀ ≤ ⟪c', ν⟫_ℝ := by rw [inner_hyperplaneReflection hν]; linarith
  have hcc : σ c' = c := hyperplaneReflection_hyperplaneReflection ν c₀ c
  -- Averages of functions invariant under `σ` agree on the two balls.
  have hinv (f : E → ℝ) (hf : ∀ x, f (σ x) = f x) (s : ℝ) :
      ⨍ x in ball c s, f x = ⨍ x in ball c' s, f x := by
    rw [← setAverage_ball_comp_hyperplaneReflection ν c₀ f c' s, hcc]
    exact average_congr (Filter.Eventually.of_forall fun x => (hf x).symm)
  have hgn (k : ℝ) : ∀ x, ‖g (σ x)‖ ^ k = ‖g x‖ ^ k := fun x => by
    rw [hgσ, norm_neg, LinearIsometryEquiv.norm_map]
  -- The deviation from `-T m'`, with `m'` the average over `B(c', ρ)`, is the oscillation there.
  set m' := ⨍ y in ball c' ρ, g y
  have hosc_eq : ⨍ x in ball c ρ, ‖g x - -T m'‖ ^ γ = ⨍ x in ball c' ρ, ‖g x - m'‖ ^ γ := by
    rw [← setAverage_ball_comp_hyperplaneReflection ν c₀ (fun x => ‖g x - m'‖ ^ γ) c' ρ, hcc]
    refine average_congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [hgσ, show -T (g x) - m' = -T (g x - -T m') by rw [map_sub, map_neg, hT]; abel, norm_neg,
      LinearIsometryEquiv.norm_map]
  refine (setAverage_norm_sub_setAverage_rpow_le
    ((hgp.restrict (ball c ρ)).integrableOn_of_subset ((ENNReal.one_le_ofReal.2 hγ).trans hγp)
      subset_rfl measure_ball_lt_top.ne) hγ
    ((hgp.restrict (ball c ρ)).integrableOn_norm_sub_rpow_of_subset hγ0 hγp
      subset_rfl measure_ball_lt_top.ne (-T m'))).trans ?_
  rw [hosc_eq, hinv _ (hgn γ), hinv (fun x => ‖G x‖ ^ γ) (fun x => by simp only [hGσ]),
    hinv _ (hgn (γ * q))]
  gcongr
  exact setAverage_ball_norm_sub_setAverage_rpow_le_of_closedHalfSpace hγ hCI hCB hD hν hH hgσ hGσ
    hγp hgp hGp hq hqp hI hB hc' hρ hκ

/-- **Krylov's sharp function method at a flat boundary.** Let `1 ≤ γ < p < ∞` and let
`C_I, C_B > 0`, `L ≥ 0`. There are constants `C` and `δ > 0`, depending only on `n`, `γ`, `p`,
`C_I`, `C_B` and `L`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let
`σ` be the reflection in its boundary hyperplane, let `T` be a linear isometric involution of `V`,
and let `g ∈ Lᵖ(ℝ^{n+1}; V)` and `G ∈ Lᵖ(ℝ^{n+1}; W)` satisfy `g ∘ σ = -T ∘ g` and `‖G ∘ σ‖ = ‖G‖`.
Write `D = (L^(γq' - 1) δ)^(1/q')` for Hölder conjugate exponents `q, q'`, and suppose that for
all such `q, q'` with `γq ≤ p`:

* for every ball `B(c, t) ⊆ H` and `0 < ρ ≤ t`,
  `⨍_{B(c, ρ)} ‖g - g_{B(c, ρ)}‖^γ ≤ C_I (ρ/t)^γ ⨍_{B(c, t)} ‖g - g_{B(c, t)}‖^γ`
  `  + C_I (t/ρ)^(n+1) (⨍_{B(c, t)} ‖G‖^γ + D (⨍_{B(c, t)} ‖g‖^(γq))^(1/q))`;
* for every `z` on the hyperplane and `0 < s ≤ r` there is `P` with `T P = -P` and
  `⨍_{B(z, s) ∩ H} ‖g - P‖^γ ≤ C_B (s/r)^γ ⨍_{B(z, r) ∩ H} ‖g‖^γ`
  `  + C_B (r/s)^(n+1) (⨍_{B(z, r) ∩ H} ‖G‖^γ + D (⨍_{B(z, r) ∩ H} ‖g‖^(γq))^(1/q))`.

Then `‖g‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ}`. -/
theorem exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_rpow_le [CompleteSpace V]
    {γ : ℝ} (hγ : 1 ≤ γ) {p : ℝ≥0∞} (hγp : ENNReal.ofReal γ < p) (hp_top : p ≠ ∞)
    {CI CB L : ℝ} (hCI : 0 < CI) (hCB : 0 < CB) (hL : 0 ≤ L) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Set E} {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → (∀ v, T (T v) = v) →
        (∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x)) →
        (∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) →
        MemLp g p volume → MemLp G p volume →
        (∀ q q' : ℝ, q.HolderConjugate q' → ENNReal.ofReal (γ * q) ≤ p →
          ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
            ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
              CI * (ρ / t) ^ γ * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ) +
                CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ γ) +
                  (L ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹)) →
        (∀ q q' : ℝ, q.HolderConjugate q' → ENNReal.ofReal (γ * q) ≤ p →
          ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
            ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ γ ≤
              CB * (s / r) ^ γ * (⨍ x in ball z r ∩ H, ‖g x‖ ^ γ) +
                CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ γ) +
                  (L ^ (γ * q' - 1) * δ) ^ q'⁻¹ *
                    (⨍ x in ball z r ∩ H, ‖g x‖ ^ (γ * q)) ^ q⁻¹)) →
        eLpNorm g p volume ≤ C * eLpNorm G p volume := by
  set M := 2 ^ γ * (16 ^ γ * 16 ^ (n + 3) * (CI + 1) * (8 ^ γ * 4 ^ (n + 1) * CB + 1))
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le (n := n)
    («E» := V) (F := W) hγ hγp hp_top M M M L
  refine ⟨C, δ, hδ, fun hν hH hT hgσ hGσ hgp hGp hI hB =>
    h hgp hGp fun q q' hq hqp c ρ κ hρ hκ => ?_⟩
  have hD : 0 ≤ (L ^ (γ * q' - 1) * δ) ^ q'⁻¹ :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hL _) hδ.le) _
  exact (setAverage_ball_norm_sub_setAverage_rpow_le_of_reflection hγ hCI hCB hD hν hH hT hgσ hGσ
    hγp.le hgp hGp hq hqp (hI q q' hq hqp) (hB q q' hq hqp) c hρ hκ).trans_eq (by ring)

end PDE

end TauCeti
