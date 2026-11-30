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
in its boundary hyperplane, and let `T` be a linear isometric involution of a Hilbert space `V`.
Let `g : ℝ^{n+1} → V` be odd under the reflection, `g ∘ σ = -T ∘ g`, and let `G` satisfy
`‖G ∘ σ‖ = ‖G‖`, both in `Lᵖ` for some `2 < p < ∞`. This file proves that `‖g‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ}`
as soon as `g` satisfies two families of square mean oscillation estimates, the form in which
Krylov's estimates for the gradient or the Hessian of a solution of an elliptic equation near a
flat boundary come
(`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_sq_le`):

* **on balls inside `H`**, for `0 < ρ ≤ t` and `B(c, t) ⊆ H`,
  `⨍_{B(c, ρ)} ‖g - g_{B(c, ρ)}‖² ≤ C_I (ρ/t)² ⨍_{B(c, t)} ‖g - g_{B(c, t)}‖²`
  `  + C_I (t/ρ)^(n+1) (⨍_{B(c, t)} ‖G‖² + D (⨍_{B(c, t)} ‖g‖^(2q))^(1/q))`;
* **on half-balls centred on the hyperplane**, for `⟪z, ν⟫ = c₀` and `0 < s ≤ r`, there is `P`
  with `T P = -P` and
  `⨍_{B(z, s) ∩ H} ‖g - P‖² ≤ C_B (s/r)² ⨍_{B(z, r) ∩ H} ‖g‖²`
  `  + C_B (r/s)^(n+1) (⨍_{B(z, r) ∩ H} ‖G‖² + D (⨍_{B(z, r) ∩ H} ‖g‖^(2q))^(1/q))`,

for every pair of Hölder conjugate exponents `q, q'` with `2q ≤ p`, where
`D = (L^(2q' - 1) δ)^(1/q')` and `δ` is small enough, depending only on `n`, `p`, `C_I`, `C_B` and
`L`. In the applications `g` is the odd reflection of the gradient or of the tangential columns of
the Hessian of a solution on `H`, `G` is the reflected datum, `δ` bounds the mean deviation of the
coefficients from frozen elliptic matrices and `L` bounds that deviation pointwise. Only the
values on `H` enter the half-ball estimates; the frozen matrices need not be invariant under the
reflection, which coefficients of vanishing mean oscillation need not be.

## The argument

Krylov's sharp function method on the whole space
(`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le`) applies to `g` once the
square mean oscillation of `g` on every ball `B(c, ρ)` is bounded by averages over `B(c, κρ)`,
`κ ≥ 1`, with a factor `κ⁻²` on the average of `‖g‖²`.

* **Balls centred on the hyperplane.** Since `T P = -P`, the oddness of `g` makes `‖g - P‖²`,
  `‖g‖²` and `‖G‖²` invariant under `σ`, so their averages over a ball centred on the hyperplane
  are the averages over its upper half.
* **The case split.** For a centre `c` at distance `d` from the hyperplane and `κ ≥ 8`: if
  `d ≥ κρ/4` the interior estimate on `B(c, κρ/4) ⊆ H` suffices; if `d ≤ ρ` the boundary estimate at
  the foot `z` of the perpendicular from `c` applies on `B(z, 2ρ) ⊇ B(c, ρ)`; otherwise the interior
  estimate on `B(c, d) ⊆ H` is followed by the boundary estimate on `B(z, 2d) ⊇ B(c, d)`. Small
  `κ` is trivial, and centres below the hyperplane reduce to their reflections.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics **96**, AMS, 2008 (the sharp function method, and half-space problems).
* H. Dong, D. Kim, *Elliptic equations in divergence form with partially BMO coefficients*, Arch.
  Ration. Mech. Anal. **196** (2010), 25–70 (mean oscillation estimates on balls centred on a flat
  boundary, combined with interior ones).
-/

public section

open InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The trivial bound: the square mean oscillation of `g ∈ Lᵖ`, `2 ≤ p`, on `B(c, t)` is at most
`(R/t)^(n+1)` times the average of `‖g‖²` over `B(c, R)`, for `t ≤ R`. -/
private theorem setAverage_norm_sub_setAverage_sq_le_mul [CompleteSpace V] {g : E → V} {p : ℝ≥0∞}
    (hg : MemLp g p volume) (h2p : 2 ≤ p) {c : E} {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2 ≤
      (R / t) ^ (n + 1) * ⨍ x in ball c R, ‖g x‖ ^ 2 := by
  refine (setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq measure_ball_lt_top.ne
    ((hg.restrict (ball c t)).integrableOn_of_subset (one_le_two.trans h2p) subset_rfl
      measure_ball_lt_top.ne)
    ((hg.restrict (ball c t)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne 0)).trans ?_
  simp only [sub_zero]
  have h := (volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
    (fun x => by positivity : ∀ x, 0 ≤ ‖g x‖ ^ 2) ht (ball_subset_ball htR)
    (by simpa using ((hg.restrict (ball c R)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne 0))
  rwa [finrank_euclideanSpace_fin] at h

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
private theorem exists_setAverage_ball_norm_sub_sq_le_of_boundary {CB D q q' : ℝ} {H : Set E}
    {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (h2p : 2 ≤ p) (hgp : MemLp g p volume)
    (hGp : MemLp G p volume) (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (2 * q) ≤ p)
    {z : E} {s r : ℝ} (hz : ⟪z, ν⟫_ℝ = c₀)
    (hB : ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ 2 ≤
      CB * (s / r) ^ 2 * (⨍ x in ball z r ∩ H, ‖g x‖ ^ 2) +
        CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ 2) +
          D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (2 * q)) ^ q⁻¹)) :
    ∃ P : V, ⨍ x in ball z s, ‖g x - P‖ ^ 2 ≤
      CB * (s / r) ^ 2 * (⨍ x in ball z r, ‖g x‖ ^ 2) +
        CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r, ‖G x‖ ^ 2) +
          D * (⨍ x in ball z r, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  obtain ⟨P, hTP, hP⟩ := hB
  refine ⟨P, ?_⟩
  have hgnorm (x : E) : ‖g (hyperplaneReflection ν c₀ x) - P‖ = ‖g x - P‖ := by
    rw [hgσ, show -T (g x) - P = -T (g x - P) by rw [map_sub, hTP]; abel, norm_neg,
      LinearIsometryEquiv.norm_map]
  have hgnorm0 (x : E) : ‖g (hyperplaneReflection ν c₀ x)‖ = ‖g x‖ := by
    rw [hgσ, norm_neg, LinearIsometryEquiv.norm_map]
  have hsq {f : E → V} (hf : MemLp f p volume) (t : ℝ) (Q : V) :
      IntegrableOn (fun x => ‖f x - Q‖ ^ 2) (ball z t) :=
    (hf.restrict (ball z t)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne Q
  rw [setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖g x - P‖ ^ 2)
      (fun x => by simp only [hgnorm]) (hsq hgp s P),
    setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖g x‖ ^ 2)
      (fun x => by simp only [hgnorm0]) (by simpa using hsq hgp r 0),
    setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖G x‖ ^ 2)
      (fun x => by simp only [hGσ])
      (by simpa using ((hGp.restrict (ball z r)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
        measure_ball_lt_top.ne 0)),
    setAverage_ball_inter_eq_setAverage_ball hν hH hz (φ := fun x => ‖g x‖ ^ (2 * q))
      (fun x => by simp only [hgnorm0])
      ((hgp.restrict (ball z r)).integrableOn_norm_rpow_of_subset (mul_pos two_pos hq.pos) hqp
        subset_rfl measure_ball_lt_top.ne)] at hP
  exact hP

omit [InnerProductSpace ℝ V] in
/-- **Averages over an inner ball of half the radius.** If `B(z, R/2) ⊆ B(c, R)`, the averages over
`B(z, R/2)` of `‖g‖²` and `‖G‖²`, and the `1/q`-th power of that of `‖g‖^(2q)`, are at most
`2^(n+1)` times the corresponding quantities over `B(c, R)`. -/
private theorem setAverage_ball_half_le {g : E → V} {G : E → W} {p : ℝ≥0∞} {q q' : ℝ}
    (h2p : 2 ≤ p) (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (2 * q) ≤ p) {z c : E} {R : ℝ} (hR : 0 < R)
    (hsub : ball z (R / 2) ⊆ ball c R) :
    ⨍ x in ball z (R / 2), ‖g x‖ ^ 2 ≤ 2 ^ (n + 1) * ⨍ x in ball c R, ‖g x‖ ^ 2 ∧
      ⨍ x in ball z (R / 2), ‖G x‖ ^ 2 ≤ 2 ^ (n + 1) * ⨍ x in ball c R, ‖G x‖ ^ 2 ∧
      (⨍ x in ball z (R / 2), ‖g x‖ ^ (2 * q)) ^ q⁻¹ ≤
        2 ^ (n + 1) * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹ := by
  have hR2 : R / (R / 2) = 2 := by field_simp
  have hX := (volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
    (fun x => by positivity : ∀ x, 0 ≤ ‖g x‖ ^ 2) (by linarith : 0 < R / 2) hsub
    (by simpa using ((hgp.restrict (ball c R)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne 0))
  have hY := (volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
    (fun x => by positivity : ∀ x, 0 ≤ ‖G x‖ ^ 2) (by linarith : 0 < R / 2) hsub
    (by simpa using ((hGp.restrict (ball c R)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne 0))
  have hZ := (volume : Measure E).rpow_setAverage_ball_le_div_pow_rpow_mul
    (fun x => by positivity : ∀ x, 0 ≤ ‖g x‖ ^ (2 * q)) (by linarith : 0 < R / 2)
    hsub ((hgp.restrict (ball c R)).integrableOn_norm_rpow_of_subset (mul_pos two_pos hq.pos)
      hqp subset_rfl measure_ball_lt_top.ne) (inv_nonneg.2 hq.pos.le)
  rw [hR2, finrank_euclideanSpace_fin] at hX hY hZ
  -- Weaken the factor `(2^(n+1))^(1/q)` to `2^(n+1)`, as `q ≥ 1`.
  exact ⟨hX, hY, hZ.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (one_le_pow₀ one_le_two) (inv_le_one_of_one_le₀ hq.lt.le))
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))⟩

/-- The arithmetic of the boundary bound: the constants of the boundary estimate on `B(z, 2t)`,
read through `B(z, R/2) ⊆ B(c, R)`, combine into `16 · 2^(n+1) · 2^(n+1) · C_B`. -/
private theorem le_of_le_two_pow_mul {CB D t R O Q X Y Z X' Y' Z' : ℝ} (hCB : 0 < CB) (hD : 0 ≤ D)
    (ht : 0 < t) (hR : 0 < R) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hX : X' ≤ 2 ^ (n + 1) * X)
    (hY : Y' ≤ 2 ^ (n + 1) * Y) (hZ : Z' ≤ 2 ^ (n + 1) * Z) (h1 : O ≤ 2 ^ (n + 1) * Q)
    (hP : Q ≤ CB * (2 * t / (R / 2)) ^ 2 * X' + CB * (R / 2 / (2 * t)) ^ (n + 1) * (Y' + D * Z')) :
    O ≤ 16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB * (t / R) ^ 2 * X +
      16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB * (R / t) ^ (n + 1) * (Y + D * Z) := by
  calc O ≤ 2 ^ (n + 1) * (CB * (2 * t / (R / 2)) ^ 2 * (2 ^ (n + 1) * X) +
          CB * (R / 2 / (2 * t)) ^ (n + 1) * (2 ^ (n + 1) * Y + D * (2 ^ (n + 1) * Z))) := by
        refine h1.trans ?_
        gcongr
        exact hP.trans (by gcongr)
    _ = 16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB * (t / R) ^ 2 * X +
          CB * (R / t) ^ (n + 1) * (Y + D * Z) := by
        rw [show R / 2 / (2 * t) = (R / t) / 4 by field_simp; ring, div_pow (R / t) 4 (n + 1),
          show (4 : ℝ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) by rw [← mul_pow]; norm_num]
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        calc CB = 1 * 1 * 1 * CB := by ring
          _ ≤ 16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB := by
            gcongr
            · norm_num
            · exact one_le_pow₀ one_le_two
            · exact one_le_pow₀ one_le_two

/-- **The boundary bound.** Let `c` lie in the closed half-space at distance `d` from the
hyperplane, and let `d ≤ t` and `4t ≤ R`. The square mean oscillation of `g` on `B(c, t)` is
bounded by the averages over `B(c, R)` of `‖g‖²`, `‖G‖²` and `‖g‖^(2q)`, by the boundary step at
the foot `z` of the perpendicular from `c`, since `B(c, t) ⊆ B(z, 2t)` and `B(z, R/2) ⊆ B(c, R)`. -/
private theorem setAverage_ball_norm_sub_setAverage_sq_le_of_boundary [CompleteSpace V]
    {CB D q q' : ℝ} (hCB : 0 < CB) (hD : 0 ≤ D) {H : Set E} {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V}
    {g : E → V}
    {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (h2p : 2 ≤ p) (hgp : MemLp g p volume)
    (hGp : MemLp G p volume) (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (2 * q) ≤ p)
    (hB : ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ 2 ≤
        CB * (s / r) ^ 2 * (⨍ x in ball z r ∩ H, ‖g x‖ ^ 2) +
          CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ 2) +
            D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (2 * q)) ^ q⁻¹))
    {c : E} {t R : ℝ} (hc : c₀ ≤ ⟪c, ν⟫_ℝ) (ht : 0 < t) (hdt : (⟪c, ν⟫_ℝ - c₀) / ‖ν‖ ≤ t)
    (htR : 4 * t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2 ≤
      16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB * (t / R) ^ 2 * (⨍ x in ball c R, ‖g x‖ ^ 2) +
        16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB * (R / t) ^ (n + 1) *
          ((⨍ x in ball c R, ‖G x‖ ^ 2) + D * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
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
  obtain ⟨P, hP⟩ := exists_setAverage_ball_norm_sub_sq_le_of_boundary hν hH hgσ hGσ h2p hgp hGp
    hq hqp hz (hB z (2 * t) (R / 2) hz (by linarith) (by linarith))
  -- The oscillation on `B(c, t)` is at most the deviation from `P` on `B(z, 2t)`.
  have hgi {f : E → V} (hf : MemLp f p volume) (x : E) (r : ℝ) (Q : V) :
      IntegrableOn (fun y => ‖f y - Q‖ ^ 2) (ball x r) :=
    (hf.restrict (ball x r)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne Q
  have h1 := (setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq measure_ball_lt_top.ne
    ((hgp.restrict (ball c t)).integrableOn_of_subset (one_le_two.trans h2p) subset_rfl
      measure_ball_lt_top.ne) (hgi hgp c t P)).trans
    ((volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball (fun x => by positivity)
      ht hsub₁ (hgi hgp z (2 * t) P))
  rw [show 2 * t / t = 2 by field_simp, finrank_euclideanSpace_fin] at h1
  -- Pass from `B(z, R/2)` to `B(c, R)`.
  obtain ⟨hX, hY, hZ⟩ := setAverage_ball_half_le h2p hgp hGp hq hqp hR hsub₂
  exact le_of_le_two_pow_mul hCB hD ht hR (average_nonneg fun x => by positivity)
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _) hX hY hZ h1 hP

/-- **Chaining the interior estimate.** On a ball `B(c, t) ⊆ H` with `ρ ≤ t ≤ R`, a bound for the
square mean oscillation of `g` on `B(c, t)` by the averages over `B(c, R)` gives one on `B(c, ρ)`,
through the interior estimate. -/
private theorem setAverage_ball_norm_sub_setAverage_sq_le_of_interior {CI D q q' α β : ℝ}
    (hD : 0 ≤ D) {g : E → V} {G : E → W} {p : ℝ≥0∞} (h2p : 2 ≤ p)
    (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (2 * q) ≤ p) {c : E} {ρ t R : ℝ} (hρ : 0 < ρ) (hρt : ρ ≤ t) (htR : t ≤ R)
    (hI : ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
      CI * (ρ / t) ^ 2 * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
        CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ 2) +
          D * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹))
    (hCI : 0 ≤ CI) (hβ : 0 ≤ β)
    (hbound : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2 ≤
      α * (t / R) ^ 2 * (⨍ x in ball c R, ‖g x‖ ^ 2) +
        β * (R / t) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ 2) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹)) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
      CI * α * (ρ / R) ^ 2 * (⨍ x in ball c R, ‖g x‖ ^ 2) +
        CI * (β + 1) * (R / ρ) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ 2) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  have ht : 0 < t := hρ.trans_le hρt
  have hR : 0 < R := ht.trans_le htR
  -- Pass from `B(c, t)` to `B(c, R)` in the forcing terms.
  have hY := (volume : Measure E).setAverage_ball_le_div_pow_mul_setAverage_ball
    (fun x => by positivity : ∀ x, 0 ≤ ‖G x‖ ^ 2) ht (ball_subset_ball htR)
    (by simpa using ((hGp.restrict (ball c R)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne 0))
  have hZ := (volume : Measure E).rpow_setAverage_ball_le_div_pow_rpow_mul
    (fun x => by positivity : ∀ x, 0 ≤ ‖g x‖ ^ (2 * q)) ht (ball_subset_ball htR)
    ((hgp.restrict (ball c R)).integrableOn_norm_rpow_of_subset (mul_pos two_pos hq.pos) hqp
      subset_rfl measure_ball_lt_top.ne) (inv_nonneg.2 hq.pos.le)
  rw [finrank_euclideanSpace_fin] at hY hZ
  -- Weaken the factor `((R/t)^(n+1))^(1/q)` to `(R/t)^(n+1)`, as `t ≤ R` and `q ≥ 1`.
  replace hZ := hZ.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (one_le_pow₀ ((one_le_div ht).2 htR))
      (inv_le_one_of_one_le₀ hq.lt.le))
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))
  set X := ⨍ x in ball c R, ‖g x‖ ^ 2
  set W' := (⨍ x in ball c R, ‖G x‖ ^ 2) + D * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹
  have hW : 0 ≤ W' := by
    have : 0 ≤ ⨍ x in ball c R, ‖G x‖ ^ 2 := average_nonneg fun x => by positivity
    have : 0 ≤ (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹ :=
      Real.rpow_nonneg (average_nonneg fun x => by positivity) _
    positivity
  -- The forcing averages over `B(c, t)` are at most `(R/t)^(n+1)` times those over `B(c, R)`.
  have hforce : (⨍ x in ball c t, ‖G x‖ ^ 2) + D * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹ ≤
      (R / t) ^ (n + 1) * W' := by
    exact (add_le_add hY (mul_le_mul_of_nonneg_left hZ hD)).trans_eq (by ring)
  have hρt' : (ρ / t) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one ht).2 hρt)
  have hRt : (R / t) ^ (n + 1) ≤ (R / ρ) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by linarith) hρ hρt) _
  calc ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2
      ≤ CI * (ρ / t) ^ 2 * (α * (t / R) ^ 2 * X + β * (R / t) ^ (n + 1) * W') +
          CI * (t / ρ) ^ (n + 1) * ((R / t) ^ (n + 1) * W') := by
        refine hI.trans ?_
        gcongr
    _ = CI * α * (ρ / R) ^ 2 * X +
          CI * (β * ((ρ / t) ^ 2 * (R / t) ^ (n + 1)) + (R / ρ) ^ (n + 1)) * W' := by
        rw [div_pow ρ t, div_pow t R, div_pow t ρ, div_pow R t, div_pow ρ R, div_pow R ρ]
        field_simp
        ring
    _ ≤ CI * α * (ρ / R) ^ 2 * X + CI * (β * (R / ρ) ^ (n + 1) + (R / ρ) ^ (n + 1)) * W' := by
        gcongr
        calc (ρ / t) ^ 2 * (R / t) ^ (n + 1) ≤ 1 * (R / ρ) ^ (n + 1) :=
              mul_le_mul hρt' hRt (by positivity) zero_le_one
          _ = (R / ρ) ^ (n + 1) := one_mul _
    _ = _ := by ring

/-- The constant `16^(n+3) (C_I + 1) (C_B' + 1)` dominates every constant arising in the case
split of `setAverage_ball_norm_sub_setAverage_sq_le_of_closedHalfSpace`. -/
private theorem le_sixteen_pow_mul_add_one_mul_add_one {CI CB : ℝ} (hCI : 0 < CI) (hCB : 0 < CB) :
    (8 : ℝ) ^ (n + 3) ≤ 16 ^ (n + 3) * (CI + 1) * (CB + 1) ∧
      CI * (16 * 4 ^ (n + 1)) ≤ 16 ^ (n + 3) * (CI + 1) * (CB + 1) ∧
      CB ≤ 16 ^ (n + 3) * (CI + 1) * (CB + 1) ∧
      CI * (CB + 1) ≤ 16 ^ (n + 3) * (CI + 1) * (CB + 1) := by
  have hK1 : (1 : ℝ) ≤ 16 ^ (n + 3) := one_le_pow₀ (by norm_num)
  have hK8 : (8 : ℝ) ^ (n + 3) ≤ 16 ^ (n + 3) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hK16 : (16 : ℝ) * 4 ^ (n + 1) ≤ 16 ^ (n + 3) := by
    calc (16 : ℝ) * 4 ^ (n + 1) ≤ 16 * 16 ^ (n + 1) := by gcongr; norm_num
      _ = 16 ^ (n + 2) := by ring
      _ ≤ 16 ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hIB : (CI + 1) * (CB + 1) ≤ 16 ^ (n + 3) * (CI + 1) * (CB + 1) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hK1
  refine ⟨?_, ?_, ?_, (by nlinarith : CI * (CB + 1) ≤ (CI + 1) * (CB + 1)).trans hIB⟩
  · calc (8 : ℝ) ^ (n + 3) ≤ 16 ^ (n + 3) * 1 * 1 := by rw [mul_one, mul_one]; exact hK8
      _ ≤ _ := by gcongr <;> linarith
  · calc CI * (16 * 4 ^ (n + 1)) ≤ 16 ^ (n + 3) * (CI + 1) * 1 := by
          rw [mul_one, mul_comm (16 ^ (n + 3) : ℝ)]
          gcongr
          linarith
      _ ≤ _ := by gcongr; linarith
  · exact (by nlinarith : CB ≤ (CI + 1) * (CB + 1)).trans hIB

/-- **The interior case of the case split.** If `B(c, R/4) ⊆ H` and `4ρ ≤ R`, the trivial bound on
`B(c, R/4)` followed by the interior estimate bounds the square mean oscillation of `g` on
`B(c, ρ)` by the averages over `B(c, R)`. -/
private theorem setAverage_ball_norm_sub_setAverage_sq_le_of_ball_subset [CompleteSpace V]
    {CI D q q' : ℝ} (hCI : 0 ≤ CI) (hD : 0 ≤ D) {H : Set E} {g : E → V} {G : E → W} {p : ℝ≥0∞}
    (h2p : 2 ≤ p) (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hq : q.HolderConjugate q')
    (hqp : ENNReal.ofReal (2 * q) ≤ p)
    (hI : ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
        CI * (ρ / t) ^ 2 * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
          CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ 2) +
            D * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹))
    {c : E} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : 4 * ρ ≤ R) (hball : ball c (R / 4) ⊆ H) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
      CI * (16 * 4 ^ (n + 1)) * (ρ / R) ^ 2 * (⨍ x in ball c R, ‖g x‖ ^ 2) +
        CI * (0 + 1) * (R / ρ) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ 2) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  have hR : 0 < R := by linarith
  have hρt : ρ ≤ R / 4 := by linarith
  have htriv : ⨍ x in ball c (R / 4), ‖g x - ⨍ y in ball c (R / 4), g y‖ ^ 2 ≤
      (16 * 4 ^ (n + 1)) * (R / 4 / R) ^ 2 * (⨍ x in ball c R, ‖g x‖ ^ 2) +
        0 * (R / (R / 4)) ^ (n + 1) * ((⨍ x in ball c R, ‖G x‖ ^ 2) +
          D * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
    refine (setAverage_norm_sub_setAverage_sq_le_mul (R := R) hgp h2p (by linarith)
      (by linarith : R / 4 ≤ R)).trans (le_of_eq ?_)
    rw [zero_mul, zero_mul, add_zero, show R / (R / 4) = 4 by field_simp,
      show R / 4 / R = 4⁻¹ by field_simp]
    field_simp
    ring
  exact setAverage_ball_norm_sub_setAverage_sq_le_of_interior hD h2p hgp hGp hq hqp hρ hρt
    (by linarith) (hI c ρ (R / 4) hρ hρt hball) hCI le_rfl htriv

/-- The conversion closing the case split: a bound `α (ρ/R)² X + β (R/ρ)^(n+1) W` with `α, β ≤ M`
and `R = κρ` is a bound `M κ⁻² X + M κ^(n+1) W`. -/
private theorem le_div_sq_mul_add_of_exists {O X W M κ ρ : ℝ} (hκ : 1 ≤ κ) (hρ : 0 < ρ)
    (hX : 0 ≤ X) (hW : 0 ≤ W) (h : ∃ α β : ℝ, α ≤ M ∧ β ≤ M ∧
      O ≤ α * (ρ / (κ * ρ)) ^ 2 * X + β * (κ * ρ / ρ) ^ (n + 1) * W) :
    O ≤ M / κ ^ 2 * X + M * κ ^ (n + 1) * W := by
  obtain ⟨α, β, hα, hβ, hbound⟩ := h
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  rw [show ρ / (κ * ρ) = κ⁻¹ by field_simp, show κ * ρ / ρ = κ by field_simp] at hbound
  calc O ≤ M * κ⁻¹ ^ 2 * X + M * κ ^ (n + 1) * W := hbound.trans (by gcongr)
    _ = _ := by simp only [inv_pow]; ring

/-- **The mean oscillation bound on balls centred in the closed half-space.** For `c` with
`c₀ ≤ ⟪c, ν⟫` and `κ ≥ 1`, the square mean oscillation of `g` on `B(c, ρ)` is bounded by the
averages over `B(c, κρ)`, in the form Krylov's sharp function method consumes. The proof splits
according to the distance `d` from `c` to the hyperplane: for `κ < 8` the trivial bound suffices;
if `d ≥ κρ/4` the interior estimate applies on `B(c, κρ/4) ⊆ H`; if `d ≤ ρ` the boundary bound
applies to `B(c, ρ)`; otherwise the interior estimate on `B(c, d) ⊆ H` is followed by the boundary
bound for `B(c, d)`. -/
private theorem setAverage_ball_norm_sub_setAverage_sq_le_of_closedHalfSpace [CompleteSpace V]
    {CI CB D q q' : ℝ} (hCI : 0 < CI) (hCB : 0 < CB) (hD : 0 ≤ D) {H : Set E} {ν : E} {c₀ : ℝ}
    {T : V ≃ₗᵢ[ℝ] V}
    {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (h2p : 2 ≤ p) (hgp : MemLp g p volume)
    (hGp : MemLp G p volume) (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (2 * q) ≤ p)
    (hI : ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
        CI * (ρ / t) ^ 2 * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
          CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ 2) +
            D * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹))
    (hB : ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ 2 ≤
        CB * (s / r) ^ 2 * (⨍ x in ball z r ∩ H, ‖g x‖ ^ 2) +
          CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ 2) +
            D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (2 * q)) ^ q⁻¹))
    {c : E} {ρ κ : ℝ} (hc : c₀ ≤ ⟪c, ν⟫_ℝ) (hρ : 0 < ρ) (hκ : 1 ≤ κ) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
      16 ^ (n + 3) * (CI + 1) * (16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB + 1) / κ ^ 2 *
          (⨍ x in ball c (κ * ρ), ‖g x‖ ^ 2) +
        16 ^ (n + 3) * (CI + 1) * (16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB + 1) * κ ^ (n + 1) *
          ((⨍ x in ball c (κ * ρ), ‖G x‖ ^ 2) +
            D * (⨍ x in ball c (κ * ρ), ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  set CB' := 16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB
  have hCB' : 0 < CB' := by positivity
  set M := 16 ^ (n + 3) * (CI + 1) * (CB' + 1)
  obtain ⟨hM8, hMI, hMB, hMIB⟩ := le_sixteen_pow_mul_add_one_mul_add_one (n := n) hCI hCB'
  set R := κ * ρ with hR_def
  have hρR : ρ / R = κ⁻¹ := by rw [hR_def]; field_simp
  have hRρ : R / ρ = κ := by rw [hR_def]; field_simp
  set X := ⨍ x in ball c R, ‖g x‖ ^ 2 with hX_def
  set W' := (⨍ x in ball c R, ‖G x‖ ^ 2) + D * (⨍ x in ball c R, ‖g x‖ ^ (2 * q)) ^ q⁻¹
  have hX : 0 ≤ X := average_nonneg fun x => by positivity
  have hW : 0 ≤ W' := add_nonneg (average_nonneg fun x => by positivity)
    (mul_nonneg hD (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))
  -- Every case gives a bound `α (ρ/R)² X + β (R/ρ)^(n+1) W'` with `α, β ≤ M`.
  refine le_div_sq_mul_add_of_exists (M := M) hκ hρ hX hW ?_
  rcases lt_or_ge κ 8 with hκ8 | hκ8
  · -- `κ < 8`: the oscillation is at most `⨍_{B(c, ρ)} ‖g‖² ≤ κ^(n+1) X`.
    refine ⟨κ ^ (n + 3), 0, ?_, hCB'.le.trans hMB, ?_⟩
    · exact hM8.trans' (pow_le_pow_left₀ (by linarith) hκ8.le _)
    refine (setAverage_norm_sub_setAverage_sq_le_mul (R := R) hgp h2p hρ
      (le_mul_of_one_le_left hρ.le hκ)).trans (le_of_eq ?_)
    rw [← hX_def, zero_mul, zero_mul, add_zero, hρR, hRρ]
    field_simp
    ring
  set d := (⟪c, ν⟫_ℝ - c₀) / ‖ν‖
  -- A ball about `c` of radius at most `d`, the distance from `c` to the hyperplane, lies in `H`.
  have hballH {r : ℝ} (hr : r ≤ d) : ball c r ⊆ H := fun x hx =>
    (hH x).2 (ball_subset_setOf_lt_inner hν
      (by linarith [(le_div_iff₀ (norm_pos_iff.2 hν)).1 hr]) hx)
  rcases le_or_gt (R / 4) d with hd | hd
  · -- `d ≥ R/4`: the interior estimate on `B(c, R/4) ⊆ H`, after the trivial bound there.
    exact ⟨CI * (16 * 4 ^ (n + 1)), CI * (0 + 1), hMI,
      (by nlinarith : CI * (0 + 1) ≤ CI * (CB' + 1)).trans hMIB,
      setAverage_ball_norm_sub_setAverage_sq_le_of_ball_subset hCI.le hD h2p hgp hGp hq hqp hI hρ
        (by nlinarith) (hballH hd)⟩
  rcases le_or_gt d ρ with hdρ | hdρ
  · -- `d ≤ ρ`: the boundary bound on `B(c, ρ)`.
    have h := setAverage_ball_norm_sub_setAverage_sq_le_of_boundary hCB hD hν hH hgσ hGσ h2p hgp
      hGp hq hqp hB (R := R) hc hρ hdρ (by rw [hR_def]; nlinarith)
    exact ⟨CB', CB', hMB, hMB, h⟩
  · -- `ρ < d < R/4`: the interior estimate on `B(c, d)`, then the boundary bound there.
    have hball : ball c d ⊆ H := hballH le_rfl
    have hb := setAverage_ball_norm_sub_setAverage_sq_le_of_boundary hCB hD hν hH hgσ hGσ h2p hgp
      hGp hq hqp hB (R := R) hc (hρ.trans hdρ) le_rfl (by linarith)
    have h := setAverage_ball_norm_sub_setAverage_sq_le_of_interior hD h2p hgp hGp hq hqp hρ
      hdρ.le (by linarith) (hI c ρ d hρ hdρ.le hball) hCI.le hCB'.le hb
    exact ⟨CI * CB', CI * (CB' + 1), (by nlinarith : CI * CB' ≤ CI * (CB' + 1)).trans hMIB,
      hMIB, h⟩

/-- **The mean oscillation bound on every ball.** The bound of
`setAverage_ball_norm_sub_setAverage_sq_le_of_closedHalfSpace` holds for balls centred anywhere:
below the hyperplane, the reflection carries `B(c, ρ)` and `B(c, κρ)` onto the balls about `σ c`,
and the symmetries of `g` and `G` preserve every average involved. -/
private theorem setAverage_ball_norm_sub_setAverage_sq_le_of_reflection [CompleteSpace V]
    {CI CB D q q' : ℝ} (hCI : 0 < CI) (hCB : 0 < CB) (hD : 0 ≤ D) {H : Set E} {ν : E} {c₀ : ℝ}
    {T : V ≃ₗᵢ[ℝ] V}
    {g : E → V} {G : E → W} {p : ℝ≥0∞} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hT : ∀ v, T (T v) = v) (hgσ : ∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x))
    (hGσ : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) (h2p : 2 ≤ p) (hgp : MemLp g p volume)
    (hGp : MemLp G p volume) (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (2 * q) ≤ p)
    (hI : ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
        CI * (ρ / t) ^ 2 * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
          CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ 2) +
            D * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹))
    (hB : ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ 2 ≤
        CB * (s / r) ^ 2 * (⨍ x in ball z r ∩ H, ‖g x‖ ^ 2) +
          CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ 2) +
            D * (⨍ x in ball z r ∩ H, ‖g x‖ ^ (2 * q)) ^ q⁻¹))
    (c : E) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 1 ≤ κ) :
    ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
      16 ^ (n + 3) * (CI + 1) * (16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB + 1) / κ ^ 2 *
          (⨍ x in ball c (κ * ρ), ‖g x‖ ^ 2) +
        16 ^ (n + 3) * (CI + 1) * (16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB + 1) * κ ^ (n + 1) *
          ((⨍ x in ball c (κ * ρ), ‖G x‖ ^ 2) +
            D * (⨍ x in ball c (κ * ρ), ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  rcases le_or_gt c₀ ⟪c, ν⟫_ℝ with hc | hc
  · exact setAverage_ball_norm_sub_setAverage_sq_le_of_closedHalfSpace hCI hCB hD hν hH hgσ hGσ
      h2p hgp hGp hq hqp hI hB hc hρ hκ
  -- Below the hyperplane, reflect to the centre `c' = σ c`.
  set σ := hyperplaneReflection ν c₀
  set c' := σ c
  have hc' : c₀ ≤ ⟪c', ν⟫_ℝ := by
    rw [inner_hyperplaneReflection hν]
    linarith
  have hcc : σ c' = c := hyperplaneReflection_hyperplaneReflection ν c₀ c
  -- Averages of functions invariant under `σ` agree on the two balls.
  have hinv (f : E → ℝ) (hf : ∀ x, f (σ x) = f x) (s : ℝ) :
      ⨍ x in ball c s, f x = ⨍ x in ball c' s, f x := by
    rw [← setAverage_ball_comp_hyperplaneReflection ν c₀ f c' s, hcc]
    exact average_congr (Filter.Eventually.of_forall fun x => (hf x).symm)
  have hgn (k : ℝ) : ∀ x, ‖g (σ x)‖ ^ k = ‖g x‖ ^ k := fun x => by
    rw [hgσ, norm_neg, LinearIsometryEquiv.norm_map]
  have hgn2 : ∀ x, ‖g (σ x)‖ ^ 2 = ‖g x‖ ^ 2 := fun x => by
    rw [hgσ, norm_neg, LinearIsometryEquiv.norm_map]
  have hGn : ∀ x, ‖G (σ x)‖ ^ 2 = ‖G x‖ ^ 2 := fun x => by rw [hGσ]
  -- The oscillation about `-T m'`, with `m'` the average over `B(c', ρ)`, is the oscillation there.
  set m' := ⨍ y in ball c' ρ, g y
  have hosc_eq : ⨍ x in ball c ρ, ‖g x - -T m'‖ ^ 2 = ⨍ x in ball c' ρ, ‖g x - m'‖ ^ 2 := by
    rw [← setAverage_ball_comp_hyperplaneReflection ν c₀ (fun x => ‖g x - m'‖ ^ 2) c' ρ, hcc]
    refine average_congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [hgσ, show -T (g x) - m' = -T (g x - -T m') by rw [map_sub, map_neg, hT]; abel, norm_neg,
      LinearIsometryEquiv.norm_map]
  refine (setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq measure_ball_lt_top.ne
    ((hgp.restrict (ball c ρ)).integrableOn_of_subset (one_le_two.trans h2p) subset_rfl
      measure_ball_lt_top.ne)
    ((hgp.restrict (ball c ρ)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne (-T m'))).trans ?_
  rw [hosc_eq, hinv _ hgn2, hinv _ hGn, hinv _ (hgn (2 * q))]
  exact setAverage_ball_norm_sub_setAverage_sq_le_of_closedHalfSpace hCI hCB hD hν hH hgσ hGσ
    h2p hgp hGp hq hqp hI hB hc' hρ hκ

/-- **Krylov's sharp function method at a flat boundary.** Let `2 < p < ∞` and let
`C_I, C_B > 0`, `L ≥ 0`. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `C_I`,
`C_B` and `L`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `σ` be
the reflection in its boundary hyperplane, let `T` be a linear isometric involution of `V`, and let
`g ∈ Lᵖ(ℝ^{n+1}; V)` and `G ∈ Lᵖ(ℝ^{n+1}; W)` satisfy `g ∘ σ = -T ∘ g` and `‖G ∘ σ‖ = ‖G‖`.
Write `D = (L^(2q' - 1) δ)^(1/q')` for Hölder conjugate exponents `q, q'`, and suppose that for
all such `q, q'` with `2q ≤ p`:

* for every ball `B(c, t) ⊆ H` and `0 < ρ ≤ t`,
  `⨍_{B(c, ρ)} ‖g - g_{B(c, ρ)}‖² ≤ C_I (ρ/t)² ⨍_{B(c, t)} ‖g - g_{B(c, t)}‖²`
  `  + C_I (t/ρ)^(n+1) (⨍_{B(c, t)} ‖G‖² + D (⨍_{B(c, t)} ‖g‖^(2q))^(1/q))`;
* for every `z` on the hyperplane and `0 < s ≤ r` there is `P` with `T P = -P` and
  `⨍_{B(z, s) ∩ H} ‖g - P‖² ≤ C_B (s/r)² ⨍_{B(z, r) ∩ H} ‖g‖²`
  `  + C_B (r/s)^(n+1) (⨍_{B(z, r) ∩ H} ‖G‖² + D (⨍_{B(z, r) ∩ H} ‖g‖^(2q))^(1/q))`.

Then `‖g‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ}`. -/
theorem exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_sq_le [CompleteSpace V]
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) {CI CB L : ℝ} (hCI : 0 < CI) (hCB : 0 < CB)
    (hL : 0 ≤ L) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Set E} {ν : E} {c₀ : ℝ} {T : V ≃ₗᵢ[ℝ] V} {g : E → V} {G : E → W},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → (∀ v, T (T v) = v) →
        (∀ x, g (hyperplaneReflection ν c₀ x) = -T (g x)) →
        (∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖) →
        MemLp g p volume → MemLp G p volume →
        (∀ q q' : ℝ, q.HolderConjugate q' → ENNReal.ofReal (2 * q) ≤ p →
          ∀ (c : E) (ρ t : ℝ), 0 < ρ → ρ ≤ t → ball c t ⊆ H →
            ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
              CI * (ρ / t) ^ 2 * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
                CI * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ 2) +
                  (L ^ (2 * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹)) →
        (∀ q q' : ℝ, q.HolderConjugate q' → ENNReal.ofReal (2 * q) ≤ p →
          ∀ (z : E) (s r : ℝ), ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
            ∃ P : V, T P = -P ∧ ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ 2 ≤
              CB * (s / r) ^ 2 * (⨍ x in ball z r ∩ H, ‖g x‖ ^ 2) +
                CB * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ 2) +
                  (L ^ (2 * q' - 1) * δ) ^ q'⁻¹ *
                    (⨍ x in ball z r ∩ H, ‖g x‖ ^ (2 * q)) ^ q⁻¹)) →
        eLpNorm g p volume ≤ C * eLpNorm G p volume := by
  set M := 16 ^ (n + 3) * (CI + 1) * (16 * 2 ^ (n + 1) * 2 ^ (n + 1) * CB + 1)
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_norm_sub_rpow_le (n := n)
    («E» := V) (F := W) one_le_two (by rwa [ENNReal.ofReal_ofNat]) hp_top M M M L
  refine ⟨C, δ, hδ, fun hν hH hT hgσ hGσ hgp hGp hI hB =>
    h hgp hGp fun q q' hq hqp c ρ κ hρ hκ => ?_⟩
  have hD : 0 ≤ (L ^ (2 * q' - 1) * δ) ^ q'⁻¹ :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hL _) hδ.le) _
  simp only [Real.rpow_two]
  exact (setAverage_ball_norm_sub_setAverage_sq_le_of_reflection hCI hCB hD hν hH hT hgσ hGσ
    hp.le hgp hGp hq hqp (hI q q' hq hqp) (hB q q' hq hqp) c hρ hκ).trans_eq (by ring)

end PDE

end TauCeti
