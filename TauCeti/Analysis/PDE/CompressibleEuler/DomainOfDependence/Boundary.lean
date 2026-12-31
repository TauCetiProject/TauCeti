/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Group.Order
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Future sound cones at the boundary of a domain of dependence

Suppose every past-inextendible causal curve in a set meets the initial data. At a missing
point after the initial time where the cone field has a limit of positive radius, no strictly
timelike ray can enter the set and stay there for even a short initial interval. Thus the
positive tangent cone of the complement contains every future sound velocity, including
the limiting null velocities.

This gives a differential inequality for any function with a local minimum on the complement.
In particular it controls the conormal of a regular boundary without requiring a smooth cone
field or a choice of its values outside the domain.

The file also contains a local estimate for moving cones. At a point where a level set is strictly
spacelike for a cone of speed `M` moving with a velocity `w`, the part of a slightly raised copy of
this moving cone on or above the level set is arbitrarily small near the point. This is what allows
a solution to be continued across a strictly spacelike boundary.

## Main results

* `TauCeti.CompressibleEuler.mem_posTangentConeAt_compl_of_futureDomainOfDependence_eq`: the future
  sound velocities belong to the positive tangent cone of the complement.
* `TauCeti.CompressibleEuler.mul_norm_comp_inr_le_of_futureDomainOfDependence_eq`: the differential
  inequality at the boundary of a domain of dependence.
* `TauCeti.CompressibleEuler.exists_forall_dist_le_of_mul_norm_comp_inr_lt`: moving cones across a
  strictly spacelike level set are small.
-/

public section

open Set Filter Topology Metric

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {q : ℝ × E} {c : ℝ} {v w : E}

/-- A ray with velocity in the nearby cones from a missing point has points outside the domain
arbitrarily close to its start, provided all data are at or before the starting time. -/
theorem frequently_notMem_of_futureDomainOfDependence_eq
    (hD : futureDomainOfDependence κ D S = D) (hq : q ∉ D)
    (hS : ∀ p ∈ S, p.1 ≤ q.1)
    (hw : ∀ᶠ p in 𝓝[D] q, ‖w - (κ p).2‖ ≤ (κ p).1) :
    ∃ᶠ r : ℝ in 𝓝[>] 0, q + r • ((1 : ℝ), w) ∉ D := by
  by_contra! h
  let x (t : ℝ) := q.2 + (t - q.1) • w
  have hx : Continuous x := by unfold x; fun_prop
  have hxq : (q.1, x q.1) = q := by simp [x]
  have hsub : Tendsto (fun t ↦ t - q.1) (𝓝[>] q.1) (𝓝[>] 0) :=
    le_of_eq (by rw [Filter.map_subRight_nhdsGT, sub_self])
  have hmem : ∀ᶠ t in 𝓝[>] q.1, (t, x t) ∈ D := by
    filter_upwards [hsub.eventually h] with t ht
    have heq : q + (t - q.1) • ((1 : ℝ), w) = (t, x t) := by
      ext <;> simp [x, add_comm q.1]
    rwa [heq] at ht
  have hlim : Tendsto (fun t ↦ (t, x t)) (𝓝[>] q.1) (𝓝[D] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem⟩
    exact hxq ▸ (continuous_id.prodMk hx).continuousWithinAt.tendsto (x := q.1)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hmem.and (hlim.eventually hw))
  -- The left endpoint is missing, so this half-open segment cannot be extended backwards.
  have hcurve : IsPastCausalCurve κ D (b, x b) (Ioc q.1 b) x :=
    ⟨isCausalCurve_add_smul ordConnected_Ioc q.1 q.2 w (fun _ ht ↦ (hb' ht).1)
      (fun _ ht ↦ (hb' ht).2), isGreatest_Ioc hb, rfl⟩
  have hi := hcurve.isPastInextendible_of_notMem hx.continuousWithinAt (by rwa [hxq])
  have hp : (b, x b) ∈ futureDomainOfDependence κ D S := hD.symm ▸ hcurve.mem b ⟨hb, le_rfl⟩
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 _ _ hcurve hi
  exact ht.1.not_ge (hS _ htS)

/-- All future sound velocities at a missing point belong to the positive tangent cone of
the complement when the sound cone has a positive-radius limit from inside the domain. -/
theorem mem_posTangentConeAt_compl_of_futureDomainOfDependence_eq
    (hD : futureDomainOfDependence κ D S = D) (hq : q ∉ D)
    (hS : ∀ p ∈ S, p.1 ≤ q.1) (hc : 0 < c) (hκ : Tendsto κ (𝓝[D] q) (𝓝 (c, v)))
    (hw : ‖w - v‖ ≤ c) : ((1 : ℝ), w) ∈ posTangentConeAt Dᶜ q := by
  have hclosed : IsClosed ((fun u : E ↦ ((1 : ℝ), u)) ⁻¹' posTangentConeAt Dᶜ q) :=
    isClosed_tangentConeAt.preimage (by fun_prop)
  have hball : ball v c ⊆ (fun u : E ↦ ((1 : ℝ), u)) ⁻¹' posTangentConeAt Dᶜ q := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    apply mem_posTangentConeAt_of_frequently_mem
    apply frequently_notMem_of_futureDomainOfDependence_eq hD hq hS
    have hlim := ((tendsto_const_nhds (x := u)).sub hκ.snd_nhds).norm
    exact (hlim.eventually_lt hκ.fst_nhds hu).mono fun _ h ↦ h.le
  have h := closure_minimal hball hclosed
  rw [closure_ball v hc.ne'] at h
  exact h (show w ∈ closedBall v c by rwa [mem_closedBall, dist_eq_norm])

/-- The differential of a function attaining a local minimum on the exterior is nonnegative
on the future sound cone. The domain need only be determined by data at or before this time. -/
theorem mul_norm_comp_inr_le_of_futureDomainOfDependence_eq
    (hD : futureDomainOfDependence κ D S = D) (hq : q ∉ D)
    (hS : ∀ p ∈ S, p.1 ≤ q.1) (hc : 0 < c) (hκ : Tendsto κ (𝓝[D] q) (𝓝 (c, v)))
    {φ : ℝ × E → ℝ} {L : (ℝ × E) →L[ℝ] ℝ} (hmin : IsLocalMinOn φ Dᶜ q)
    (hd : HasFDerivWithinAt φ L Dᶜ q) :
    c * ‖L.comp (.inr ℝ ℝ E)‖ ≤ L (1, v) := by
  have h := StrongDual.re_apply_add_mul_norm_le_iff (f := L.comp (.inr ℝ ℝ E))
    (x := 0) (u := L (1, v)) hc.le
  simp only [map_zero, RCLike.re_to_real, zero_add] at h
  apply h.2
  intro y hy
  rw [mem_closedBall, dist_zero_right] at hy
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← sub_nonneg,
    ← map_sub, Prod.mk_sub_mk, sub_zero]
  exact hmin.hasFDerivWithinAt_nonneg hd
    (mem_posTangentConeAt_compl_of_futureDomainOfDependence_eq hD hq hS hc hκ
      (by simpa using hy))

/-- The real inequality behind `exists_forall_dist_le_of_mul_norm_comp_inr_lt`. A point `(s, y)`
with `‖y‖ = Y` of the moving cone `Y + M s < ε`, on the nonnegative side of the hyperplane
`s a + b Y = 0` up to an error `η (|s| (1 + m) + Y)`, lies within a multiple of `ε` of the
origin, provided `η` is small compared with `a - M b`. -/
private theorem abs_mul_add_le_of_add_mul_lt {a b m M η ε s Y : ℝ} (hM : 0 < M) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hη : 0 < η) (hY : 0 ≤ Y) (hηa : 2 * η * (1 + m + M) ≤ a - M * b)
    (hlin : 0 ≤ s * a + b * Y + η * (|s| * (1 + m) + Y)) (hcone : Y + M * s < ε) :
    |s| * (1 + m) + Y ≤ ((1 + m) / M + 1 + 2 * (b + η) * (1 + m + M) / (a - M * b)) * ε := by
  have hγ : 0 < a - M * b := lt_of_lt_of_le (by positivity) hηa
  rcases le_or_gt 0 s with hs | hs
  · -- Above the vertex, the moving cone bounds the time and the distance to its axis.
    have hε : 0 ≤ ε := by nlinarith
    have h1 : s * (1 + m) ≤ (1 + m) / M * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      nlinarith
    have h2 : 0 ≤ 2 * (b + η) * (1 + m + M) / (a - M * b) * ε := by positivity
    rw [abs_of_nonneg hs]
    nlinarith
  · -- Below the vertex, the hyperplane bounds the time.
    rw [abs_of_neg hs] at hlin ⊢
    have h3 : -s * (a - M * b) < 2 * (b + η) * ε := by
      nlinarith [mul_lt_mul_of_pos_left hcone (by positivity : 0 < b + η),
        mul_le_mul_of_nonneg_left hηa (by linarith : 0 ≤ -s)]
    have hε : 0 < ε :=
      pos_of_mul_pos_right ((mul_pos (neg_pos.2 hs) hγ).trans h3) (by positivity)
    have h4 : -s * (1 + m + M) < 2 * (b + η) * (1 + m + M) / (a - M * b) * ε := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hγ]
      nlinarith [mul_lt_mul_of_pos_left h3 (by positivity : 0 < 1 + m + M)]
    have h5 : 0 ≤ (1 + m) / M * ε := by positivity
    nlinarith

/-- **Moving cones across a strictly spacelike hypersurface are small.** Let `φ` be differentiable
at `q`, and let the cone of speed `M` moving with the velocity `w` lie strictly inside the future of
the level set of `φ` through `q`: `M ‖∇φ(q)‖ < ∂ₜφ(q) + w · ∇φ(q)`. Then near `q` the part
`{φ ≥ φ q}` of the moving cone `‖x - q.2 - (t - q.1) w‖ + M (t - q.1) < ε` with vertex above `q`
lies in an arbitrarily small ball about `q` for `ε` small. Without the strict inequality the part
can be unbounded. -/
theorem exists_forall_dist_le_of_mul_norm_comp_inr_lt {φ : ℝ × E → ℝ} {A : (ℝ × E) →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ A q) {M : ℝ} (hM : 0 < M)
    (hMA : M * ‖A.comp (.inr ℝ ℝ E)‖ < A (1, w)) :
    ∃ R > 0, ∀ r > 0, ∃ ε > 0, ∀ z ∈ ball q R, φ q ≤ φ z →
      ‖z.2 - q.2 - (z.1 - q.1) • w‖ + M * (z.1 - q.1) < ε → dist z q ≤ r := by
  set B := A.comp (.inr ℝ ℝ E)
  set a := A (1, w)
  have hγ : 0 < a - M * ‖B‖ := by linarith
  -- The error of the linearisation of `φ` at `q` is at most `η` times the distance to `q`.
  set η := (a - M * ‖B‖) / (2 * (1 + ‖w‖ + M))
  have hη : 0 < η := div_pos hγ (by positivity)
  have hηa : 2 * η * (1 + ‖w‖ + M) ≤ a - M * ‖B‖ :=
    le_of_eq (by simp only [η]; field_simp)
  obtain ⟨R, hR, hRφ⟩ := Metric.eventually_nhds_iff.1 (hφ.isLittleO.def hη)
  refine ⟨R, hR, fun r hr ↦ ?_⟩
  set K := (1 + ‖w‖) / M + 1 + 2 * (‖B‖ + η) * (1 + ‖w‖ + M) / (a - M * ‖B‖)
  have hK : 0 < K := by positivity
  refine ⟨r / K, by positivity, fun z hz hφz hψ ↦ ?_⟩
  set s := z.1 - q.1
  set y := z.2 - q.2 - s • w
  have hzq : z - q = s • ((1 : ℝ), w) + (0, y) := by
    ext <;> simp [s, y]
  have hd : dist z q ≤ |s| * (1 + ‖w‖) + ‖y‖ := by
    rw [dist_eq_norm, hzq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
    simp only [norm_one, norm_zero]
    gcongr
    · exact max_le (by simp) (by simp)
    · exact max_le (norm_nonneg _) le_rfl
  -- `φ` is at most its linearisation `s a + B y` plus the error.
  have hlin : 0 ≤ s * a + ‖B‖ * ‖y‖ + η * (|s| * (1 + ‖w‖) + ‖y‖) := by
    have h1 := hRφ hz
    have hA : A (z - q) = s * a + B y := by
      rw [hzq, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply]
    rw [hA] at h1
    have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h1)
    rw [← dist_eq_norm] at h2
    have hBy : B y ≤ ‖B‖ * ‖y‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (B.le_opNorm y))
    nlinarith [mul_le_mul_of_nonneg_left hd hη.le]
  have hKr : K * (r / K) = r := by field_simp
  exact hd.trans ((abs_mul_add_le_of_add_mul_lt hM (norm_nonneg _) (norm_nonneg _) hη
    (norm_nonneg _) hηa hlin hψ).trans_eq hKr)

end TauCeti.CompressibleEuler
