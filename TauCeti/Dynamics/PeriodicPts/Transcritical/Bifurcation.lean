/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Dynamics.PeriodicPts.Transcritical
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Bifurcation.Transcritical
import TauCeti.Topology.MetricSpace.Infsep

/-!
# A periodic orbit crossing a fixed point, from the derivatives of the family

Let `φ s : E → E` be a continuous one-parameter family of self-maps of a finite-dimensional real
normed space, fixing `x₀` for `s` near `t`, and let `P = D(φ t)_{x₀}` satisfy `Pᵐ = 1` with
`m ≥ 2`. Then `x₀` is a totally degenerate zero of the displacement `x ↦ (φ t)^[m] x - x` of the
`m`-th iterate, whose zeros are the points fixed by `(φ t)^[m]`. Write the derivative of
`(s, x) ↦ D((φ s)^[m])_x` at `(t, x₀)` as `(σ, h) ↦ σ M + Q h`, and suppose that `Q w w ≠ 0` for
`w ≠ 0`, that the zeros of `G w = M w + Q w w / 2` are `0` and the orbit of a point `w₀` of least
period `m` under `P`, and that `M + Q w` is injective at each of them. This is the generic
situation of an area-preserving map of the plane whose fixed point has derivative a rotation by a
third of a turn, with `m = 3` (Meyer). Then
(`TauCeti.eventually_exists_isTranscritical_iterate`), for every small `ρ > 0` and then every
`δ > 0` small enough depending on `ρ`, the homotopy `τ ↦ φ (t - δ + 2 δ τ)` from `φ (t - δ)` to
`φ (t + δ)` has `m`-th iterates that form a transcritical resonance
(`ContinuousMap.Homotopy.IsTranscritical`) on the ball of radius `ρ` about `x₀`: an orbit of
least period `m` passes through the fixed point `x₀` as `s` crosses `t`. The fixed points of
`(φ s)^[m]` in that ball are moreover nondegenerate for `0 < |s - t| ≤ δ`. This is the input that
the invariance of Taubes's count of orbit tori under such a resonance takes as a hypothesis
(`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Transcritical`).

**The proof.** The transcritical bifurcation of zeros
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_transcritical`), applied to the displacement of the
`m`-th iterate, shows that the points near `x₀` fixed by `(φ s)^[m]`, for `s ≠ t` near `t`, are the
points `x₀ + (s - t) e(w)` for the zeros `w` of `G`, with `e(w)` close to `w`, and that they are
nondegenerate; at `s = t` the only one is `x₀`. To first order at `(t, x₀)` the family is
`x ↦ x₀ + P (x - x₀)`, since it fixes `x₀` for every `s`, so `φ s` maps the point labelled `w` to
a fixed point of `(φ s)^[m]` near `x₀ + (s - t) P w`. The zeros of `G` are uniformly separated, so
that point is the one labelled `P w`. Hence the point labelled `0` is `x₀`, and the points labelled
`P^[i] w₀` form one orbit of `φ s`, of least period `m` like `w₀` under `P`. All these points lie
within `O(|s - t|)` of `x₀`, so the fixed points of the homotopy of iterates form a compact subset
of the ball.

## Main results

* `TauCeti.eventually_exists_isTranscritical_iterate`: the `m`-th iterates of the family form a
  transcritical resonance on every small ball about `x₀`, between parameters `t ∓ δ` for every
  `δ > 0` small enough depending on the radius of the ball.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E → E} {t : ℝ} {x₀ : E}

/-- Near a point `(t, x₀)` fixed by every `φ s`, `s` near `t`, the family is, to first order,
`x ↦ x₀ + P (x - x₀)` with `P = D(φ t)_{x₀}`: the parameter does not enter at first order. -/
private theorem eventually_norm_apply_sub_le (hφd : DifferentiableAt ℝ (uncurry φ) (t, x₀))
    (hfix : ∀ᶠ s in 𝓝 t, φ s x₀ = x₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ × E in 𝓝 (t, x₀),
      ‖φ p.1 p.2 - (x₀ + fderiv ℝ (φ t) x₀ (p.2 - x₀))‖ ≤ η * (|p.1 - t| + ‖p.2 - x₀‖) := by
  set L := fderiv ℝ (uncurry φ) (t, x₀)
  have hL := hφd.hasFDerivAt
  have hP : HasFDerivAt (φ t) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
    hL.comp x₀ (hasFDerivAt_prodMk_right t x₀)
  -- Along the parameter the family is constant at `x₀`, so `L` vanishes on `ℝ × {0}`.
  have hs : L.comp (ContinuousLinearMap.inl ℝ ℝ E) = 0 :=
    (hL.comp t (hasFDerivAt_prodMk_left t x₀)).unique
      ((hasFDerivAt_const x₀ t).congr_of_eventuallyEq (hfix.mono fun s hs ↦ by simpa using hs))
  have hLp (p : ℝ × E) : L p = fderiv ℝ (φ t) x₀ p.2 := by
    have h1 := congrArg (fun T : ℝ →L[ℝ] E ↦ T p.1) hs
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, zero_apply] at h1
    rw [hP.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ← sub_eq_zero, ← map_sub, show p - (0, p.2) = (p.1, 0) by ext <;> simp, h1]
  filter_upwards [hL.isLittleO.def hη] with p hp
  rw [hLp] at hp
  simp only [uncurry_apply_pair, Prod.snd_sub] at hp
  have hfx : φ t x₀ = x₀ := hfix.self_of_nhds
  rw [hfx, sub_sub, ← Prod.mk.eta (p := p)] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)

variable {s σ ε d κ : ℝ} {m : ℕ} {U Z : Set E} {e : E → E} {P : E →L[ℝ] E}

/-- **The map permutes the rescaled fixed points as `P` permutes their limits.** Let the points
`x₀ + σ e(w)`, `w ∈ Z`, be the points of `U` fixed by `(φ s)^[m]`, with `e(w)` within `ε` of `w`,
for a set `Z` separated by `d` and mapped into itself by `P`. If `φ s` maps each of them into `U`,
to `x₀ + P (σ e(w))` up to `κ |σ|`, and `ε + κ + ‖P‖ ε < d`, then `φ s` maps `x₀ + σ e(w)` to
`x₀ + σ e(P w)`. -/
private theorem apply_add_smul_eq_add_smul_apply (hσ : σ ≠ 0)
    (hbij : BijOn (fun w ↦ x₀ + σ • e w) Z {x | x ∈ U ∧ (φ s)^[m] x = x})
    (he : ∀ w ∈ Z, dist (e w) w ≤ ε) (hsep : ∀ a ∈ Z, ∀ b ∈ Z, dist a b < d → a = b)
    (hPZ : ∀ w ∈ Z, P w ∈ Z)
    (hφ : ∀ w ∈ Z, ‖φ s (x₀ + σ • e w) - (x₀ + P (σ • e w))‖ ≤ κ * |σ|)
    (hU : ∀ w ∈ Z, φ s (x₀ + σ • e w) ∈ U) (hd : ε + κ + ‖P‖ * ε < d) {w : E} (hw : w ∈ Z) :
    φ s (x₀ + σ • e w) = x₀ + σ • e (P w) := by
  have hy : φ s (x₀ + σ • e w) ∈ {x | x ∈ U ∧ (φ s)^[m] x = x} :=
    ⟨hU w hw, by rw [← iterate_succ_apply, iterate_succ_apply', (hbij.mapsTo hw).2]⟩
  obtain ⟨w', hw', hw'eq⟩ := hbij.surjOn hy
  simp only at hw'eq
  suffices w' = P w by rw [← hw'eq, this]
  refine hsep w' hw' (P w) (hPZ w hw) ?_
  -- `σ e(w') = σ P e(w)` up to `κ |σ|`.
  have h1 : ‖e w' - P (e w)‖ ≤ κ := by
    have h := hφ w hw
    rw [← hw'eq, map_smul, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      mul_comm] at h
    exact le_of_mul_le_mul_right h (abs_pos.2 hσ)
  have h2 : dist (P (e w)) (P w) ≤ ‖P‖ * ε := by
    rw [dist_eq_norm, ← map_sub]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((dist_eq_norm (e w) w).symm.trans_le (he w hw)) (norm_nonneg _))
  calc dist w' (P w) ≤ dist w' (e w') + dist (e w') (P (e w)) + dist (P (e w)) (P w) :=
        dist_triangle4 _ _ _ _
    _ ≤ ε + κ + ‖P‖ * ε := by
        rw [dist_comm w', dist_eq_norm (e w') (P (e w))]
        gcongr
        exact he w' hw'
    _ < d := hd

/-- If `φ s` is `x ↦ x₀ + P (x - x₀)` up to `κ |σ|` at `x₀ + σ v` with `‖v‖ ≤ R`, then it maps
`x₀ + σ v` into the ball of radius `ρ` about `x₀` as soon as `|σ| (‖P‖ R + κ) < ρ`. -/
private theorem apply_add_smul_mem_ball {R ρ : ℝ} {v : E} (hv : ‖v‖ ≤ R)
    (hφ : ‖φ s (x₀ + σ • v) - (x₀ + P (σ • v))‖ ≤ κ * |σ|) (hσρ : |σ| * (‖P‖ * R + κ) < ρ) :
    φ s (x₀ + σ • v) ∈ ball x₀ ρ := by
  rw [mem_ball, dist_eq_norm]
  have hP : ‖P (σ • v)‖ ≤ ‖P‖ * (|σ| * R) := by
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg σ)
  calc ‖φ s (x₀ + σ • v) - x₀‖
      ≤ ‖φ s (x₀ + σ • v) - (x₀ + P (σ • v))‖ + ‖P (σ • v)‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (x₀ + P (σ • v)) _).trans_eq
          (by rw [add_sub_cancel_left])
    _ < ρ := by nlinarith

/-- The set `Z = {0} ∪ {P^[i] w₀ | i < m}`, for a point `w₀` of least period `m > 0` under `P`,
contains every iterate `P^[i] w₀` and is mapped into itself by `P`. -/
private theorem iterate_mem_and_apply_mem {w₀ : E}
    (hZ : Z = insert 0 (range fun i : Fin m ↦ P^[i] w₀)) (hw₀ : minimalPeriod P w₀ = m)
    (hm : 0 < m) : (∀ i, P^[i] w₀ ∈ Z) ∧ ∀ w ∈ Z, P w ∈ Z := by
  have hper : IsPeriodicPt P m w₀ := hw₀ ▸ isPeriodicPt_minimalPeriod P w₀
  have hiterZ (i : ℕ) : P^[i] w₀ ∈ Z := by
    rw [hZ, ← hper.iterate_mod_apply]
    exact mem_insert_of_mem _ ⟨⟨i % m, Nat.mod_lt _ hm⟩, rfl⟩
  refine ⟨hiterZ, fun w hw ↦ ?_⟩
  rw [hZ] at hw
  rcases hw with rfl | ⟨i, rfl⟩
  · simp [hZ]
  · simpa only [← iterate_succ_apply'] using hiterZ (i + 1)

/-- **The fixed points of the `m`-th iterate at one parameter.** Let the points `x₀ + σ e(w)`,
`w ∈ Z`, be the points of `U₀` fixed by `(φ s)^[m]`, with `e(w)` within `ε` of `w`, where `Z`
consists of `0` and of the orbit `P^[i] w₀`, `i < m`, of a point of least period `m` under `P`, is
separated by `d` and bounded by `R₀`. If `φ s` is `x ↦ x₀ + P (x - x₀)` up to `κ |σ|` on the ball
of radius `|σ| (R₀ + ε)` about `x₀`, which lies in `U₀` with room to spare, and
`ε + κ + ‖P‖ ε < d`, then the points of a ball `B` about `x₀` fixed by `(φ s)^[m]` are `x₀` and
the orbit of `q = x₀ + σ e(w₀)`, which has least period `m`, and all lie within `|σ| (R₀ + ε)` of
`x₀`. -/
private theorem setOf_eq_insert_range {R₀ ρ : ℝ} {w₀ : E} {U₀ : Set E}
    (hσ : σ ≠ 0) (hbij : BijOn (fun w ↦ x₀ + σ • e w) Z {x | x ∈ U₀ ∧ (φ s)^[m] x = x})
    (he : ∀ w ∈ Z, dist (e w) w ≤ ε) (hsep : ∀ a ∈ Z, ∀ b ∈ Z, dist a b < d → a = b)
    (hd : ε + κ + ‖P‖ * ε < d) (hZ : Z = insert 0 (range fun i : Fin m ↦ P^[i] w₀))
    (hw₀ : minimalPeriod P w₀ = m) (hm : 0 < m) (hR₀ : ∀ w ∈ Z, ‖w‖ ≤ R₀)
    (hρ : ball x₀ ρ ⊆ U₀) (hσρ : |σ| * ((‖P‖ + 1) * (R₀ + ε) + κ) < ρ)
    (hφ : ∀ v, ‖v‖ ≤ R₀ + ε → ‖φ s (x₀ + σ • v) - (x₀ + P (σ • v))‖ ≤ κ * |σ|)
    (hx₀ : (φ s)^[m] x₀ = x₀) :
    {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} =
        insert x₀ (range fun i : Fin m ↦ (φ s)^[i] (x₀ + σ • e w₀)) ∧
      minimalPeriod (φ s) (x₀ + σ • e w₀) = m ∧
      ∀ x, x ∈ ball x₀ ρ → (φ s)^[m] x = x → ‖x - x₀‖ ≤ |σ| * (R₀ + ε) := by
  have hσ' := abs_pos.2 hσ
  have h0Z : (0 : E) ∈ Z := hZ ▸ mem_insert _ _
  have hw₀Z : w₀ ∈ Z := hZ ▸ mem_insert_of_mem _ ⟨⟨0, hm⟩, rfl⟩
  have hε : 0 ≤ ε := dist_nonneg.trans (he 0 h0Z)
  have hR : 0 ≤ R₀ + ε := add_nonneg ((norm_nonneg _).trans (hR₀ 0 h0Z)) hε
  have hκ : 0 ≤ κ := by
    have h := (norm_nonneg _).trans (hφ 0 (by simpa using hR))
    nlinarith
  have hρ0 : 0 < ρ :=
    lt_of_le_of_lt (mul_nonneg hσ'.le (by nlinarith [norm_nonneg P])) hσρ
  have hew (w) (hw : w ∈ Z) : ‖e w‖ ≤ R₀ + ε := by
    calc ‖e w‖ = ‖w + (e w - w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w‖ + ‖e w - w‖ := norm_add_le _ _
      _ ≤ R₀ + ε := add_le_add (hR₀ w hw) (by rw [← dist_eq_norm]; exact he w hw)
  have hxw (w) (hw : w ∈ Z) : ‖x₀ + σ • e w - x₀‖ ≤ |σ| * (R₀ + ε) := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hew w hw) hσ'.le
  have hball (w) (hw : w ∈ Z) : x₀ + σ • e w ∈ ball x₀ ρ := by
    rw [mem_ball, dist_eq_norm]
    refine (hxw w hw).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hσ'.le) hσρ)
    nlinarith [norm_nonneg P]
  have hbij' : BijOn (fun w ↦ x₀ + σ • e w) Z {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} :=
    ⟨fun w hw ↦ ⟨hball w hw, (hbij.mapsTo hw).2⟩, hbij.injOn,
      fun x hx ↦ hbij.surjOn ⟨hρ hx.1, hx.2⟩⟩
  obtain ⟨hiterZ, hPZ⟩ := iterate_mem_and_apply_mem hZ hw₀ hm
  have hstep (w) (hw : w ∈ Z) : φ s (x₀ + σ • e w) = x₀ + σ • e (P w) :=
    apply_add_smul_eq_add_smul_apply hσ hbij' he hsep hPZ (fun w hw ↦ hφ _ (hew w hw))
      (fun w hw ↦ apply_add_smul_mem_ball (hew w hw) (hφ _ (hew w hw)) (by nlinarith)) hd hw
  have hiter (i : ℕ) : (φ s)^[i] (x₀ + σ • e w₀) = x₀ + σ • e (P^[i] w₀) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, hstep _ (hiterZ i), ← iterate_succ_apply' P]
  -- The point of `Z` sent to the trivial fixed point `x₀` is `0`.
  have hx₀' : x₀ + σ • e 0 = x₀ := by
    obtain ⟨w, hw, hwx⟩ := hbij'.surjOn ⟨mem_ball_self hρ0, hx₀⟩
    simp only [add_eq_left, smul_eq_zero, hσ, false_or] at hwx
    have h := he w hw
    rw [hwx, dist_comm, dist_zero_right] at h
    have hw0 : w = 0 := hsep w hw 0 h0Z (by rw [dist_zero_right]; nlinarith [norm_nonneg P])
    rw [← hw0, hwx, smul_zero, add_zero]
  refine ⟨?_, ?_, fun x hx hfx ↦ ?_⟩
  · rw [← hbij'.image_eq, hZ, image_insert_eq, ← range_comp]
    simp only [comp_def, hx₀', hiter]
  · rw [minimalPeriod_eq_minimalPeriod_iff.2 fun n ↦ ?_, hw₀]
    simp only [IsPeriodicPt, IsFixedPt, hiter]
    exact hbij'.injOn.eq_iff (hiterZ n) hw₀Z
  · obtain ⟨w, hw, rfl⟩ := hbij'.surjOn ⟨hx, hfx⟩
    exact hxw w hw

variable {M : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E}

/-- The transcritical bifurcation of zeros
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_transcritical`) read on the fixed points of the
`m`-th iterates `(φ s)^[m]`, the zeros of `x ↦ (φ s)^[m] x - x`, which are nondegenerate. -/
private theorem exists_mem_nhds_setOf_iterate_eq_transcritical [FiniteDimensional ℝ E]
    (hφd : DifferentiableAt ℝ (uncurry φ) (t, x₀)) (hfix : ∀ᶠ s in 𝓝 t, φ s x₀ = x₀)
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (φ p.1)^[m] p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (φ p.1)^[m] p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀))
    (hPm : fderiv ℝ (φ t) x₀ ^ m = 1) (hQ : ∀ w ≠ 0, Q w w ≠ 0)
    (hnd : ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → Injective (M + Q w)) :
    ∃ U ∈ 𝓝 x₀, {x | x ∈ U ∧ (φ t)^[m] x = x} = {x₀} ∧ ∀ ε > 0, ∀ᶠ s in 𝓝[≠] t,
      ∃ e : E → E, BijOn (fun w ↦ x₀ + (s - t) • e w) {w | M w + (2⁻¹ : ℝ) • Q w w = 0}
        {x | x ∈ U ∧ (φ s)^[m] x = x} ∧ ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 →
          dist (e w) w ≤ ε ∧ DifferentiableAt ℝ (φ s)^[m] (x₀ + (s - t) • e w) ∧
            (1 - fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w)).det ≠ 0 := by
  set f : ℝ → E → E := fun s x ↦ (φ s)^[m] x - x
  have hfd : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (f p.1) p.2 :=
    hdiff.mono fun p hp ↦ hp.sub differentiableAt_id
  have hfA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀) := by
    refine (hA.sub_const (ContinuousLinearMap.id ℝ E)).congr_of_eventuallyEq ?_
    filter_upwards [hdiff] with p hp
    exact (hp.hasFDerivAt.sub (hasFDerivAt_id p.2)).fderiv
  have hf0 : ∀ᶠ s in 𝓝 t, f s x₀ = 0 := hfix.mono fun s hs ↦ by simp [f, iterate_fixed hs]
  have hP : HasFDerivAt (φ t) (fderiv ℝ (φ t) x₀) x₀ :=
    (hφd.comp x₀ (differentiableAt_const t |>.prodMk differentiableAt_id)).hasFDerivAt
  have hfD : fderiv ℝ (f t) x₀ = 0 := by
    have h : HasFDerivAt (f t) (fderiv ℝ (φ t) x₀ ^ m - ContinuousLinearMap.id ℝ E) x₀ :=
      (hP.iterate hfix.self_of_nhds m).sub (hasFDerivAt_id x₀)
    rw [h.fderiv, hPm]
    exact sub_self _
  have hset (s : ℝ) (U : Set E) : {x | x ∈ U ∧ f s x = 0} = {x | x ∈ U ∧ (φ s)^[m] x = x} := by
    simp only [f, sub_eq_zero]
  obtain ⟨U, hU, hUt, hU'⟩ :=
    exists_mem_nhds_setOf_apply_eq_zero_transcritical hfd hfA hf0 hfD hQ hnd
  refine ⟨U, hU, hset t U ▸ hUt, fun ε hε ↦ ?_⟩
  filter_upwards [hU' ε hε, self_mem_nhdsWithin] with s ⟨e, he, hew⟩ hst
  refine ⟨e, hset s U ▸ he, fun w hw ↦ ⟨(hew w hw).1, ?_⟩⟩
  obtain ⟨-, hd, hsign⟩ := hew w hw
  -- `D(f s) = D((φ s)^[m]) - 1`, whose determinant has a nonzero sign.
  have hdiff' : DifferentiableAt ℝ (φ s)^[m] (x₀ + (s - t) • e w) := by
    simpa [f] using hd.add differentiableAt_id
  refine ⟨hdiff', ?_⟩
  have hfd' : fderiv ℝ (f s) (x₀ + (s - t) • e w) =
      -(1 - fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w)) := by
    have h : HasFDerivAt (f s) (fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w) -
        ContinuousLinearMap.id ℝ E) (x₀ + (s - t) • e w) :=
      hdiff'.hasFDerivAt.sub (hasFDerivAt_id _)
    rw [h.fderiv, neg_sub, ContinuousLinearMap.one_def]
  have hinj (T : E →L[ℝ] E) : T.det ≠ 0 ↔ Injective T := by
    rw [ContinuousLinearMap.det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]
  have hσ : SignType.sign ((s - t) ^ Module.finrank ℝ E) ≠ 0 := by
    exact sign_ne_zero.2 (pow_ne_zero _ (sub_ne_zero.2 hst))
  have hMQ : SignType.sign (M + Q w).det ≠ 0 := by
    simpa [sign_eq_zero_iff] using (hinj _).2 (hnd w hw)
  have hf' : (fderiv ℝ (f s) (x₀ + (s - t) • e w)).det ≠ 0 := by
    rw [← sign_ne_zero, hsign]
    exact mul_ne_zero hσ hMQ
  rw [hfd', hinj] at hf'
  refine (hinj _).2 fun a b hab ↦ hf' ?_
  simp only [neg_apply, hab]

/-- **The fixed points at one parameter, from the rescaled zeros.** Given, at a parameter `s ≠ t`,
the points `x₀ + (s - t) e(w)`, `w ∈ Z`, of `U₀` fixed by `(φ s)^[m]`, with `e(w)` within `ε` of
`w` and nondegenerate, and the first-order expansion of the family on the ball of radius `r₁` about
`(t, x₀)`, the points of the ball of radius `ρ` about `x₀` fixed by `(φ s)^[m]` are `x₀` and one
orbit of least period `m`, all within `|s - t| (R₀ + ε)` of `x₀` and nondegenerate, once
`|s - t| C < min r₁ ρ` for the constant `C` below. -/
private theorem exists_setOf_eq_insert_range {R₀ ρ r₁ : ℝ} {w₀ : E}
    {U₀ : Set E} (hst : s ≠ t)
    (hbij : ∃ e : E → E, BijOn (fun w ↦ x₀ + (s - t) • e w) Z {x | x ∈ U₀ ∧ (φ s)^[m] x = x} ∧
      ∀ w ∈ Z, dist (e w) w ≤ ε ∧ DifferentiableAt ℝ (φ s)^[m] (x₀ + (s - t) • e w) ∧
        (1 - fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w)).det ≠ 0)
    (hφr : ∀ y ∈ ball (t, x₀) r₁, ‖φ y.1 y.2 - (x₀ + P (y.2 - x₀))‖ ≤
      κ / (1 + R₀ + ε) * (|y.1 - t| + ‖y.2 - x₀‖))
    (hsep : ∀ a ∈ Z, ∀ b ∈ Z, dist a b < d → a = b) (hd : ε + κ + ‖P‖ * ε < d)
    (hZ : Z = insert 0 (range fun i : Fin m ↦ P^[i] w₀)) (hw₀ : minimalPeriod P w₀ = m)
    (hm : 0 < m) (hR₀ : ∀ w ∈ Z, ‖w‖ ≤ R₀) (hR₀ε : 0 ≤ R₀ + ε) (hκ : 0 < κ)
    (hρU : ball x₀ ρ ⊆ U₀) (hσ : |s - t| * ((‖P‖ + 1) * (R₀ + ε + 1) + κ + 1) < min r₁ ρ)
    (hx₀ : (φ s)^[m] x₀ = x₀) : ∃ q,
      {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} = insert x₀ (range fun i : Fin m ↦ (φ s)^[i] q) ∧
      minimalPeriod (φ s) q = m ∧
      ∀ x, x ∈ ball x₀ ρ → (φ s)^[m] x = x → ‖x - x₀‖ ≤ |s - t| * (R₀ + ε) ∧
        DifferentiableAt ℝ (φ s)^[m] x ∧ (1 - fderiv ℝ (φ s)^[m] x).det ≠ 0 := by
  obtain ⟨e, he, hew⟩ := hbij
  rw [lt_min_iff] at hσ
  have hσ0 := abs_nonneg (s - t)
  have hP := norm_nonneg P
  have hσP : |s - t| * ((‖P‖ + 1) * (R₀ + ε)) ≤ |s - t| * ((‖P‖ + 1) * (R₀ + ε + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hσ0
  have hσC : |s - t| * (R₀ + ε + 1) ≤ |s - t| * ((‖P‖ + 1) * (R₀ + ε + 1) + κ + 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hσ0
  have hφs (v : E) (hv : ‖v‖ ≤ R₀ + ε) :
      ‖φ s (x₀ + (s - t) • v) - (x₀ + P ((s - t) • v))‖ ≤ κ * |s - t| := by
    have hσv := mul_le_mul_of_nonneg_left hv hσ0
    have h := hφr (s, x₀ + (s - t) • v) (by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs]
      exact max_lt (by nlinarith) (by nlinarith))
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hκ.le hσ0)]
  obtain ⟨hset, hper, hbd⟩ := setOf_eq_insert_range (sub_ne_zero.2 hst) he
    (fun w hw ↦ (hew w hw).1) hsep hd hZ hw₀ hm hR₀ hρU (by nlinarith) hφs hx₀
  refine ⟨_, hset, hper, fun x hx hfx ↦ ⟨hbd x hx hfx, ?_⟩⟩
  obtain ⟨w, hw, rfl⟩ := he.surjOn ⟨hρU hx, hfx⟩
  exact (hew w hw).2

/-- **Assembling the transcritical resonance.** For a continuous family `φ`, if the points of the
ball `B` of radius `ρ` about `x₀` fixed by `(φ s)^[m]` lie within `r < ρ` of `x₀` for
`|s - t| ≤ δ`, and at `s = t ∓ δ` they are `x₀`, fixed by `φ s`, and one orbit of least period
`m ≥ 2`, then the `m`-th iterates of the homotopy `τ ↦ φ (t - δ + 2 δ τ)` form a transcritical
resonance on `B`. -/
private theorem exists_isTranscritical_of_forall_norm_le [FiniteDimensional ℝ E]
    (hφ : Continuous (uncurry φ))
    {δ ρ r : ℝ} (hδ : 0 < δ) (hm : 1 < m) (hrρ : r < ρ)
    (hfix₀ : φ (t - δ) x₀ = x₀) (hfix₁ : φ (t + δ) x₀ = x₀)
    (hbd : ∀ s, |s - t| ≤ δ → ∀ x ∈ ball x₀ ρ, (φ s)^[m] x = x → ‖x - x₀‖ ≤ r)
    (hend : ∀ s, |s - t| = δ → ∃ q, {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} =
      insert x₀ (range fun i : Fin m ↦ (φ s)^[i] q) ∧ minimalPeriod (φ s) q = m) :
    ∃ (Ψ : (⟨φ (t - δ), hφ.uncurry_left _⟩ : C(E, E)).Homotopy ⟨φ (t + δ), hφ.uncurry_left _⟩)
      (q₀ q₁ : E), (∀ p, Ψ p = φ (t - δ + 2 * δ * p.1) p.2) ∧
      (Ψ.iterate m).IsTranscritical ⟨ball x₀ ρ, isOpen_ball⟩ x₀ x₀ q₀ q₁ := by
  let Ψ : (⟨φ (t - δ), hφ.uncurry_left _⟩ : C(E, E)).Homotopy ⟨φ (t + δ), hφ.uncurry_left _⟩ :=
    { toFun := fun p ↦ φ (t - δ + 2 * δ * p.1) p.2
      continuous_toFun := hφ.comp (f := fun p : unitInterval × E ↦ (t - δ + 2 * δ * p.1, p.2))
        (by fun_prop)
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by
        simp only [Set.Icc.coe_one, mul_one, ContinuousMap.coe_mk]
        congr 1
        ring }
  have hΨ (τ : unitInterval) : |t - δ + 2 * δ * τ - t| ≤ δ := by
    rw [abs_le]
    constructor <;> nlinarith [unitInterval.nonneg τ, unitInterval.le_one τ]
  -- `Ψ` evaluates by its defining `toFun`.
  have hΨp (p : unitInterval × E) : Ψ p = φ (t - δ + 2 * δ * p.1) p.2 := rfl
  have hΨm (p : unitInterval × E) : Ψ.iterate m p = (φ (t - δ + 2 * δ * p.1))^[m] p.2 := by
    simp only [ContinuousMap.Homotopy.iterate_apply, hΨp]
  obtain ⟨q₀, hq₀, hq₀'⟩ := hend (t - δ) (by simp [abs_of_pos hδ])
  obtain ⟨q₁, hq₁, hq₁'⟩ := hend (t + δ) (by simp [abs_of_pos hδ])
  refine ⟨Ψ, q₀, q₁, hΨp, ⟨?_, hm, hfix₀, hfix₁, hq₀', hq₁', hq₀, hq₁⟩⟩
  -- The fixed points of the homotopy of iterates lie in a compact set inside the ball.
  refine ContinuousMap.Homotopy.isCompact_setOf_apply_eq_of_isCompact
    ((Ψ.iterate m).compContinuousMap (⟨ball x₀ ρ, isOpen_ball⟩ : Opens E).subtypeVal)
    (F := {p : unitInterval × E | p.2 ∈ closedBall x₀ r ∧ Ψ.iterate m p = p.2})
    ((isCompact_univ.prod (isCompact_closedBall x₀ _)).of_isClosed_subset
      ((isClosed_closedBall.preimage continuous_snd).inter
        (isClosed_eq (Ψ.iterate m).continuous continuous_snd)) fun p hp ↦ ⟨trivial, hp.1⟩)
    (fun p hp ↦ closedBall_subset_ball hrρ hp.1) fun τ z ↦ ?_
  simp only [ContinuousMap.Homotopy.compContinuousMap_apply, Opens.subtypeVal_apply,
    mem_ofPred_eq, mem_closedBall, dist_eq_norm, hΨm]
  exact ⟨fun h ↦ ⟨hbd _ (hΨ τ) z z.property h, h⟩, And.right⟩

/-- **A periodic orbit crossing a fixed point, from the derivatives of the family.** Let `φ s` be
a continuous family of self-maps of a finite-dimensional real normed space, differentiable at
`(t, x₀)` as a function of `(s, x)`, fixing `x₀` for `s` near `t`, and let `P = D(φ t)_{x₀}`
satisfy `Pᵐ = 1` with `m ≥ 2`. Suppose that the `m`-th iterates are differentiable near `(t, x₀)`
and that their derivative `(s, x) ↦ D((φ s)^[m])_x` has derivative `(σ, h) ↦ σ M + Q h` at
`(t, x₀)`, where `Q w w ≠ 0` for `w ≠ 0`, that the zeros of `G w = M w + Q w w / 2` are `0` and
the `P`-orbit of a point `w₀` of least period `m` under `P`, and that `M + Q w` is injective at
each of them. Then, for every small `ρ > 0` and then every `δ > 0` small enough depending on
`ρ`, the homotopy `τ ↦ φ (t - δ + 2 δ τ)` from `φ (t - δ)` to `φ (t + δ)` has `m`-th iterates
that form a transcritical resonance (`ContinuousMap.Homotopy.IsTranscritical`) on the ball of
radius `ρ` about `x₀`, from `x₀` and an orbit of least period `m` to `x₀` and another such orbit;
and the fixed points of `(φ s)^[m]` in that ball are nondegenerate for `0 < |s - t| ≤ δ`:
`(φ s)^[m]` is differentiable at each of them, with `det (1 - D((φ s)^[m])) ≠ 0` there. -/
theorem eventually_exists_isTranscritical_iterate [FiniteDimensional ℝ E] {w₀ : E}
    (hφ : Continuous (uncurry φ)) (hφd : DifferentiableAt ℝ (uncurry φ) (t, x₀))
    (hfix : ∀ᶠ s in 𝓝 t, φ s x₀ = x₀)
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (φ p.1)^[m] p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (φ p.1)^[m] p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀))
    (hPm : fderiv ℝ (φ t) x₀ ^ m = 1) (hm : 1 < m) (hQ : ∀ w ≠ 0, Q w w ≠ 0)
    (hZ : {w | M w + (2⁻¹ : ℝ) • Q w w = 0} =
      insert 0 (range fun i : Fin m ↦ (fderiv ℝ (φ t) x₀)^[i] w₀))
    (hw₀ : minimalPeriod (fderiv ℝ (φ t) x₀) w₀ = m)
    (hnd : ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → Injective (M + Q w)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (Ψ : (⟨φ (t - δ), hφ.uncurry_left _⟩ :
        C(E, E)).Homotopy ⟨φ (t + δ), hφ.uncurry_left _⟩) (q₀ q₁ : E),
      (∀ p, Ψ p = φ (t - δ + 2 * δ * p.1) p.2) ∧
      (Ψ.iterate m).IsTranscritical ⟨ball x₀ ρ, isOpen_ball⟩ x₀ x₀ q₀ q₁ ∧
      ∀ s, |s - t| ≤ δ → s ≠ t → ∀ x ∈ ball x₀ ρ, (φ s)^[m] x = x →
        DifferentiableAt ℝ (φ s)^[m] x ∧ (1 - fderiv ℝ (φ s)^[m] x).det ≠ 0 := by
  set P := fderiv ℝ (φ t) x₀
  set Z := {w | M w + (2⁻¹ : ℝ) • Q w w = 0}
  obtain ⟨U₀, hU₀, hU₀t, hbij⟩ :=
    exists_mem_nhds_setOf_iterate_eq_transcritical hφd hfix hdiff hA hPm hQ hnd
  -- A bound `R₀` and a separation `d` of the finite set `Z`, and the tolerances `ε` and `κ`.
  have hZfin : Z.Finite := hZ ▸ (finite_range _).insert 0
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ w ∈ Z, ‖w‖ ≤ R₀ :=
    (hZfin.image norm).bddAbove.imp fun _ hR w hw ↦ hR (mem_image_of_mem _ hw)
  obtain ⟨d, hd, hsep⟩ := hZfin.exists_pos_forall_eq_of_dist_lt (injOn_id Z)
  obtain ⟨ε, hε, κ, hκ0, hεd⟩ : ∃ ε > 0, ∃ κ > 0, ε + κ + ‖P‖ * ε < d := by
    refine ⟨d / (4 * (‖P‖ + 1)), by positivity, d / 4, by positivity, ?_⟩
    have : (‖P‖ + 1) * (d / (4 * (‖P‖ + 1))) = d / 4 := by field_simp
    linarith
  have hR₀ε : 0 ≤ R₀ + ε := add_nonneg ((norm_nonneg _).trans (hR₀ 0 (hZ ▸ mem_insert _ _))) hε.le
  obtain ⟨r₁, hr₁, hφr⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_norm_apply_sub_le hφd hfix (η := κ / (1 + R₀ + ε)) (div_pos hκ0 (by linarith)))
  obtain ⟨r₂, hr₂, hfixr⟩ := Metric.eventually_nhds_iff.1 hfix
  obtain ⟨r₃, hr₃, hbijr⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hbij ε hε))
  obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := Metric.mem_nhds_iff.1 hU₀
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ ⟨hρ, hρρ₀⟩
  have hρU : ball x₀ ρ ⊆ U₀ := (ball_subset_ball hρρ₀.le).trans hρ₀U
  set C := (‖P‖ + 1) * (R₀ + ε + 1) + κ + 1
  have hCR : R₀ + ε + 1 ≤ C := by nlinarith [norm_nonneg P]
  have hC : 1 ≤ C := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (min r₁ r₂) (min r₃ ρ) / C by positivity)]
    with δ ⟨hδ, hδC⟩
  rw [lt_div_iff₀ (by linarith), lt_min_iff, lt_min_iff, lt_min_iff] at hδC
  obtain ⟨⟨hδr₁, hδr₂⟩, hδr₃, hδρ⟩ := hδC
  have hδ1 : δ ≤ δ * C := le_mul_of_one_le_right hδ.le hC
  have key (s : ℝ) (hs : |s - t| ≤ δ) (hst : s ≠ t) := by
    have hsC : |s - t| * C ≤ δ * C := mul_le_mul_of_nonneg_right hs (by linarith)
    exact exists_setOf_eq_insert_range hst (hbijr (by rw [Real.dist_eq]; linarith) hst) hφr hsep
      hεd hZ hw₀ (by omega) hR₀ hR₀ε hκ0 hρU (lt_min (by linarith) (by linarith))
      (iterate_fixed (hfixr (by rw [Real.dist_eq]; linarith)) m)
  -- Every fixed point of `(φ s)^[m]` in the ball lies within `δ (R₀ + ε)` of `x₀`.
  have hbd (s : ℝ) (hs : |s - t| ≤ δ) (x : E) (hx : x ∈ ball x₀ ρ) (hfx : (φ s)^[m] x = x) :
      ‖x - x₀‖ ≤ δ * (R₀ + ε) := by
    rcases eq_or_ne s t with rfl | hst
    · rw [mem_singleton_iff.1 (hU₀t ▸ ⟨hρU hx, hfx⟩ : x ∈ ({x₀} : Set E)), sub_self, norm_zero]
      positivity
    · obtain ⟨q, -, -, h⟩ := key s hs hst
      exact (h x hx hfx).1.trans (mul_le_mul_of_nonneg_right hs hR₀ε)
  have hδR : δ * (R₀ + ε) ≤ δ * C := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  obtain ⟨Ψ, q₀, q₁, hΨ, hΨt⟩ := exists_isTranscritical_of_forall_norm_le hφ hδ hm (by linarith)
    (hfixr (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; linarith))
    (hfixr (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith))
    hbd fun s hs ↦ (key s hs.le (by rintro rfl; rw [sub_self, abs_zero] at hs; exact hδ.ne hs)).imp
      fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨Ψ, q₀, q₁, hΨ, hΨt, fun s hs hst x hx hfx ↦ ((key s hs hst).choose_spec.2.2 x hx hfx).2⟩

end TauCeti
