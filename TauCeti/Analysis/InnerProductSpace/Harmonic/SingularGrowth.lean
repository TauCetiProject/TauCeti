/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Removable singularities with subfundamental growth

In a finite-dimensional real inner product space of dimension `n ≥ 3`, an isolated singularity
of a harmonic function is removable if `‖x - a‖ ^ (n - 2) * u x` tends to zero at `a`.
This includes unbounded growth estimates, rather than requiring boundedness in advance.

The comparison principle `TauCeti.SubharmonicOn.le_of_le_frontier_of_tendsto` allows a
subharmonic function and a superharmonic function to differ by `o(‖x - a‖ ^ (2 - n))` at an
exceptional point. Comparing with the Poisson solution on a small ball gives
`TauCeti.exists_harmonicOnNhd_eqOn_of_tendsto`, the removable singularity theorem at this
sharp growth threshold. The value of the original function at the singularity is irrelevant.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137,
  Chapter 2, Exercise 2(a), and the proof of Theorem 2.3.
-/

public section

namespace TauCeti

open InnerProductSpace Metric Set Filter Topology Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u w : E → ℝ} {U s : Set E} {a : E}

/-- The comparison principle with an exceptional point under subfundamental growth: if
`‖x - a‖ ^ (dim E - 2) * (u x - w x)` tends to zero within `closure U \ {a}` at `a`,
boundary comparison away from `a` implies comparison throughout the punctured closure.
Here the dimension is at least two, `u` is subharmonic, and `w` is superharmonic. -/
theorem SubharmonicOn.le_of_le_frontier_of_tendsto [MeasurableSpace E] [BorelSpace E]
    (hE : 2 ≤ Module.finrank ℝ E)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hu : SubharmonicOn u (U \ {a}))
    (huc : ContinuousOn u (closure U \ {a})) (hw : SubharmonicOn (-w) (U \ {a}))
    (hwc : ContinuousOn w (closure U \ {a}))
    (ht : Tendsto (fun x ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) * (u x - w x))
      (𝓝[closure U \ {a}] a) (𝓝 0))
    (hle : ∀ x ∈ frontier U, x ≠ a → u x ≤ w x) :
    ∀ x ∈ closure U \ {a}, u x ≤ w x := by
  intro x hx
  have hε (ε : ℝ) (hε : 0 < ε) : u x ≤ w x + ε * ‖x - a‖ ^ (2 - Module.finrank ℝ E : ℝ) := by
    let g : E → ℝ := ε • (fun y ↦ ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ))
    have hg : HarmonicOnNhd g {a}ᶜ := (harmonicOnNhd_norm_sub_rpow_two_sub_finrank a).const_smul
    -- Subtracting a positive multiple of the pole makes the difference bounded above.
    have hb : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {a}] a) (u - (w + g)) := by
      refine isBoundedUnder_of_eventually_le (a := 0) ?_
      filter_upwards [ht.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with y hy hya
      have hr : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya.2)
      have hc : ‖y - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) *
          ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ) = 1 := by
        rw [← Real.rpow_add hr, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      have hbound : u y - w y ≤ ε * ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ) :=
        (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr _)).1 (by
          calc _ ≤ ε := hy.le
            _ = _ := by rw [mul_left_comm, hc, mul_one])
      simpa only [Pi.sub_apply, Pi.add_apply, g, Pi.smul_apply, smul_eq_mul] using
        (sub_nonpos.2 (by linarith : u y ≤ w y + ε * ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ)))
    have hwg : SubharmonicOn (-(w + g)) (U \ {a}) := by
      rw [neg_add']
      exact hw.sub_harmonicOnNhd (hg.mono fun _ hy ↦ hy.2) (hU.sdiff isClosed_singleton)
    exact hu.le_of_le_frontier_of_isBoundedUnder hE hU hUb huc hwg
      (hwc.add (hg.continuousOn.mono fun _ hy ↦ hy.2))
      hb
      (fun y hy hya ↦ (hle y hy hya).trans (le_add_of_nonneg_right (by
        exact mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg _) _)))) x hx
  -- Let the multiple of the pole tend to zero at the fixed point `x ≠ a`.
  have hlim : Tendsto (fun ε : ℝ ↦ w x + ε * ‖x - a‖ ^ (2 - Module.finrank ℝ E : ℝ))
      (𝓝[>] 0) (𝓝 (w x)) := by
    have hc : Continuous fun ε : ℝ ↦ w x + ε * ‖x - a‖ ^ (2 - Module.finrank ℝ E : ℝ) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε' ↦ hε ε hε')

/-- A harmonic function with subfundamental growth agrees with its harmonic Poisson extension
on a sufficiently small punctured ball. -/
private theorem exists_harmonicOnNhd_ball_eqOn_of_tendsto (hE : 3 ≤ Module.finrank ℝ E)
    (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a}))
    (ht : Tendsto (fun x ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) * u x)
      (𝓝[≠] a) (𝓝 0)) :
    ∃ r > 0, ∃ P, HarmonicOnNhd P (ball a r) ∧ EqOn u P (ball a r \ {a}) := by
  borelize E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  have hcl : closedBall a r \ {a} ⊆ s \ {a} := sdiff_subset_sdiff_left hrs
  have hsph : sphere a r ⊆ closedBall a r \ {a} := fun y hy ↦
    ⟨sphere_subset_closedBall hy, ne_of_mem_sphere hy hr.ne'⟩
  obtain ⟨P, hP, hPc, hPu⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (hu.continuousOn.mono (hsph.trans hcl))
  have hp : (0 : ℝ) < Module.finrank ℝ E - 2 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
    linarith
  have hweight : Tendsto (fun x : E ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ))
      (𝓝[≠] a) (𝓝 0) := by
    have hc : Continuous (fun x : E ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ)) := by
      fun_prop
    simpa [Real.zero_rpow hp.ne'] using
      (hc.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have hPt := hweight.mul ((hP a (mem_ball_self hr)).1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ)))
  rw [zero_mul] at hPt
  have hdiff : Tendsto (fun x ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) * (u x - P x))
      (𝓝[≠] a) (𝓝 0) := by simpa only [mul_sub, sub_zero] using ht.sub hPt
  have hball : ball a r \ {a} ⊆ s \ {a} :=
    (sdiff_subset_sdiff_left ball_subset_closedBall).trans hcl
  have hclb : closure (ball a r) \ {a} ⊆ closedBall a r \ {a} := by rw [closure_ball a hr.ne']
  have hfr : frontier (ball a r) = sphere a r := frontier_ball a hr.ne'
  have hwithin : 𝓝[closure (ball a r) \ {a}] a ≤ 𝓝[≠] a :=
    nhdsWithin_mono a fun _ hy ↦ hy.2
  have hle := SubharmonicOn.le_of_le_frontier_of_tendsto (by omega) isOpen_ball isBounded_ball
    (hu.mono hball).subharmonicOn (hu.continuousOn.mono (hclb.trans hcl))
    (hP.neg.mono sdiff_subset).subharmonicOn (hPc.mono (hclb.trans sdiff_subset))
    (hdiff.mono_left hwithin)
    (fun x hx _ ↦ (hPu (hfr ▸ hx)).ge)
  have hge := SubharmonicOn.le_of_le_frontier_of_tendsto (by omega) isOpen_ball isBounded_ball
    (hP.mono sdiff_subset).subharmonicOn (hPc.mono (hclb.trans sdiff_subset))
    (hu.neg.mono hball).subharmonicOn (hu.continuousOn.mono (hclb.trans hcl))
    (by simpa only [mul_sub, neg_sub, mul_neg, neg_zero] using
      (hdiff.neg.mono_left hwithin))
    (fun x hx _ ↦ (hPu (hfr ▸ hx)).le)
  exact ⟨r, hr, P, hP, fun x hx ↦ le_antisymm (hle x ⟨subset_closure hx.1, hx.2⟩)
    (hge x ⟨subset_closure hx.1, hx.2⟩)⟩

/-- **Removable isolated singularities under subfundamental growth.** In dimension at least
three, if `u` is harmonic on a punctured neighbourhood `s \ {a}` and
`‖x - a‖ ^ (dim E - 2) * u x → 0` as `x → a`, `x ≠ a`, then it has a harmonic extension to `s`.
No condition is imposed on its original value at `a`. -/
theorem exists_harmonicOnNhd_eqOn_of_tendsto (hE : 3 ≤ Module.finrank ℝ E)
    (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a}))
    (ht : Tendsto (fun x ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) * u x)
      (𝓝[≠] a) (𝓝 0)) :
    ∃ v, HarmonicOnNhd v s ∧ EqOn v u (s \ {a}) := by
  classical
  obtain ⟨r, hr, P, hP, heq⟩ := exists_harmonicOnNhd_ball_eqOn_of_tendsto hE hs hu ht
  refine ⟨update u a (P a), fun x hxs ↦ ?_, fun x hx ↦ update_of_ne hx.2 _ _⟩
  rcases eq_or_ne x a with rfl | hxa
  · refine (harmonicAt_congr_nhds ?_).2 (hP x (mem_ball_self hr))
    filter_upwards [ball_mem_nhds x hr] with y hy
    rcases eq_or_ne y x with rfl | hya
    · simp
    · rw [update_of_ne hya]
      exact heq ⟨hy, hya⟩
  · refine (harmonicAt_congr_nhds ?_).2 (hu x ⟨hxs, hxa⟩)
    filter_upwards [eventually_ne_nhds hxa] with y hy
    exact update_of_ne hy _ _

end TauCeti
