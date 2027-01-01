/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Isolated singularities of harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 2`. A single point is
invisible to the maximum principle there, and so is an isolated singularity of a bounded harmonic
function. In dimension at least three, subfundamental growth also suffices for removability:
`‖x - a‖ ^ (n - 2) * u x → 0` on a punctured neighbourhood
(`TauCeti.exists_harmonicOnNhd_eqOn_of_tendsto`).

* **The maximum principle with an exceptional point.** Let `U` be a bounded open set, `a` a point
  of `E`, `u` subharmonic and `w` superharmonic on `U \ {a}`, both continuous on
  `closure U \ {a}`. If `u - w` is bounded above on `closure U` near `a` and `u ≤ w` on
  `frontier U` away from `a`, then `u ≤ w` on `closure U \ {a}`
  (`TauCeti.SubharmonicOn.le_of_le_frontier_of_isBoundedUnder`). The point `a`
  may lie in `U` or on its frontier: no boundary condition is imposed at `a`.
* **Removable singularities.** A harmonic function on a punctured neighbourhood of `a` that is
  bounded near `a` has a limit at `a`, and extends to a harmonic function on the whole
  neighbourhood (`TauCeti.harmonicOnNhd_update_limUnder_of_isBoundedUnder`,
  `TauCeti.tendsto_limUnder_of_harmonicAt_of_isBoundedUnder`). It suffices that `u` is bounded on
  the punctured neighbourhood (`TauCeti.harmonicOnNhd_update_limUnder_of_bddAbove`), and a
  function harmonic on a punctured neighbourhood of `a` is harmonic at `a` exactly when it is
  continuous there (`TauCeti.harmonicOnNhd_sdiff_singleton_and_continuousAt_iff`). A harmonic
  function on a punctured neighbourhood of `a` with a limit at `a` extends harmonically by that
  limit (`TauCeti.harmonicOnNhd_update_of_tendsto`).
* **Removable points of continuous subharmonic functions.** A function continuous on an open set
  `U` and subharmonic on `U \ {a}` is subharmonic on `U`
  (`TauCeti.SubharmonicOn.of_sdiff_singleton`): by the maximum principle with an exceptional point
  it lies below its harmonic majorants on small balls, including those about `a`.

These fail in dimension one. On `(-1, 1) \ {0}` the function `1 - |x|` is harmonic, vanishes at
`±1` and is positive; it is continuous on `(-1, 1)` but not subharmonic there. The function equal
to `0` on `(-1, 0)` and to `1` on `(0, 1)` is harmonic and bounded, with no limit at `0`. In
potential-theoretic terms, points are polar in dimension `n ≥ 2`; this is why an isolated point of
the boundary of a domain is an irregular point for the Dirichlet problem.

## The argument

Let `Φ` be the radial harmonic function with a pole at `a`, `‖x - a‖ ^ (2 - n)` for `n ≥ 3` and
`-log ‖x - a‖` for `n = 2`, which tends to `+∞` at `a`, and let `closure U ⊆ closedBall a R`. On
the annulus `U \ closedBall a δ`, the comparison principle between subharmonic and superharmonic
functions (`TauCeti.SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg`) puts `u` below
`w + ε (Φ - Φ_R)`, where `Φ_R` is the value of `Φ` at radius `R`, for every `ε > 0` once `δ` is
small, since `u - w` is bounded above near `a`. Letting `ε → 0` gives `u ≤ w`. For the removable
singularity, compare `u` from both sides with the Poisson integral of its values on a small sphere
about `a` (`TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`).

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137,
  Chapter 2, Theorem 2.3 and Exercise 2(a) (bounded and subfundamental isolated singularities).
-/

public section

namespace TauCeti

open InnerProductSpace Metric Set Filter Topology Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u w : E → ℝ} {U s : Set E} {a : E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- In dimension at least two there is a radial function with a pole at `a`: `ψ ‖x - a‖` is
harmonic away from `a`, the profile `ψ` is antitone on `(0, ∞)`, and `ψ t → +∞` as `t → 0⁺`. -/
private theorem exists_harmonicOnNhd_comp_norm_sub (hE : 2 ≤ Module.finrank ℝ E) (a : E) :
    ∃ ψ : ℝ → ℝ, AntitoneOn ψ (Ioi 0) ∧ Tendsto ψ (𝓝[>] 0) atTop ∧
      HarmonicOnNhd (fun x ↦ ψ ‖x - a‖) {a}ᶜ := by
  rcases hE.eq_or_lt with hE2 | hE3
  · -- In dimension two, `-log ‖x - a‖`.
    exact ⟨fun t ↦ -Real.log t, fun s hs t _ hst ↦ neg_le_neg (Real.log_le_log hs hst),
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero,
      (harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE2.symm a).neg⟩
  · -- In dimension `n ≥ 3`, `‖x - a‖ ^ (2 - n)`.
    have hp : (2 - Module.finrank ℝ E : ℝ) < 0 := by
      have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE3
      linarith
    exact ⟨fun t ↦ t ^ (2 - Module.finrank ℝ E : ℝ),
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hp.le, tendsto_rpow_neg_nhdsGT_zero hp,
      harmonicOnNhd_norm_sub_rpow_two_sub_finrank a⟩

/-- The comparison step on an annulus: with `ψ ‖x - a‖` the pole of
`exists_harmonicOnNhd_comp_norm_sub` and `closure U ⊆ closedBall a R`, let `u` be subharmonic
and `w` superharmonic on `U \ {a}`, with `u ≤ w` on `frontier U` away from `a` and `u - w ≤ M`
on `closure U` near `a`. Then `u ≤ w + ε (ψ ‖x - a‖ - ψ R)` for every `ε > 0`. -/
private theorem le_add_mul_sub_of_le_frontier {ψ : ℝ → ℝ} {R M δ₀ ε : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hu : SubharmonicOn u (U \ {a}))
    (huc : ContinuousOn u (closure U \ {a})) (hw : SubharmonicOn (-w) (U \ {a}))
    (hwc : ContinuousOn w (closure U \ {a})) (hψa : AntitoneOn ψ (Ioi 0))
    (hψt : Tendsto ψ (𝓝[>] 0) atTop) (hψh : HarmonicOnNhd (fun x ↦ ψ ‖x - a‖) {a}ᶜ)
    (hR : closure U ⊆ closedBall a R) (hδ₀ : 0 < δ₀)
    (hM : ∀ y ∈ closure U, y ≠ a → dist y a < δ₀ → u y - w y ≤ M)
    (hle : ∀ y ∈ frontier U, y ≠ a → u y ≤ w y)
    (hε : 0 < ε) {x : E} (hxU : x ∈ closure U) (hxa : x ≠ a) :
    u x ≤ w x + ε * (ψ ‖x - a‖ - ψ R) := by
  have : Nontrivial E := ⟨⟨x, a, hxa⟩⟩
  -- `ψ` exceeds `ψ R + M / ε` near `0`; choose a radius `δ` below `δ₀` and `‖x - a‖` there.
  have hxa' : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
  obtain ⟨δ, hδψ, hδ⟩ := ((hψt.eventually (eventually_ge_atTop (ψ R + M / ε))).and
    (Ioo_mem_nhdsGT (lt_min hδ₀ hxa'))).exists
  have hδ0 : 0 < δ := hδ.1
  -- The profile at the radius of a point of `closure U` is at least `ψ R`.
  have hψR : ∀ y ∈ closure U, y ≠ a → ψ R ≤ ψ ‖y - a‖ := fun y hy hya ↦ by
    have hy0 : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
    have hyR : ‖y - a‖ ≤ R := by simpa [dist_eq_norm] using hR hy
    exact hψa (mem_Ioi.2 hy0) (mem_Ioi.2 (hy0.trans_le hyR)) hyR
  set V := U \ closedBall a δ
  have hVa : closure V ⊆ closure U \ {a} := fun y hy ↦ by
    have hy' := closure_inter_subset_inter_closure U (closedBall a δ)ᶜ hy
    rw [closure_compl, interior_closedBall' a δ] at hy'
    exact ⟨hy'.1, fun h ↦ hy'.2 (h ▸ mem_ball_self hδ0)⟩
  set g : E → ℝ := ε • ((fun y ↦ ψ ‖y - a‖) - fun _ ↦ ψ R)
  have hg : HarmonicOnNhd g {a}ᶜ := (hψh.sub (harmonicOnNhd_const _)).const_smul
  have hgV : closure V ⊆ {a}ᶜ := fun y hy ↦ (hVa hy).2
  -- On `frontier V`, either `y ∈ frontier U` where `u ≤ w` and `0 ≤ g`, or `‖y - a‖ = δ` where
  -- `u - w ≤ M ≤ g`.
  have hfr : ∀ y ∈ frontier V, u y ≤ (w + g) y := by
    intro y hy
    simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rcases frontier_inter_subset U (closedBall a δ)ᶜ hy with ⟨hyU, hyδ⟩ | ⟨-, hyδ⟩
    · rw [closure_compl, interior_closedBall' a δ] at hyδ
      have hya : y ≠ a := fun h ↦ hyδ (h ▸ mem_ball_self hδ0)
      have := hle y hyU hya
      have := mul_nonneg hε.le (sub_nonneg.2 (hψR y (frontier_subset_closure hyU) hya))
      linarith
    · rw [frontier_compl, frontier_closedBall' a δ] at hyδ
      obtain ⟨hyU, hya⟩ := hVa (frontier_subset_closure hy)
      have := hM y hyU hya (by rw [mem_sphere.1 hyδ]; exact hδ.2.trans_le (min_le_left _ _))
      have : M ≤ ε * (ψ δ - ψ R) := by rw [← div_le_iff₀' hε]; linarith
      rw [mem_sphere_iff_norm.1 hyδ]
      linarith
  have hxV : x ∈ closure V := by
    have hxδ : x ∈ (closedBall a δ)ᶜ := fun h ↦ by
      linarith [hδ.2.trans_le (min_le_right _ _), mem_closedBall_iff_norm.1 h]
    have := isClosed_closedBall.isOpen_compl.inter_closure ⟨hxδ, hxU⟩
    rwa [← sdiff_eq_compl_inter] at this
  -- Compare `u` with the superharmonic `w + g` on `V`.
  have hVU : V ⊆ U \ {a} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_closedBall_self hδ0.le))
  have hVo : IsOpen V := hU.sdiff isClosed_closedBall
  have hwg : SubharmonicOn (-(w + g)) V :=
    neg_add' w g ▸ (hw.mono hVU).sub_harmonicOnNhd (hg.mono (subset_closure.trans hgV)) hVo
  have := (hu.mono hVU).le_of_le_frontier_of_subharmonicOn_neg hVo (hUb.subset sdiff_subset)
    (huc.mono hVa) hwg ((hwc.mono hVa).add (hg.continuousOn.mono hgV)) hfr x hxV
  simpa [g] using this

/-- **The maximum principle with an exceptional point.** In dimension at least two, let `U` be a
bounded open set and `a` a point, in `U`, on its frontier, or elsewhere. Let `u` be subharmonic and
`w` superharmonic (that is, `-w` is subharmonic) on `U \ {a}`, both continuous on
`closure U \ {a}`, with `u - w` bounded above on `closure U` near `a`. If `u ≤ w` at every point
of `frontier U` other than `a`, then `u ≤ w` on `closure U \ {a}`. No condition at `a` itself is
needed: in dimension at least two a single point does not affect the maximum principle. -/
theorem SubharmonicOn.le_of_le_frontier_of_isBoundedUnder (hE : 2 ≤ Module.finrank ℝ E)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hu : SubharmonicOn u (U \ {a}))
    (huc : ContinuousOn u (closure U \ {a})) (hw : SubharmonicOn (-w) (U \ {a}))
    (hwc : ContinuousOn w (closure U \ {a}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {a}] a) (u - w))
    (hle : ∀ x ∈ frontier U, x ≠ a → u x ≤ w x) : ∀ x ∈ closure U \ {a}, u x ≤ w x := by
  rintro x ⟨hxU, hxa⟩
  obtain ⟨ψ, hψa, hψt, hψh⟩ := exists_harmonicOnNhd_comp_norm_sub hE a
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall a).1 hUb.closure
  obtain ⟨M, hM⟩ := hb
  obtain ⟨δ₀, hδ₀, hM⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_map.1 hM)
  -- For every `ε > 0`, `u x ≤ w x + ε (ψ ‖x - a‖ - ψ R)`; let `ε → 0`.
  have hlim : Tendsto (fun ε : ℝ ↦ w x + ε * (ψ ‖x - a‖ - ψ R)) (𝓝[>] 0) (𝓝 (w x)) := by
    have hc : Continuous fun ε : ℝ ↦ w x + ε * (ψ ‖x - a‖ - ψ R) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦
    le_add_mul_sub_of_le_frontier hU hUb hu huc hw hwc hψa hψt hψh hR hδ₀
      (fun y hyU hya hy ↦ hM ⟨mem_ball.2 hy, hyU, hya⟩) hle (mem_Ioi.1 hε) hxU hxa)

/-- **A point is removable for continuous subharmonic functions.** In dimension at least two, a
function subharmonic on `U \ {a}`, for an open set `U`, and continuous at `a` within `U` is
subharmonic on `U`. -/
theorem SubharmonicOn.of_sdiff_singleton (hE : 2 ≤ Module.finrank ℝ E) (hU : IsOpen U)
    (hu : SubharmonicOn u (U \ {a})) (ha : ContinuousWithinAt u U a) : SubharmonicOn u U := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have huc : ContinuousOn u U := fun x hx ↦ by
    rcases eq_or_ne x a with rfl | hxa
    · exact ha
    · exact (hu.continuousOn.continuousAt
        ((hU.sdiff isClosed_singleton).mem_nhds ⟨hx, hxa⟩)).continuousWithinAt
  refine subharmonicOn_of_frequently_forall_le huc hU fun x hx ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr k hk hkc hle
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  have hcl : closure (ball x r) = closedBall x r := closure_ball x hr.1.ne'
  have hxb : x ∈ closedBall x r := mem_closedBall_self hr.1.le
  -- The comparison principle with the exceptional point `a` gives `u ≤ k` on the ball off `a`.
  have hoff : ∀ y ∈ closedBall x r \ {a}, u y ≤ k y := by
    rw [← hcl]
    refine (hu.mono (sdiff_subset_sdiff_left
      (ball_subset_closedBall.trans hrU))).le_of_le_frontier_of_isBoundedUnder hE isOpen_ball
      isBounded_ball ?_ (hk.neg.subharmonicOn.mono sdiff_subset) ?_ ?_ ?_ <;>
      simp only [hcl, frontier_ball x hr.1.ne']
    · exact huc.mono (sdiff_subset.trans hrU)
    · exact hkc.mono sdiff_subset
    · by_cases hab : a ∈ closedBall x r
      · exact (((huc.mono hrU).sub hkc a hab).mono sdiff_subset).tendsto.isBoundedUnder_le
      · rw [sdiff_singleton_eq_self hab, notMem_closure_iff_nhdsWithin_eq_bot.1
          (by rwa [isClosed_closedBall.closure_eq])]
        exact isBoundedUnder_of_eventually_le (a := 0) (by simp)
    · exact fun y hy _ ↦ hle y hy
  -- If the centre is `a` itself, let the inequality pass to the limit there.
  rcases eq_or_ne x a with rfl | hxa
  · have hball : closedBall x r ∈ 𝓝 x := closedBall_mem_nhds x hr.1
    exact le_of_tendsto_of_tendsto
      ((huc.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)
      ((hkc.continuousAt hball).tendsto.mono_left nhdsWithin_le_nhds)
      (show ∀ᶠ y in 𝓝[≠] x, u y ≤ k y by
        filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with y hy hyx
        exact hoff y ⟨hy, hyx⟩)
  · exact hoff x ⟨hxb, hxa⟩

/-- The comparison principle with an exceptional point under subfundamental growth: if,
for every `ε > 0`, `‖x - a‖ ^ (dim E - 2) * (u x - w x) ≤ ε` eventually within
`closure U \ {a}` at `a`,
boundary comparison away from `a` implies comparison throughout the punctured closure.
Here the dimension is at least two, `u` is subharmonic, and `w` is superharmonic. -/
theorem SubharmonicOn.le_of_le_frontier_of_eventually_le (hE : 2 ≤ Module.finrank ℝ E)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hu : SubharmonicOn u (U \ {a}))
    (huc : ContinuousOn u (closure U \ {a})) (hw : SubharmonicOn (-w) (U \ {a}))
    (hwc : ContinuousOn w (closure U \ {a}))
    (ht : ∀ ε > 0, ∀ᶠ x in 𝓝[closure U \ {a}] a,
      ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) * (u x - w x) ≤ ε)
    (hle : ∀ x ∈ frontier U, x ≠ a → u x ≤ w x) :
    ∀ x ∈ closure U \ {a}, u x ≤ w x := by
  intro x hx
  have hε (ε : ℝ) (hε : 0 < ε) : u x ≤ w x + ε * ‖x - a‖ ^ (2 - Module.finrank ℝ E : ℝ) := by
    let g : E → ℝ := ε • (fun y ↦ ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ))
    have hg : HarmonicOnNhd g {a}ᶜ := (harmonicOnNhd_norm_sub_rpow_two_sub_finrank a).const_smul
    -- Subtracting a positive multiple of the pole makes the difference bounded above.
    have hb : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {a}] a) (u - (w + g)) := by
      refine isBoundedUnder_of_eventually_le (a := 0) ?_
      filter_upwards [ht ε hε, self_mem_nhdsWithin] with y hy hya
      have hr : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya.2)
      have hc : ‖y - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) *
          ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ) = 1 := by
        rw [← Real.rpow_add hr, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      have hbound : u y - w y ≤ ε * ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ) :=
        (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr _)).1 (by
          calc _ ≤ ε := hy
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

omit [MeasurableSpace E] [BorelSpace E] in
/-- The common Poisson construction for removability: a two-sided comparison condition,
stable under subtraction of a continuous function, identifies the punctured-ball solution. -/
private theorem exists_harmonicOnNhd_ball_eqOn_sdiff_of_comparison
    {p : (E → ℝ) → Prop} (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a}))
    (hp : ∀ P : E → ℝ, ContinuousAt P a → p (u - P) ∧ p (P - u))
    (hle : ∀ {r : ℝ} {v : E → ℝ}, 0 < r → HarmonicOnNhd v (ball a r \ {a}) →
      ContinuousOn v (closedBall a r \ {a}) → p v → EqOn v 0 (sphere a r) →
      ∀ x ∈ ball a r \ {a}, v x ≤ 0) :
    ∃ r > 0, ∃ P, HarmonicOnNhd P (ball a r) ∧ EqOn u P (ball a r \ {a}) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, zero_lt_one, fun _ ↦ u a, harmonicOnNhd_const _,
      fun x _ ↦ congrArg u (Subsingleton.elim x a)⟩
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  have hcl : closedBall a r \ {a} ⊆ s \ {a} := sdiff_subset_sdiff_left hrs
  have hsph : sphere a r ⊆ closedBall a r \ {a} := fun y hy ↦
    ⟨sphere_subset_closedBall hy, ne_of_mem_sphere hy hr.ne'⟩
  obtain ⟨P, hP, hPc, hPu⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (hu.continuousOn.mono (hsph.trans hcl))
  have hball : ball a r \ {a} ⊆ s \ {a} :=
    (sdiff_subset_sdiff_left ball_subset_closedBall).trans hcl
  obtain ⟨huP, hPu'⟩ := hp P (hP a (mem_ball_self hr)).1.continuousAt
  have hle' := hle hr ((hu.mono hball).sub (hP.mono sdiff_subset))
    ((hu.continuousOn.mono hcl).sub (hPc.mono sdiff_subset)) huP
    (fun x hx ↦ sub_eq_zero.2 (hPu hx).symm)
  have hge' := hle hr ((hP.mono sdiff_subset).sub (hu.mono hball))
    ((hPc.mono sdiff_subset).sub (hu.continuousOn.mono hcl)) hPu'
    (fun x hx ↦ sub_eq_zero.2 (hPu hx))
  exact ⟨r, hr, P, hP, fun x hx ↦ le_antisymm (sub_nonpos.1 (hle' x hx))
    (sub_nonpos.1 (hge' x hx))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- A harmonic function on a punctured neighbourhood of `a`, bounded near `a`, agrees on a punctured
ball about `a` with a function harmonic on the whole ball: the Poisson integral of its values on
the boundary sphere. -/
private theorem exists_harmonicOnNhd_ball_eqOn_sdiff (hE : 2 ≤ Module.finrank ℝ E)
    (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) fun x ↦ |u x|) :
    ∃ r > 0, ∃ P, HarmonicOnNhd P (ball a r) ∧ EqOn u P (ball a r \ {a}) := by
  borelize E
  refine exists_harmonicOnNhd_ball_eqOn_sdiff_of_comparison
    (p := fun v ↦ IsBoundedUnder (· ≤ ·) (𝓝[≠] a) v) hs hu ?_ ?_
  · intro P hP
    have hPa := hP.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    constructor
    · simpa only [sub_eq_add_neg, Pi.neg_def] using
        isBoundedUnder_le_add (isBoundedUnder_le_abs.1 hb).1
          (isBoundedUnder_le_neg.2 hPa.isBoundedUnder_ge)
    · simpa only [sub_eq_add_neg, Pi.neg_def] using
        isBoundedUnder_le_add hPa.isBoundedUnder_le
          (isBoundedUnder_le_neg.2 (isBoundedUnder_le_abs.1 hb).2)
  · intro r v hr hv hvc hvb hv0 x hx
    have hclb : closure (ball a r) \ {a} ⊆ closedBall a r \ {a} := by
      rw [closure_ball a hr.ne']
    have hfr : frontier (ball a r) = sphere a r := frontier_ball a hr.ne'
    have hwithin : 𝓝[closure (ball a r) \ {a}] a ≤ 𝓝[≠] a :=
      nhdsWithin_mono a fun _ hy ↦ hy.2
    exact hv.subharmonicOn.le_of_le_frontier_of_isBoundedUnder (w := 0) hE
      isOpen_ball isBounded_ball
      (hvc.mono hclb) (harmonicOnNhd_const (0 : ℝ)).neg.subharmonicOn
      continuousOn_const
      (by simpa only [sub_zero] using hvb.mono hwithin)
      (fun y hy _ ↦ (hv0 (hfr ▸ hy)).le) x ⟨subset_closure hx.1, hx.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Removable singularity theorem for harmonic functions.** In dimension at least two, let `s`
be a neighbourhood of `a` and let `u` be harmonic on `s \ {a}` and bounded near `a`. Then `u`
redefined to be `limUnder (𝓝[≠] a) u` at `a` is harmonic on `s`. -/
theorem harmonicOnNhd_update_limUnder_of_isBoundedUnder [DecidableEq E]
    (hE : 2 ≤ Module.finrank ℝ E) (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) fun x ↦ |u x|) :
    HarmonicOnNhd (update u a (limUnder (𝓝[≠] a) u)) s := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨r, hr, P, hP, heq⟩ := exists_harmonicOnNhd_ball_eqOn_sdiff hE hs hu hb
  have hPa : ContinuousAt P a := (hP a (mem_ball_self hr)).1.continuousAt
  -- So `u → P a` at `a`, and the updated function agrees with `P` near `a`.
  have hlim : limUnder (𝓝[≠] a) u = P a :=
    (hPa.tendsto.mono_left nhdsWithin_le_nhds |>.congr' (mem_nhdsWithin.2
      ⟨ball a r, isOpen_ball, mem_ball_self hr, fun x hx ↦ (heq ⟨hx.1, hx.2⟩).symm⟩)).limUnder_eq
  intro x hxs
  rcases eq_or_ne x a with rfl | hxa
  · refine (harmonicAt_congr_nhds ?_).2 (hP x (mem_ball_self hr))
    filter_upwards [ball_mem_nhds x hr] with y hy
    rcases eq_or_ne y x with rfl | hyx
    · simp [hlim]
    · rw [update_of_ne hyx]
      exact heq ⟨hy, hyx⟩
  · refine (harmonicAt_congr_nhds ?_).2 (hu x ⟨hxs, hxa⟩)
    filter_upwards [eventually_ne_nhds hxa] with y hy
    exact update_of_ne hy _ _

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Removable singularity theorem for harmonic functions.** In dimension at least two, a
function harmonic on a punctured neighbourhood of `a` and bounded near `a` has a limit at `a`. -/
theorem tendsto_limUnder_of_harmonicAt_of_isBoundedUnder (hE : 2 ≤ Module.finrank ℝ E)
    (hu : ∀ᶠ x in 𝓝[≠] a, HarmonicAt u x)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) fun x ↦ |u x|) :
    Tendsto u (𝓝[≠] a) (𝓝 (limUnder (𝓝[≠] a) u)) := by
  classical
  rw [eventually_nhdsWithin_iff] at hu
  have H := harmonicOnNhd_update_limUnder_of_isBoundedUnder hE hu (fun x hx ↦ hx.1 hx.2) hb
  exact continuousAt_update_same.1 (H a (mem_of_mem_nhds hu)).1.continuousAt

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Singularities with a limit are removable.** In dimension at least two, a function harmonic
on `s \ {a}`, for a neighbourhood `s` of `a`, that tends to `b` at `a` is harmonic on `s` once its
value at `a` is set to `b`. -/
theorem harmonicOnNhd_update_of_tendsto [DecidableEq E] (hE : 2 ≤ Module.finrank ℝ E) {b : ℝ}
    (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a})) (hb : Tendsto u (𝓝[≠] a) (𝓝 b)) :
    HarmonicOnNhd (update u a b) s := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simpa only [hb.limUnder_eq] using
    harmonicOnNhd_update_limUnder_of_isBoundedUnder hE hs hu hb.abs.isBoundedUnder_le

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Removable singularity theorem for harmonic functions.** In dimension at least two, let `s`
be a neighbourhood of `a` and let `u` be harmonic and bounded on `s \ {a}`. Then `u` redefined to
be `limUnder (𝓝[≠] a) u` at `a` is harmonic on `s`. -/
theorem harmonicOnNhd_update_limUnder_of_bddAbove [DecidableEq E] (hE : 2 ≤ Module.finrank ℝ E)
    (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a}))
    (hb : BddAbove ((fun x ↦ |u x|) '' (s \ {a}))) :
    HarmonicOnNhd (update u a (limUnder (𝓝[≠] a) u)) s :=
  harmonicOnNhd_update_limUnder_of_isBoundedUnder hE hs hu
    (hb.isBoundedUnder (sdiff_mem_nhdsWithin_compl hs {a}))

omit [MeasurableSpace E] [BorelSpace E] in
/-- In dimension at least two, a function harmonic on a punctured neighbourhood `s \ {a}` of `a`
is harmonic on `s` exactly when it is continuous at `a`. -/
theorem harmonicOnNhd_sdiff_singleton_and_continuousAt_iff (hE : 2 ≤ Module.finrank ℝ E)
    (hs : s ∈ 𝓝 a) : HarmonicOnNhd u (s \ {a}) ∧ ContinuousAt u a ↔ HarmonicOnNhd u s := by
  classical
  refine ⟨fun ⟨hu, hc⟩ ↦ ?_, fun hu ↦
    ⟨hu.mono sdiff_subset, (hu a (mem_of_mem_nhds hs)).1.continuousAt⟩⟩
  simpa using harmonicOnNhd_update_of_tendsto hE hs hu (hc.tendsto.mono_left nhdsWithin_le_nhds)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A harmonic function with subfundamental growth agrees with its harmonic Poisson extension
on a sufficiently small punctured ball. -/
private theorem exists_harmonicOnNhd_ball_eqOn_of_tendsto (hE : 3 ≤ Module.finrank ℝ E)
    (hs : s ∈ 𝓝 a) (hu : HarmonicOnNhd u (s \ {a}))
    (ht : Tendsto (fun x ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) * u x)
      (𝓝[≠] a) (𝓝 0)) :
    ∃ r > 0, ∃ P, HarmonicOnNhd P (ball a r) ∧ EqOn u P (ball a r \ {a}) := by
  borelize E
  have hp : (0 : ℝ) < Module.finrank ℝ E - 2 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
    linarith
  have hweight : Tendsto (fun x : E ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ))
      (𝓝[≠] a) (𝓝 0) := by
    have hc : Continuous (fun x : E ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ)) := by
      fun_prop
    simpa [Real.zero_rpow hp.ne'] using
      (hc.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  refine exists_harmonicOnNhd_ball_eqOn_sdiff_of_comparison
    (p := fun v ↦ Tendsto (fun x ↦ ‖x - a‖ ^ (Module.finrank ℝ E - 2 : ℝ) * v x)
      (𝓝[≠] a) (𝓝 0)) hs hu ?_ ?_
  · intro P hP
    have hPt := hweight.mul (hP.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ)))
    rw [zero_mul] at hPt
    constructor
    · simpa only [Pi.sub_apply, mul_sub, sub_zero] using ht.sub hPt
    · simpa only [Pi.sub_apply, mul_sub, sub_zero] using hPt.sub ht
  · intro r v hr hv hvc hvt hv0 x hx
    have hclb : closure (ball a r) \ {a} ⊆ closedBall a r \ {a} := by
      rw [closure_ball a hr.ne']
    have hfr : frontier (ball a r) = sphere a r := frontier_ball a hr.ne'
    have hwithin : 𝓝[closure (ball a r) \ {a}] a ≤ 𝓝[≠] a :=
      nhdsWithin_mono a fun _ hy ↦ hy.2
    exact hv.subharmonicOn.le_of_le_frontier_of_eventually_le (w := 0) (by omega)
      isOpen_ball isBounded_ball
      (hvc.mono hclb) (harmonicOnNhd_const (0 : ℝ)).neg.subharmonicOn continuousOn_const
      (by
        intro ε hε
        simpa only [Pi.zero_apply, sub_zero] using
          (hvt.mono_left hwithin).eventually (ge_mem_nhds hε))
      (fun y hy _ ↦ (hv0 (hfr ▸ hy)).le) x ⟨subset_closure hx.1, hx.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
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
  have hb : Tendsto u (𝓝[≠] a) (𝓝 (P a)) :=
    ((hP a (mem_ball_self hr)).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (mem_nhdsWithin.2
        ⟨ball a r, isOpen_ball, mem_ball_self hr, fun x hx ↦ (heq ⟨hx.1, hx.2⟩).symm⟩)
  exact ⟨update u a (P a), harmonicOnNhd_update_of_tendsto (by omega) hs hu hb,
    fun x hx ↦ update_of_ne hx.2 _ _⟩

end TauCeti
