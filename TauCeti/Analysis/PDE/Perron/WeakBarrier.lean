/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Perron.Regular
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.Harnack.Basic

/-!
# Weak barriers and Bouligand's lemma

A barrier at a boundary point `ξ` of an open set `Ω` (`TauCeti.IsBarrier`) is superharmonic on `Ω`,
continuous on `closure Ω`, zero at `ξ` and positive elsewhere on `closure Ω`. Continuity up to
the whole boundary is a strong demand. A **weak barrier** at `ξ` (`TauCeti.IsWeakBarrier`) is only
a positive superharmonic function on `Ω ∩ ball ξ R`, for some `R > 0`, tending to `0` as `x → ξ`
within `Ω`; nothing is asked of it at the other boundary points. Weak barriers are what explicit
constructions often deliver: in the plane, `-Re (1 / log ((z - ξ) / (z - q)))` is one at a point
`ξ` of a continuum in the complement of `Ω`, but its argument may jump across the continuum.

This file proves **Bouligand's lemma**: weak barriers suffice. At a point `ξ` with a weak barrier,
where the boundary datum `g` is continuous along `frontier Ω`, the Perron solution is eventually at
most `g ξ + ε` near `ξ` (`TauCeti.IsWeakBarrier.eventually_perronSolution_le`). Consequently, if
every boundary point of a bounded open set admits a weak barrier, every boundary point admits a
barrier (`TauCeti.exists_isBarrier_of_forall_isWeakBarrier`), and the Dirichlet problem is solvable
for continuous data
(`TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_isWeakBarrier`).

## The argument

Let `s` be a weak barrier on `Ω ∩ ball ξ R`, let `v` be a member of the Perron family of `g`, and
let `M` bound `|g|`. Choose `r < R` so small that `g < c = g ξ + ε / 2` at the boundary points in
`closedBall ξ r`. On `Ω ∩ ball ξ r` the comparison function is `c + 2 M (u + min 1 (s / t))`. At
the points of the sphere `sphere ξ r` inside `Ω` where `s ≥ t`, the term `min 1 (s / t) = 1`
dominates `v`; where `s < t`, the point is close to `frontier Ω`, and the harmonic function `u`,
whose boundary values on the sphere are a continuous cutoff equal to `1` there, takes over. The
cutoff is supported in the open set `{s < 2 t}` of the sphere, whose surface measure tends to `0`
with `t` because `s > 0`; by the mean-value property and Harnack's inequality, `u` is then small
on `ball ξ (r / 4)`. The comparison itself is a maximum principle with boundary conditions in
`limsup` form (`TauCeti.SubharmonicOn.le_of_forall_frontier_eventually_le`), proved from the
comparison principle on a superlevel set of `v - c - 2 M u - 2 M min 1 (s / t)` whose closure
stays inside the domain.

For the datum `x ↦ dist x ξ`, which is itself a member of its Perron family, the Perron solution
also lies above the datum, so it attains its boundary values at every point with a weak barrier.
If every boundary point has one, the Perron solution is continuous on `closure Ω`, and it is a
barrier at `ξ` (`InnerProductSpace.HarmonicOnNhd.isBarrier`).

## References

* G. Bouligand, *Sur le problème de Dirichlet*, Ann. Soc. Polon. Math. 4 (1926), 59–112.
* T. Ransford, *Potential Theory in the Complex Plane*, London Mathematical Society Student
  Texts 28, Cambridge University Press, 1995, Section 4.1 (barriers and Bouligand's lemma).
* D. H. Armitage, S. J. Gardiner, *Classical Potential Theory*, Springer, 2001, Section 6.6
  (barriers and regular boundary points).
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω U : Set E} {ξ : E} {s u w : E → ℝ}

/-- A **weak barrier** at `ξ` relative to `Ω`: for some `R > 0`, the function `s` is superharmonic
(`-s` is subharmonic) and positive on `Ω ∩ ball ξ R`, and `s x → 0` as `x → ξ` within `Ω`. No
continuity at the other boundary points of `Ω` is required. -/
structure IsWeakBarrier (Ω : Set E) (ξ : E) (s : E → ℝ) : Prop where
  /-- A weak barrier is superharmonic and positive on `Ω` near its point. -/
  exists_ball : ∃ R > 0, SubharmonicOn (-s) (Ω ∩ ball ξ R) ∧ ∀ x ∈ Ω ∩ ball ξ R, 0 < s x
  /-- A weak barrier tends to `0` at its point. -/
  tendsto : Tendsto s (𝓝[Ω] ξ) (𝓝 0)

/-- A weak barrier relative to `Ω` is a weak barrier relative to every subset of `Ω`. -/
theorem IsWeakBarrier.mono {Ω' : Set E} (hs : IsWeakBarrier Ω ξ s) (h : Ω' ⊆ Ω) :
    IsWeakBarrier Ω' ξ s := by
  obtain ⟨R, hR, hsub, hpos⟩ := hs.exists_ball
  exact ⟨⟨R, hR, hsub.mono (inter_subset_inter_left _ h), fun x hx ↦ hpos x ⟨h hx.1, hx.2⟩⟩,
    hs.tendsto.mono_left (nhdsWithin_mono ξ h)⟩

/-- The point of a weak barrier relative to an open set lies outside it. -/
theorem IsWeakBarrier.notMem (hΩ : IsOpen Ω) (hs : IsWeakBarrier Ω ξ s) : ξ ∉ Ω := by
  intro hξ
  obtain ⟨R, hR, hsub, hpos⟩ := hs.exists_ball
  have hV : Ω ∩ ball ξ R ∈ 𝓝 ξ := (hΩ.inter isOpen_ball).mem_nhds ⟨hξ, mem_ball_self hR⟩
  have hc : ContinuousAt s ξ := by
    simpa using (hsub.continuousOn.continuousAt hV).neg
  have h := hs.tendsto
  rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hξ)] at h
  have h0 : s ξ = 0 := tendsto_nhds_unique hc.tendsto h
  exact (hpos ξ ⟨hξ, mem_ball_self hR⟩).ne' h0

/-- A barrier at a point outside `Ω` is a weak barrier there. -/
theorem IsBarrier.isWeakBarrier (hw : IsBarrier Ω ξ w) (hξ : ξ ∉ Ω) : IsWeakBarrier Ω ξ w := by
  refine ⟨⟨1, one_pos, hw.subharmonicOn_neg.mono inter_subset_left, fun x hx ↦
    hw.pos x (subset_closure hx.1) fun h ↦ hξ (h ▸ hx.1)⟩, ?_⟩
  by_cases hcl : ξ ∈ closure Ω
  · simpa [hw.apply_self] using
      (hw.continuousOn ξ hcl).tendsto.mono_left (nhdsWithin_mono ξ subset_closure)
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
    exact tendsto_bot

/-- A harmonic function on `ball c r`, continuous on the closed ball, with values in `[0, 1]` on
the sphere and vanishing on the sphere outside an open set `O`, is at most `2ⁿ` times the
normalized surface measure of `O ∩ sphere c r` on `closedBall c (r / 4)`: the mean-value property
bounds its value at the centre, and Harnack's inequality the others. -/
private lemma le_two_pow_mul_toSphere_of_le_indicator [Nontrivial E] {c : E} {r : ℝ} (hr : 0 < r)
    {O : Set E} (hO : IsOpen O) (hu : HarmonicOnNhd u (ball c r))
    (huc : ContinuousOn u (closedBall c r)) (h0 : ∀ z ∈ closedBall c r, 0 ≤ u z)
    (h1 : ∀ z ∈ sphere c r, u z ≤ O.indicator 1 z) {x : E} (hx : x ∈ closedBall c (r / 4)) :
    u x ≤ 2 ^ Module.finrank ℝ E * ((volume : Measure E).toSphere.real
      ((fun θ : sphere (0 : E) 1 ↦ c + r • (θ : E)) ⁻¹' O) /
        (volume : Measure E).toSphere.real univ) := by
  set μS := (volume : Measure E).toSphere
  set φ : sphere (0 : E) 1 → E := fun θ ↦ c + r • (θ : E)
  have hφ : Continuous φ := by fun_prop
  have hφs (θ : sphere (0 : E) 1) : φ θ ∈ sphere c r := by
    simp [φ, norm_smul, abs_of_pos hr]
  -- The integral of `u` over the sphere is the total surface measure times `u c`.
  have hmean : ∫ θ, u (φ θ) ∂μS = μS.real univ * u c :=
    hu.integral_toSphere_eq_of_continuousOn huc hr
  -- On the sphere, `u` lies below the indicator of `O`.
  have hA : MeasurableSet (φ ⁻¹' O) := (hO.preimage hφ).measurableSet
  have hle : ∫ θ, u (φ θ) ∂μS ≤ μS.real (φ ⁻¹' O) := by
    rw [← integral_indicator_one hA]
    refine integral_mono ((huc.comp_continuous hφ fun θ ↦
      sphere_subset_closedBall (hφs θ)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ((integrable_const 1).indicator hA) fun θ ↦ ?_
    have := h1 _ (hφs θ)
    by_cases hθ : φ θ ∈ O
    · simpa [indicator_of_mem hθ, indicator_of_mem (show θ ∈ φ ⁻¹' O from hθ)] using this
    · simpa [indicator_of_notMem hθ, indicator_of_notMem (show θ ∉ φ ⁻¹' O from hθ)] using this
  have hN : 0 < μS.real univ := by
    have : NeZero μS := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_pos
  have hc : u c ≤ μS.real (φ ⁻¹' O) / μS.real univ := by
    rw [le_div_iff₀ hN]
    linarith
  -- Harnack's inequality on `closedBall c (r / 2)` moves the bound from `c` to `x`.
  have hH := (hu.mono (closedBall_subset_ball (half_lt_self hr))).le_div_pow_mul_of_nonneg
    (fun z hz ↦ h0 z (closedBall_subset_closedBall (half_le_self hr.le)
      (ball_subset_closedBall hz))) (by positivity : 0 < r / 4) (x := x)
    (by have := mem_closedBall.1 hx; linarith)
  rw [show r / 2 / (r / 4) = 2 by field_simp; norm_num] at hH
  exact hH.trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-- **A harmonic cutoff.** For a compact `K` inside an open `O`, there is a function harmonic in
`ball c r` and continuous on the closed ball, nonnegative there, equal to `1` on `K ∩ sphere c r`
and bounded on the sphere by the indicator of `O`. -/
private lemma exists_harmonicOnNhd_cutoff [Nontrivial E] {c : E} {r : ℝ} (hr : 0 < r)
    {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ u : E → ℝ, HarmonicOnNhd u (ball c r) ∧ ContinuousOn u (closedBall c r) ∧
      (∀ z ∈ closedBall c r, 0 ≤ u z) ∧ (∀ z ∈ sphere c r, u z ≤ O.indicator 1 z) ∧
      ∀ z ∈ sphere c r ∩ K, u z = 1 := by
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isCompact' hK hO.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKO)
  obtain ⟨u, hu, huc, hug⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := c) (r := r) f.continuous.continuousOn
  have hcl : closure (ball c r) = closedBall c r := closure_ball c hr.ne'
  refine ⟨u, hu, huc, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ (hug hz.1).trans (hf1 hz.2)⟩
  · refine (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier isOpen_ball
      isBounded_ball continuousOn_const hu (hcl ▸ huc) (fun y hy ↦ ?_) z (hcl ▸ hz)
    rw [frontier_ball c hr.ne'] at hy
    rw [hug hy]
    exact (hf01 y).1
  · rw [hug hz]
    by_cases hzO : z ∈ O
    · simpa [indicator_of_mem hzO] using (hf01 z).2
    · simp [indicator_of_notMem hzO, hf0 hzO]

/-- The boundary condition of the comparison step of Bouligand's lemma: under the hypotheses of
`le_add_mul_of_mem_perronFamily`, at every point `z` of `frontier (Ω ∩ ball ξ r)` and for every
`δ > 0`, eventually `v - c - 2 M u ≤ 2 M min 1 (s / t) + δ`. At a point of `frontier Ω` this holds
because `v ≤ g < c` there; at a point of the sphere inside `Ω`, because the limit is at most `0`. -/
private lemma eventually_le_of_mem_frontier [Nontrivial E] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {g v : E → ℝ} (hv : v ∈ perronFamily Ω g) {R r t c M : ℝ}
    (hrR : r < R) (ht : 0 < t) (hsc : ContinuousOn s (Ω ∩ ball ξ R))
    (hpos : ∀ x ∈ Ω ∩ ball ξ R, 0 < s x) (hM0 : 0 ≤ M) (hM : ∀ z ∈ frontier Ω, g z ≤ M)
    (hcM : -M ≤ c) (hfr : ∀ z ∈ frontier Ω, z ∈ closedBall ξ r → g z < c)
    (huc : ContinuousOn u (closedBall ξ r)) (hu0 : ∀ z ∈ closedBall ξ r, 0 ≤ u z)
    (hu1 : ∀ z ∈ sphere ξ r ∩ Ω, s z ≤ t → c ≤ v z → 1 ≤ u z) {z : E}
    (hz : z ∈ frontier (Ω ∩ ball ξ r)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝[Ω ∩ ball ξ r] z, v x - (c + 2 * M * u x) ≤ 2 * M * min 1 (s x / t) + δ := by
  have hv' := mem_perronFamily.1 hv
  have hmin0 : ∀ x ∈ Ω ∩ ball ξ R, 0 ≤ min 1 (s x / t) := fun x hx ↦
    le_min zero_le_one (div_nonneg (hpos x hx).le ht.le)
  have hzcl : z ∈ closure (Ω ∩ ball ξ r) := frontier_subset_closure hz
  have hzD : z ∉ Ω ∩ ball ξ r := ((hΩ.inter isOpen_ball).frontier_eq ▸ hz).2
  have hzΩ : z ∈ closure Ω := closure_mono inter_subset_left hzcl
  have hzB : z ∈ closedBall ξ r :=
    closure_ball_subset_closedBall (closure_mono inter_subset_right hzcl)
  by_cases hzΩ' : z ∈ Ω
  · -- A point of the sphere inside `Ω`: the difference is continuous there and nonpositive.
    have hzs : z ∈ sphere ξ r :=
      mem_sphere.2 (le_antisymm (mem_closedBall.1 hzB) (not_lt.1 fun h ↦ hzD ⟨hzΩ', h⟩))
    have hzR : z ∈ Ω ∩ ball ξ R := ⟨hzΩ', mem_ball.2 ((mem_sphere.1 hzs).trans_lt hrR)⟩
    have hcont : ContinuousWithinAt (fun x ↦ v x - (c + 2 * M * u x) - 2 * M * min 1 (s x / t))
        (Ω ∩ ball ξ r) z := by
      have hvz : ContinuousWithinAt v (Ω ∩ ball ξ r) z :=
        (hv'.2.1 z hzΩ).mono (inter_subset_left.trans subset_closure)
      have huz : ContinuousWithinAt u (Ω ∩ ball ξ r) z :=
        (huc z hzB).mono (inter_subset_right.trans ball_subset_closedBall)
      have hsz : ContinuousWithinAt s (Ω ∩ ball ξ r) z :=
        (hsc.continuousAt ((hΩ.inter isOpen_ball).mem_nhds hzR)).continuousWithinAt
      exact (hvz.sub (continuousWithinAt_const.add (continuousWithinAt_const.mul huz))).sub
        (continuousWithinAt_const.mul (continuousWithinAt_const.min (hsz.div_const t)))
    have hvz : v z ≤ M := hv'.1.le_of_le_frontier hΩ hb hv'.2.1 (harmonicOnNhd_const M)
      continuousOn_const (fun y hy ↦ (hv'.2.2 y hy).trans (hM y hy)) z hzΩ
    have huz : 0 ≤ u z := hu0 z hzB
    have hmz := hmin0 z hzR
    have hval : v z - (c + 2 * M * u z) - 2 * M * min 1 (s z / t) < δ := by
      by_cases hcv : c ≤ v z
      · by_cases hst : s z ≤ t
        · have h1 := hu1 z ⟨hzs, hzΩ'⟩ hst hcv
          nlinarith [mul_nonneg hM0 hmz, mul_le_mul_of_nonneg_left h1 hM0]
        · rw [min_eq_left ((one_le_div ht).2 (not_le.1 hst).le)]
          nlinarith [mul_nonneg hM0 huz]
      · nlinarith [mul_nonneg hM0 huz, mul_nonneg hM0 hmz]
    filter_upwards [hcont.eventually_lt continuousWithinAt_const hval] with x hx
    linarith
  · -- A point of `frontier Ω`: there `v ≤ g < c`, so the left side is negative nearby.
    have hzf : z ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hzΩ, hzΩ'⟩
    have hvz : v z < c := (hv'.2.2 z hzf).trans_lt (hfr z hzf hzB)
    filter_upwards [((hv'.2.1 z hzΩ).eventually_lt continuousWithinAt_const hvz).filter_mono
      (nhdsWithin_mono z (inter_subset_left.trans subset_closure)), self_mem_nhdsWithin]
      with x hx hxD
    have hux := hu0 x (ball_subset_closedBall hxD.2)
    have hmx := hmin0 x ⟨hxD.1, ball_subset_ball hrR.le hxD.2⟩
    nlinarith [mul_nonneg hM0 hux, mul_nonneg hM0 hmx]

/-- **The comparison step of Bouligand's lemma.** Let `s` be positive and superharmonic on
`Ω ∩ ball ξ R`, let `v` be a member of the Perron family of `g`, with `g ≤ M` on `frontier Ω`, and
let `g < c` at the boundary points in `closedBall ξ r`, `r < R`. If `u ≥ 0` is harmonic in
`ball ξ r`, continuous on the closed ball, and at least `1` at the points of `sphere ξ r ∩ Ω`
where `s ≤ t` and `c ≤ v`, then `v ≤ c + 2 M (u + min 1 (s / t))` on `Ω ∩ ball ξ r`. -/
private lemma le_add_mul_of_mem_perronFamily [Nontrivial E] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {g v : E → ℝ} (hv : v ∈ perronFamily Ω g) {R r t c M : ℝ}
    (hrR : r < R) (ht : 0 < t) (hsub : SubharmonicOn (-s) (Ω ∩ ball ξ R))
    (hpos : ∀ x ∈ Ω ∩ ball ξ R, 0 < s x) (hM0 : 0 ≤ M) (hM : ∀ z ∈ frontier Ω, g z ≤ M)
    (hcM : -M ≤ c) (hfr : ∀ z ∈ frontier Ω, z ∈ closedBall ξ r → g z < c)
    (hu : HarmonicOnNhd u (ball ξ r)) (huc : ContinuousOn u (closedBall ξ r))
    (hu0 : ∀ z ∈ closedBall ξ r, 0 ≤ u z)
    (hu1 : ∀ z ∈ sphere ξ r ∩ Ω, s z ≤ t → c ≤ v z → 1 ≤ u z) :
    ∀ x ∈ Ω ∩ ball ξ r, v x ≤ c + 2 * M * (u x + min 1 (s x / t)) := by
  have hD : IsOpen (Ω ∩ ball ξ r) := hΩ.inter isOpen_ball
  have hDR : Ω ∩ ball ξ r ⊆ Ω ∩ ball ξ R := inter_subset_inter_right _ (ball_subset_ball hrR.le)
  -- The subharmonic side `v - c - 2 M u` and the superharmonic side `2 M min 1 (s / t)`.
  have hV : SubharmonicOn (fun x ↦ v x - (c + 2 * M * u x)) (Ω ∩ ball ξ r) := by
    have hh : HarmonicOnNhd (fun x ↦ c + 2 * M * u x) (Ω ∩ ball ξ r) := by
      have h₁ : HarmonicOnNhd (fun _ : E ↦ c) (Ω ∩ ball ξ r) := harmonicOnNhd_const c
      have h₂ : HarmonicOnNhd ((2 * M) • u) (Ω ∩ ball ξ r) :=
        (hu.mono inter_subset_right).const_smul
      convert h₁.add h₂ using 1
    exact ((mem_perronFamily.1 hv).1.mono inter_subset_left).sub_harmonicOnNhd hh hD
  have hW : SubharmonicOn (-fun x ↦ 2 * M * min 1 (s x / t)) (Ω ∩ ball ξ r) := by
    refine ((((harmonicOnNhd_const (-1 : ℝ)).subharmonicOn.sup ((hsub.mono hDR).const_smul
      (inv_nonneg.2 ht.le)) hD).const_smul (by positivity : 0 ≤ 2 * M)).congr hD
      fun x _ ↦ ?_)
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sup_apply, smul_eq_mul]
    rw [show t⁻¹ * -s x = -(s x / t) by ring, max_neg_neg]
    ring
  intro x hx
  have h := SubharmonicOn.le_of_forall_frontier_eventually_le hD (hb.subset inter_subset_left)
    hV hW (fun z hz δ hδ ↦ eventually_le_of_mem_frontier hΩ hb hv hrR ht
      (by simpa using hsub.continuousOn.neg) hpos hM0 hM hcM hfr huc hu0 hu1 hz hδ) x hx
  linear_combination h

/-- Where `s` is positive and continuous on an open set `V`, the part of the sphere `sphere c r`
inside `V` on which `s < t` has surface measure tending to `0` with `t`: some `t > 0` makes it
smaller than any given `η > 0`. -/
private lemma exists_toSphere_real_lt {V : Set E} (hV : IsOpen V)
    (hsc : ContinuousOn s V) (hpos : ∀ x ∈ V, 0 < s x) (c : E) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t > 0, (volume : Measure E).toSphere.real
      ((fun θ : sphere (0 : E) 1 ↦ c + r • (θ : E)) ⁻¹' (V ∩ s ⁻¹' Iio t)) < η := by
  set φ : sphere (0 : E) 1 → E := fun θ ↦ c + r • (θ : E)
  have hφ : Continuous φ := by fun_prop
  set A : ℕ → Set (sphere (0 : E) 1) := fun k ↦ φ ⁻¹' (V ∩ s ⁻¹' Iio (1 / (k + 1)))
  have hA : ∀ k, IsOpen (A k) := fun k ↦
    (hsc.isOpen_inter_preimage hV isOpen_Iio).preimage hφ
  have hanti : Antitone A := fun i j hij ↦ preimage_mono <| inter_subset_inter_right _ <|
    preimage_mono <| Iio_subset_Iio <| one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.add_le_add_right hij 1)
  have hempty : ⋂ k, A k = ∅ := by
    refine eq_empty_of_forall_notMem fun θ hθ ↦ ?_
    have h0 := mem_iInter.1 hθ 0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hpos _ h0.1)
    exact lt_asymm hk (mem_iInter.1 hθ k).2
  have htend := tendsto_measure_iInter_atTop (μ := (volume : Measure E).toSphere)
    (fun k ↦ (hA k).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at htend
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨1 / (k + 1), by positivity, ENNReal.toReal_lt_of_lt_ofReal hk⟩

/-- **The bound on the Perron family in Bouligand's lemma.** Under the hypotheses of
`le_add_mul_of_mem_perronFamily`, suppose that the part of `sphere ξ r` inside `Ω ∩ ball ξ R` on
which `s < 2 t` has normalized surface measure less than `ε' / 2ⁿ`. Then every member `v` of the
Perron family satisfies `v ≤ c + 2 M (ε' + min 1 (s / t))` on `Ω ∩ ball ξ (r / 4)`: compare `v`
with the harmonic cutoff equal to `1` where `s ≤ t` and `c ≤ v` on the sphere. -/
private lemma le_add_mul_of_mem_perronFamily_of_toSphere_real_lt [Nontrivial E] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {g v : E → ℝ} (hv : v ∈ perronFamily Ω g) {R r t c M ε' : ℝ}
    (hr : 0 < r) (hrR : r < R) (ht : 0 < t) (hsub : SubharmonicOn (-s) (Ω ∩ ball ξ R))
    (hpos : ∀ x ∈ Ω ∩ ball ξ R, 0 < s x) (hM0 : 0 ≤ M) (hM : ∀ z ∈ frontier Ω, g z ≤ M)
    (hcM : -M ≤ c) (hfr : ∀ z ∈ frontier Ω, z ∈ closedBall ξ r → g z < c)
    (hmeas : (volume : Measure E).toSphere.real ((fun θ : sphere (0 : E) 1 ↦ ξ + r • (θ : E)) ⁻¹'
      ((Ω ∩ ball ξ R) ∩ s ⁻¹' Iio (2 * t))) <
        ε' * (volume : Measure E).toSphere.real univ / 2 ^ Module.finrank ℝ E) :
    ∀ x ∈ Ω ∩ ball ξ (r / 4), v x ≤ c + 2 * M * (ε' + min 1 (s x / t)) := by
  intro x hx
  have hv' := mem_perronFamily.1 hv
  have hsc : ContinuousOn s (Ω ∩ ball ξ R) := by simpa using hsub.continuousOn.neg
  have hN : 0 < (volume : Measure E).toSphere.real univ := by
    have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_pos
  have hO : IsOpen ((Ω ∩ ball ξ R) ∩ s ⁻¹' Iio (2 * t)) :=
    hsc.isOpen_inter_preimage (hΩ.inter isOpen_ball) isOpen_Iio
  -- The compact set `C₂` of points of the sphere where `c ≤ v` and `s ≤ t`; it lies in `Ω`.
  set C₁ := (closure Ω ∩ v ⁻¹' Ici c) ∩ sphere ξ r
  have hC₁c : IsClosed C₁ :=
    (hv'.2.1.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici).inter isClosed_sphere
  have hC₁ : C₁ ⊆ Ω ∩ ball ξ R := fun z hz ↦ by
    refine ⟨by_contra fun hzΩ ↦ ?_, mem_ball.2 ((mem_sphere.1 hz.2).trans_lt hrR)⟩
    have hzf : z ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hz.1.1, hzΩ⟩
    exact absurd hz.1.2 (not_le.2 ((hv'.2.2 z hzf).trans_lt
      (hfr z hzf (sphere_subset_closedBall hz.2))))
  set C₂ := C₁ ∩ s ⁻¹' Iic t
  have hC₂c : IsClosed C₂ := (hsc.mono hC₁).preimage_isClosed_of_isClosed hC₁c isClosed_Iic
  have hC₂ : IsCompact C₂ := (isCompact_sphere ξ r).of_isClosed_subset hC₂c
    (inter_subset_left.trans inter_subset_right)
  have hC₂O : C₂ ⊆ (Ω ∩ ball ξ R) ∩ s ⁻¹' Iio (2 * t) := fun z hz ↦
    ⟨hC₁ hz.1, (mem_Iic.1 hz.2).trans_lt (by linarith)⟩
  obtain ⟨u, hu, huc, hu0, huO, hu1⟩ := exists_harmonicOnNhd_cutoff hr hC₂ hO hC₂O
  have hux : u x ≤ ε' := by
    refine (le_two_pow_mul_toSphere_of_le_indicator hr hO hu huc hu0 huO
      (ball_subset_closedBall hx.2)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hN, mul_comm]
    rw [lt_div_iff₀ (by positivity)] at hmeas
    linarith
  have := le_add_mul_of_mem_perronFamily hΩ hb hv hrR ht hsub hpos hM0 hM hcM hfr hu huc hu0
    (fun z hz hst hcv ↦ (hu1 z ⟨hz.1, ⟨⟨subset_closure hz.2, hcv⟩, hz.1⟩, hst⟩).ge) x
    ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  nlinarith [mul_le_mul_of_nonneg_left hux (by positivity : 0 ≤ 2 * M)]

/-- **Bouligand's lemma.** Let `Ω` be a bounded open set, `g` bounded on `frontier Ω`, and let
`ξ` admit a weak barrier relative to `Ω`. If `g` is continuous along `frontier Ω` at `ξ`, then for
every `ε > 0` the Perron solution of `g` is at most `g ξ + ε` near `ξ` in `Ω`. -/
theorem IsWeakBarrier.eventually_perronSolution_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {g : E → ℝ} (hg : Bornology.IsBounded (g '' frontier Ω))
    (hgξ : ContinuousWithinAt g (frontier Ω) ξ) (hs : IsWeakBarrier Ω ξ s) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝[Ω] ξ, perronSolution Ω g x ≤ g ξ + ε := by
  by_cases hcl : ξ ∈ closure Ω
  swap
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
    exact eventually_bot
  -- `Ω` is nonempty and misses `ξ`, so `E` is nontrivial.
  obtain ⟨x₁, hx₁⟩ := (mem_closure_iff_nhdsWithin_neBot.1 hcl).nonempty_of_mem self_mem_nhdsWithin
  have : Nontrivial E := ⟨⟨x₁, ξ, fun h ↦ hs.notMem hΩ (h ▸ hx₁)⟩⟩
  obtain ⟨R, hR, hsub, hpos⟩ := hs.exists_ball
  -- The constants: `M` bounds `|g|`, and `g < c = g ξ + ε / 2` on the boundary near `ξ`.
  obtain ⟨M₀, hM₀, hgM₀⟩ := hg.exists_pos_norm_le
  set M := M₀ + |g ξ|
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ z ∈ frontier Ω, g z ≤ M := fun z hz ↦ (le_abs_self (g z)).trans <|
    (hgM₀ _ (mem_image_of_mem g hz)).trans (le_add_of_nonneg_right (abs_nonneg _))
  set c := g ξ + ε / 2 with hc_def
  have hcM : -M ≤ c := by linarith [neg_abs_le (g ξ)]
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 hgξ (ε / 2) (half_pos hε)
  set r := min (δ / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hfr : ∀ z ∈ frontier Ω, z ∈ closedBall ξ r → g z < c := fun z hz hzr ↦ by
    have := hδg hz ((mem_closedBall.1 hzr).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  -- Choose `t` so that the cutoffs contribute at most `ε / (8 (M + 1))` on `ball ξ (r / 4)`.
  set ε' := ε / (8 * (M + 1)) with hε'_def
  have hN : 0 < (volume : Measure E).toSphere.real univ := by
    have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_pos
  obtain ⟨t₂, ht₂, hmeas⟩ := exists_toSphere_real_lt (hΩ.inter isOpen_ball)
    (by simpa using hsub.continuousOn.neg) hpos ξ r
    (η := ε' * (volume : Measure E).toSphere.real univ / 2 ^ Module.finrank ℝ E) (by positivity)
  set t := t₂ / 2
  have ht : 0 < t := half_pos ht₂
  -- Every member of the Perron family is at most `c + 2 M (ε' + min 1 (s / t))` near `ξ`.
  have hbound := fun v (hv : v ∈ perronFamily Ω g) ↦
    le_add_mul_of_mem_perronFamily_of_toSphere_real_lt hΩ hb hv hr hrR ht hsub hpos hM0 hM hcM
      hfr (by rwa [show 2 * t = t₂ by ring])
  -- Near `ξ`, `s < ε' t`, so the bound is at most `g ξ + ε`.
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ
    (by positivity : 0 < r / 4)), hs.tendsto.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < ε' * t))] with x hxΩ hxr hxs
  refine perronSolution_le_of_forall_le (perronFamily_nonempty hg.bddBelow) fun v hv ↦ ?_
  have hv := hbound v hv x ⟨hxΩ, hxr⟩
  have hmin : min 1 (s x / t) ≤ ε' := (min_le_right _ _).trans ((div_le_iff₀ ht).2 hxs.le)
  have hMε : 2 * M * (2 * ε') ≤ ε / 2 := by
    rw [show 2 * M * (2 * ε') = ε / 2 * (M / (M + 1)) by rw [hε'_def]; field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 2 * M)]

/-- **Weak barriers at every boundary point give barriers.** If every boundary point of the
bounded open set `Ω` admits a weak barrier, then every boundary point `ξ` admits a barrier: the
Perron solution of the datum `x ↦ dist x ξ`, extended to `frontier Ω` by its boundary values. -/
theorem exists_isBarrier_of_forall_isWeakBarrier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : ∀ y ∈ frontier Ω, ∃ s, IsWeakBarrier Ω y s) (hξ : ξ ∈ frontier Ω) :
    ∃ w, IsBarrier Ω ξ w := by
  obtain ⟨s, hs⟩ := h ξ hξ
  obtain ⟨x₁, hx₁⟩ := (mem_closure_iff_nhdsWithin_neBot.1
    (frontier_subset_closure hξ)).nonempty_of_mem self_mem_nhdsWithin
  have : Nontrivial E := ⟨⟨x₁, ξ, fun h ↦ hs.notMem hΩ (h ▸ hx₁)⟩⟩
  set g : E → ℝ := fun x ↦ dist x ξ
  have hgc : Continuous g := continuous_id.dist continuous_const
  have hgb : Bornology.IsBounded (g '' frontier Ω) :=
    (hb.isCompact_closure.image hgc).isBounded.subset (image_mono frontier_subset_closure)
  set u := perronSolution Ω g
  have hu : HarmonicOnNhd u Ω :=
    harmonicOnNhd_perronSolution hΩ hb hgb.bddAbove (perronFamily_nonempty hgb.bddBelow)
  -- The datum is a member of its own Perron family, so it lies below `u`.
  have hmem : g ∈ perronFamily Ω g := mem_perronFamily.2 ⟨((convexOn_dist ξ
    convex_univ).subharmonicOn isOpen_univ).mono (subset_univ Ω), hgc.continuousOn,
    fun _ _ ↦ le_rfl⟩
  have hlim : ∀ y ∈ frontier Ω, Tendsto u (𝓝[Ω] y) (𝓝 (g y)) := fun y hy ↦ by
    obtain ⟨s, hs⟩ := h y hy
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [(hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds ha), self_mem_nhdsWithin] with x hx hxΩ
      exact hx.trans_le (le_perronSolution hΩ hb hgb.bddAbove hmem (subset_closure hxΩ))
    · filter_upwards [hs.eventually_perronSolution_le hΩ hb hgb hgc.continuousWithinAt
        (half_pos (sub_pos.2 ha))] with x hx
      linarith
  -- Extend `u` to `closure Ω` by its boundary values.
  set ū := extendFrom Ω u
  have hū : ContinuousOn ū (closure Ω) := continuousOn_extendFrom subset_rfl fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact ⟨u x, (hu x hxΩ).1.continuousAt.continuousWithinAt⟩
    · exact ⟨g x, hlim x (hΩ.frontier_eq ▸ ⟨hx, hxΩ⟩)⟩
  have hūΩ : EqOn ū u Ω := extendFrom_extends hu.continuousOn
  have hūh : HarmonicOnNhd ū Ω := fun x hx ↦
    (harmonicAt_congr_nhds (eventually_of_mem (hΩ.mem_nhds hx) hūΩ)).2 (hu x hx)
  exact ⟨ū, hūh.isBarrier hΩ hb hū hξ fun y hy ↦
    extendFrom_eq (frontier_subset_closure hy) (hlim y hy)⟩

/-- **The Dirichlet problem when every boundary point admits a weak barrier.** For a bounded open
set `Ω` every boundary point of which admits a weak barrier, and boundary data `g` continuous on
`frontier Ω`, there is a function harmonic in `Ω`, continuous on `closure Ω` and equal to `g` on
`frontier Ω`. -/
theorem exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_isWeakBarrier
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : ∀ y ∈ frontier Ω, ∃ s, IsWeakBarrier Ω y s)
    {g : E → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) :=
  exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ hb
    (fun _ hξ ↦ exists_isBarrier_of_forall_isWeakBarrier hΩ hb h hξ) hg

end TauCeti
