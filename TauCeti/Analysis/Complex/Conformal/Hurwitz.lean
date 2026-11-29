/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Complex.IsolatedZero
public import TauCeti.Analysis.Analytic.ZeroCount
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.ContinuousLog.Circle
import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Hurwitz's theorem

Hurwitz's theorem describes how the zeros of a locally uniform limit of holomorphic functions
relate to the zeros of the approximants, and it does so in both directions. The limit acquires no
new zeros — a limit of nowhere-vanishing functions is nowhere vanishing or identically zero — and
it loses none either: every zero of the limit is approached by zeros of the approximants. It is
the perturbation backbone for the injectivity step of the Riemann mapping theorem.

Both directions come from one Rouché estimate, isolated here as
`TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq`. Fix a disc whose closure lies in `Ω` and on
whose bounding circle the limit `g` does not vanish. Then `‖g‖` has a positive minimum `δ` on that
circle by compactness, and locally uniform convergence eventually forces `‖g - F i‖ < δ ≤ ‖g‖`
there — exactly Rouché's hypothesis. So *eventually the zero counts of `F i` and of `g` inside the
disc agree*, an equality of natural numbers from which both halves of Hurwitz's theorem are read
off by looking at one side or the other:

* the count of `g` is `0` whenever the `F i` are zero-free, and a function whose count vanishes on
  every such disc has no zeros at all;
* the count of `g` is positive at an isolated zero of `g`, so the count of `F i` is too, and `F i`
  has a zero in a disc that can be taken as small as one likes.

The second reading needs the zero of `g` to be isolated, which is why the *identically zero*
alternative is unavoidable and why `Ω` is assumed connected: it is the identity theorem that turns
"`g` is not constantly `v`" into "`g ≠ v` on a punctured neighbourhood of each point".

Everything is stated for an arbitrary value `v`, not only for `v = 0`: applying the above to
`g - v` costs nothing and gives the statement actually used downstream — a value omitted by the
`F i` is omitted by the limit unless the limit is constantly that value. Specialising to `v = 0`
recovers the classical phrasing `TauCeti.hurwitz`.

Throughout, holomorphy of the family is assumed only *eventually along `l`*: it holds on some
index set belonging to `l`, not on every index. Along a sequence that reads "for all sufficiently
large `i`", the phrasing the docstrings below use; for a general filter it says only that the
indices where the hypothesis fails are excluded by a member of `l`. That is the form limit
arguments produce and consume, and it costs nothing: the conclusions are eventual along `l` as
well, so indices outside a set of `l` never enter. The hypotheses the limit inherits — omitting a
value, injectivity — are needed only *frequently along `l`* (along a sequence: for infinitely many
`i`), since a single such index already contradicts the eventual conclusion.

The corollary usually quoted alongside is the injectivity form: a locally uniform limit of
*injective* holomorphic functions is injective or constant. That is the version the Riemann mapping
theorem consumes. It is proved from the value form: if `g a = g b` for `a ≠ b` and `g` is not
constant, then for all sufficiently large `i` the function `F i` takes the value `g a` in each of
two disjoint balls about `a` and `b`, contradicting injectivity. This avoids applying
`TauCeti.hurwitz` to the differences `F i - F i b` on the punctured domain `Ω \ {b}`, which would
need that set to be connected.

Only the limit needs to be holomorphic for the omitted-value form: the approximants may be
arbitrary continuous functions without zeros, and the limit may even be a continuous factor without
zeros times a holomorphic function, on a connected open set of any complex normed space
(`TauCeti.hurwitz_of_continuousOn_of_eq_mul`). Zero counts are then unavailable, and the
one-variable argument is the winding obstruction instead. Near a zero `z₀` of order `n ≥ 1` of the
limit, a small circle about `z₀` would carry a continuous logarithm of `(z - z₀)ⁿ`
(`TauCeti.not_hasContinuousLogOn_zpow_sub_sphere`), inherited from those of the approximants on a
disc (`IsSimplyConnected.hasContinuousLogOn`) through the uniform limit
(`TauCeti.HasContinuousLogOn.of_tendstoUniformlyOn`). Several variables reduce to one along complex
lines through a zero. This is the form needed for a section with `∂bar_a α = 0` of a connection
`a`, which is `e^(-γ)` times a holomorphic function in a complex gauge, when the approximants solve
no equation.

## Main results

* `TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq` — **Hurwitz's theorem, counting form**:
  on a disc whose bounding circle avoids the zeros of the limit, the approximants eventually have
  the same number of zeros as the limit, counted with multiplicity.
* `TauCeti.hurwitz_eventually_exists_eq` — **zeros of the limit are limits of zeros**: if `g` is
  not constantly `v` and `g z₀ = v`, then every neighbourhood of `z₀` eventually contains a point
  where `F i` takes the value `v`.
* `TauCeti.hurwitz_eventually_exists_eq_zero` — the same for `v = 0`.
* `TauCeti.hurwitz_forall_ne` — a value omitted by the `F i` is omitted by a limit that is not
  constantly that value.
* `TauCeti.hurwitz_forall_ne_or_forall_eq` — the dichotomy form of the previous statement.
* `TauCeti.hurwitz` — a locally uniform limit of nowhere-vanishing holomorphic functions on a
  connected open set is nowhere vanishing or identically zero.
* `TauCeti.hurwitz_injOn` — a locally uniform limit of injective holomorphic functions is injective
  or constant.
* `TauCeti.hurwitz_of_continuousOn_of_eq_mul` — on a connected open set of a complex normed space,
  a locally uniform limit of continuous functions without zeros that is a continuous factor
  without zeros times a holomorphic function is nowhere zero or identically zero.

## References

* [Mathlib PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505), the preceding
  human-curated Riemann-mapping development and its local analytic prerequisites.
* L. Ahlfors, *Complex Analysis*, Ch. 5.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. VII.
-/

public section

open Complex Metric Filter Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {Ω : Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}

/-- **Hurwitz's theorem, counting form.** Let `g` and — for all sufficiently large `i` — the `F i`
be analytic on a closed disc `closedBall c r`, let `F i → g` uniformly on the
bounding circle `sphere c r`, and let `g` not vanish on that circle. Then for all sufficiently
large `i`, `F i` has exactly as many zeros in `ball c r` as `g` does, counted with multiplicity.

No ambient domain enters: a locally uniform limit on an open `Ω` supplies the uniform convergence
on any circle with `closedBall c r ⊆ Ω`, via
`tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact`. -/
theorem eventually_finsum_analyticOrderNatAt_ball_eq {c : ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hF : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (closedBall c r))
    (hconv : TendstoUniformlyOn F g l (sphere c r))
    (hne : ∀ z ∈ sphere c r, g z ≠ 0) :
    ∀ᶠ i in l, (∑ᶠ z ∈ ball c r, analyticOrderNatAt (F i) z)
      = ∑ᶠ z ∈ ball c r, analyticOrderNatAt g z := by
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_of_mem_sphere
    (hg.continuousOn.mono sphere_subset_closedBall) hne
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv _ hδ, hF] with i hi hFi
  exact (rouche hg hFi fun z hz =>
    lt_of_lt_of_le (by simpa [dist_eq_norm] using hi z hz) (hδle z hz)).symm

/-- **Hurwitz's theorem: zeros of the limit are limits of zeros.** If `g` is the locally uniform
limit on a connected open `Ω` of functions `F i` that are holomorphic for all sufficiently large
`i`, is not identically zero, and vanishes at `z₀ ∈ Ω`, then every ball about `z₀` contains a zero
of `F i` for all sufficiently large `i`.

The hypothesis that `g` is not identically zero cannot be dropped: for `ι = ℕ` and `l = atTop`,
the constant functions `F n z = 1 / (n + 1 : ℂ)` are holomorphic and nowhere zero and converge
locally uniformly to `g = 0`, which vanishes at every `z₀`, yet no `F n` has a zero anywhere.

Note that the ball is *not* assumed to lie in `Ω`; the zero produced is located in
`Ω ∩ ball z₀ ε`. -/
theorem hurwitz_eventually_exists_eq_zero (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) (hnc : ¬ ∀ z ∈ Ω, g z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = 0 := by
  rcases eq_or_neBot l with rfl | _
  · exact Filter.eventually_bot
  have hgA : AnalyticOnNhd ℂ g Ω :=
    (_root_.TendstoLocallyUniformlyOn.differentiableOn hconv hF hΩ).analyticOnNhd hΩ
  -- by the identity theorem, `z₀` is an isolated zero of `g`; pick a closed disc about `z₀`
  -- inside `Ω ∩ ball z₀ ε` on which `g` vanishes only at the centre
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := not_frequently.mp fun h => hnc fun z hz =>
    hgA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconn hz₀ h hz
  obtain ⟨r, hr, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
    (((hΩ.inter isOpen_ball).eventually_mem ⟨hz₀, mem_ball_self hε⟩).and
      (eventually_nhdsWithin_iff.mp hpunct))
  have hsub : closedBall z₀ r ⊆ Ω ∩ ball z₀ ε := fun z hz => (hzf hz).1
  have hball : closedBall z₀ r ⊆ Ω := hsub.trans Set.inter_subset_left
  have hsphne : ∀ z ∈ sphere z₀ r, g z ≠ 0 := fun z hz =>
    (hzf (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr.ne')
  have hFA : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (closedBall z₀ r) :=
    hF.mono fun i hi => (hi.analyticOnNhd hΩ).mono hball
  have hconvS : TendstoUniformlyOn F g l (sphere z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere z₀ r)).mp
      (hconv.mono (sphere_subset_closedBall.trans hball))
  -- `g` vanishes at the centre but not on the bounding circle, so its count is nonzero
  have hcount : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt g z) ≠ 0 := fun h =>
    ((hgA.mono hball).finsum_analyticOrderNatAt_ball_eq_zero_iff
        (exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hr.le hsphne)).mp h z₀
      (mem_ball_self hr) hgz₀
  filter_upwards [eventually_finsum_analyticOrderNatAt_ball_eq (hgA.mono hball) hFA hconvS
    hsphne] with i hi
  by_contra! hcon
  exact hcount (hi ▸ finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun z hz =>
    hcon z (hsub (ball_subset_closedBall hz)))

/-- **Hurwitz's theorem: values of the limit are limits of values.** If `g` is the locally uniform
limit on a connected open `Ω` of functions `F i` that are holomorphic for all sufficiently large
`i`, is not constantly `v`, and takes the value `v` at `z₀ ∈ Ω`, then every ball about `z₀`
contains a point where `F i` takes the value `v`, again for all sufficiently large `i`.

This is `TauCeti.hurwitz_eventually_exists_eq_zero` for the translated family `F i - v`, and the
form the injectivity corollary `TauCeti.hurwitz_injOn` consumes. -/
theorem hurwitz_eventually_exists_eq (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {v z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = v) (hnc : ¬ ∀ z ∈ Ω, g z = v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = v := by
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ι) (_ : ℂ) => v) (fun _ => v) l Ω :=
    (tendsto_const_nhds.tendstoUniformlyOn_const Ω).tendstoLocallyUniformlyOn
  have hzero := hurwitz_eventually_exists_eq_zero (F := fun i z => F i z - v)
    (g := fun z => g z - v) hΩ hconn (hF.mono fun i hi => hi.sub_const v) (hconv.sub hconst)
    hz₀ (by simp [hgz₀]) (fun h => hnc fun z hz => sub_eq_zero.mp (h z hz)) hε
  exact hzero.mono fun i ⟨z, hz, hz0⟩ => ⟨z, hz, sub_eq_zero.mp hz0⟩

/-- **Hurwitz's theorem for an omitted value.** If `F i` is holomorphic on `Ω` for all sufficiently
large `i` and avoids the value `v` there for infinitely many `i` (frequently along `l`), and the
locally uniform limit `g` is not constantly `v`, then `g` avoids `v` as well.

Contrapositive of `TauCeti.hurwitz_eventually_exists_eq`: a point where `g` took the value `v`
would force `F i` to take it too. -/
theorem hurwitz_forall_ne (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω) {v : ℂ}
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ v) (hnc : ¬ ∀ z ∈ Ω, g z = v) :
    ∀ z ∈ Ω, g z ≠ v := by
  intro z₀ hz₀ hgz₀
  obtain ⟨i, ⟨z, hz, hzv⟩, hnei⟩ :=
    ((hurwitz_eventually_exists_eq hΩ hconn hF hconv hz₀ hgz₀ hnc one_pos).and_frequently
      hne).exists
  exact hnei z hz.1 hzv

/-- **Hurwitz's theorem for an omitted value**, dichotomy form. On a connected open set, a locally
uniform limit of functions that are holomorphic for all sufficiently large `i` and avoid the value
`v` for infinitely many `i` either avoids `v` everywhere or is constantly `v`.

The dichotomy is genuine: for `ι = ℕ` and `l = atTop`, the functions `F n z = v + 1 / (n + 1 : ℂ)`
avoid `v` on any `Ω` and converge locally uniformly to the constant `v`. -/
theorem hurwitz_forall_ne_or_forall_eq (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω) {v : ℂ}
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ v) :
    (∀ z ∈ Ω, g z ≠ v) ∨ (∀ z ∈ Ω, g z = v) :=
  or_iff_not_imp_right.mpr (hurwitz_forall_ne hΩ hconn hF hconv hne)

/-- **Hurwitz's theorem.** On a connected open set, a locally uniform limit of functions that are
holomorphic for all sufficiently large `i` and nowhere zero for infinitely many `i` is itself
either nowhere zero or identically zero.

This is the value `v = 0` of `TauCeti.hurwitz_forall_ne_or_forall_eq`. The dichotomy is genuine:
for `ι = ℕ` and `l = atTop`, the constant functions `F n z = 1 / (n + 1 : ℂ)` on any `Ω` converge
locally uniformly to `0`, so the second alternative cannot be dropped. -/
theorem hurwitz (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hne : ∃ᶠ i in l, ∀ z ∈ Ω, F i z ≠ 0) :
    (∀ z ∈ Ω, g z ≠ 0) ∨ (∀ z ∈ Ω, g z = 0) :=
  hurwitz_forall_ne_or_forall_eq hΩ hconn hF hconv hne

/-- **Hurwitz's theorem for injectivity.** On a connected open set, a locally uniform limit of
functions that are holomorphic for all sufficiently large `i` and *injective* for infinitely many
`i` is either injective or constant.

This is the form the Riemann mapping theorem consumes: it is what keeps the extremal map injective
in the limit. Both alternatives genuinely occur — for `ι = ℕ` and `l = atTop`, the injective maps
`F n z = z / (n + 1 : ℂ)` converge locally uniformly to the constant `0`. -/
theorem hurwitz_injOn (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hinj : ∃ᶠ i in l, Set.InjOn (F i) Ω) :
    Set.InjOn g Ω ∨ ∃ v, ∀ z ∈ Ω, g z = v := by
  refine or_iff_not_imp_right.mpr fun hconst a ha b hb hab => ?_
  by_contra hne
  have hd : 0 < dist a b / 2 := half_pos (dist_pos.mpr hne)
  have hnc : ¬ ∀ z ∈ Ω, g z = g a := fun h => hconst ⟨g a, h⟩
  obtain ⟨i, ⟨⟨z₁, hz₁, hFz₁⟩, ⟨z₂, hz₂, hFz₂⟩⟩, hinji⟩ :=
    (((hurwitz_eventually_exists_eq hΩ hconn hF hconv ha rfl hnc hd).and
      (hurwitz_eventually_exists_eq hΩ hconn hF hconv hb hab.symm hnc hd)).and_frequently
        hinj).exists
  exact (ball_disjoint_ball (add_halves _).le).ne_of_mem hz₁.2 hz₂.2
    (hinji hz₁.1 hz₂.1 (hFz₁.trans hFz₂.symm))

/-- The one-variable case of `TauCeti.hurwitz_of_continuousOn_of_eq_mul`, by the winding
obstruction at a zero of the holomorphic factor. -/
private theorem hurwitz_of_continuousOn_of_eq_mul_aux (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u h : ℂ → ℂ} (hu : ContinuousOn u Ω) (hu₀ : ∀ z ∈ Ω, u z ≠ 0)
    (hh : DifferentiableOn ℂ h Ω) (hg : ∀ z ∈ Ω, g z = u z * h z)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hF : ∃ᶠ i in l, ContinuousOn (F i) Ω ∧ ∀ z ∈ Ω, F i z ≠ 0) :
    (∀ z ∈ Ω, g z ≠ 0) ∨ ∀ z ∈ Ω, g z = 0 := by
  refine or_iff_not_imp_right.2 fun hnz z₀ hz₀ hgz₀ ↦ ?_
  have hA : AnalyticOnNhd ℂ h Ω := hh.analyticOnNhd hΩ
  have hhz₀ : h z₀ = 0 := by simpa [hg z₀ hz₀, hu₀ z₀ hz₀] using hgz₀
  -- `h` does not vanish near `z₀`, otherwise it would vanish on `Ω` and so would `g`
  have hne : ¬ ∀ᶠ z in 𝓝 z₀, h z = 0 := fun hev ↦ hnz fun z hz ↦ by
    rw [hg z hz, hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz₀ hev hz, Pi.zero_apply,
      mul_zero]
  obtain ⟨n, v, hv, hv₀, hhv⟩ := (hA z₀ hz₀).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_smul] at hhv
    exact hv₀ (hhv.self_of_nhds.symm.trans hhz₀)
  -- a disc about `z₀` in `Ω` on which `h = (z - z₀)ⁿ v` with `v` continuous and without zeros
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hΩ.eventually_mem hz₀).and (hhv.and (hv.eventually_analyticAt.and
      (hv.continuousAt.eventually_ne hv₀))))
  have hΩρ : ball z₀ ρ ⊆ Ω := fun z hz ↦ (hball z hz).1
  set r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hsph : sphere z₀ r ⊆ ball z₀ ρ := sphere_subset_ball (half_lt_self hρ)
  have hsphΩ : sphere z₀ r ⊆ Ω := hsph.trans hΩρ
  have hsc : IsSimplyConnected (ball z₀ ρ) :=
    (convex_ball z₀ ρ).isSimplyConnected (nonempty_ball.2 hρ)
  -- the cofactor `u v` has a continuous logarithm on the disc
  have huv : HasContinuousLogOn (fun z ↦ u z * v z) (sphere z₀ r) :=
    (hsc.hasContinuousLogOn isOpen_ball
      ((hu.mono hΩρ).mul fun z hz ↦ (hball z hz).2.2.1.continuousAt.continuousWithinAt)
      fun z hz ↦ mul_ne_zero (hu₀ z (hΩρ hz)) (hball z hz).2.2.2).mono hsph
  have hgeq : ∀ z ∈ sphere z₀ r, g z = (z - z₀) ^ n * (u z * v z) := fun z hz ↦ by
    rw [hg z (hsphΩ hz), (hball z (hsph hz)).2.1, smul_eq_mul]
    ring
  -- the limit has a continuous logarithm on the circle, inherited from the approximants
  have hglog : HasContinuousLogOn g (sphere z₀ r) := by
    refine HasContinuousLogOn.of_tendstoUniformlyOn (isCompact_sphere z₀ r)
      ((continuousOn_id.sub continuousOn_const).pow n |>.mul huv.continuousOn |>.congr hgeq)
      (fun z hz ↦ by
        rw [hgeq z hz]
        exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_sphere hz hr.ne')))
          (huv.ne_zero hz))
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere z₀ r)).1
        (hconv.mono hsphΩ)) ?_
    exact hF.mono fun i ⟨hc, h₀⟩ ↦ (hsc.hasContinuousLogOn isOpen_ball
      (hc.mono hΩρ) fun z hz ↦ h₀ z (hΩρ hz)).mono hsph
  -- so `(z - z₀)ⁿ = g / (u v)` would have one, which the winding obstruction excludes
  refine not_hasContinuousLogOn_zpow_sub_sphere hr.le z₀ (k := n) (Int.natCast_ne_zero.2 hn)
    ((hglog.div huv).congr fun z hz ↦ ?_)
  dsimp only
  rw [hgeq z hz, mul_div_cancel_right₀ _ (huv.ne_zero hz), zpow_natCast]

/-- **Hurwitz's theorem for continuous approximants.** On a connected open set `U` of a complex
normed space, let `g = u h` with `u` continuous and without zeros and `h` holomorphic. If `g` is the
locally uniform limit of functions `F i` that, for infinitely many `i` (frequently along `l`), are
continuous and without zeros on `U`, then `g` is nowhere zero or identically zero on `U`.

Unlike `TauCeti.hurwitz`, no holomorphy of the approximants is assumed. The factor `u` cannot be
allowed zeros: on `ℂ`, `F n z = (‖z‖ : ℂ) + 1 / (n + 1)` has no zeros and converges locally
uniformly to `u z = ‖z‖` (with `h = 1`), which vanishes only at the origin.

The several-variable case reduces to one variable: on the complex line through a zero `x₀` and a
nearby point `y`, the one-variable case shows that `g` vanishes at `y`, so the zeros of `g` form an
open subset of `U`. -/
theorem hurwitz_of_continuousOn_of_eq_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : Set V} {g u h : V → ℂ} {F : ι → V → ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hu : ContinuousOn u U) (hu₀ : ∀ x ∈ U, u x ≠ 0) (hh : DifferentiableOn ℂ h U)
    (hg : ∀ x ∈ U, g x = u x * h x) (hconv : TendstoLocallyUniformlyOn F g l U)
    (hF : ∃ᶠ i in l, ContinuousOn (F i) U ∧ ∀ x ∈ U, F i x ≠ 0) :
    (∀ x ∈ U, g x ≠ 0) ∨ ∀ x ∈ U, g x = 0 := by
  -- a zero of `g` in `U` has a ball of zeros about it
  have hopen : ∀ x₀ ∈ U, g x₀ = 0 → ∃ δ > 0, ∀ y ∈ ball x₀ δ, g y = 0 := by
    intro x₀ hx₀ hgx₀
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x₀ with rfl | hyx
    · exact hgx₀
    set v := y - x₀
    have hv : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    -- the complex line through `x₀` and `y`, over the disc of parameters that keep it in the ball
    set L : ℂ → V := fun t ↦ x₀ + t • v
    have hL : Differentiable ℂ L := (differentiable_const _).add (differentiable_id.smul_const v)
    have hmaps : Set.MapsTo L (ball 0 (δ / ‖v‖)) U := fun t ht ↦ hδU <| by
      rw [mem_ball_zero_iff, lt_div_iff₀ hv] at ht
      simpa [L, dist_eq_norm, norm_smul] using ht
    have h1 : (1 : ℂ) ∈ ball 0 (δ / ‖v‖) := by
      rw [mem_ball_zero_iff, norm_one, one_lt_div hv]
      simpa [v, dist_eq_norm] using hy
    have hLc := hL.continuous.continuousOn (s := ball 0 (δ / ‖v‖))
    rcases hurwitz_of_continuousOn_of_eq_mul_aux isOpen_ball
        (convex_ball (0 : ℂ) _).isPreconnected (g := g ∘ L) (u := u ∘ L) (h := h ∘ L)
        (F := fun i ↦ F i ∘ L) (hu.comp hLc hmaps) (fun _ ht ↦ hu₀ _ (hmaps ht))
        (hh.comp hL.differentiableOn hmaps) (fun _ ht ↦ hg _ (hmaps ht))
        (hconv.comp L hmaps hLc)
        (hF.mono fun i ⟨hc, h₀⟩ ↦ ⟨hc.comp hLc hmaps, fun _ ht ↦ h₀ _ (hmaps ht)⟩) with
      hne | hzero
    · exact absurd (by simpa [L] using hgx₀) (hne 0 (mem_ball_self (div_pos hδ hv)))
    · simpa [L, v] using hzero 1 h1
  -- the zeros of `g` and its nonzeros split `U` into two disjoint open sets
  have hcover : U ⊆ interior {x | g x = 0} ∪ (U ∩ g ⁻¹' {0}ᶜ) := fun x hx ↦ by
    by_cases hgx : g x = 0
    · obtain ⟨δ, hδ, hball⟩ := hopen x hx hgx
      exact Or.inl (mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds x hδ) hball))
    · exact Or.inr ⟨hx, hgx⟩
  rcases hconn.subset_or_subset isOpen_interior
      (((hu.mul hh.continuousOn).congr hg).isOpen_inter_preimage hU isOpen_compl_singleton)
      (Set.disjoint_left.2 fun x hx hx' ↦ hx'.2 (Set.mem_singleton_iff.2 (interior_subset hx)))
      hcover with hs | hs
  · exact Or.inr fun x hx ↦ interior_subset (hs hx)
  · exact Or.inl fun x hx ↦ (hs hx).2

end TauCeti
