/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Rescaling.Compactness
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Data.Set.Finite
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Compactness modulo gauge for blown-up solutions on balls

Taubes's compactness theorem for blown-up large-parameter Seiberg–Witten fields
(`TauCeti.SeibergWitten.exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale` and its
smooth version) is stated for fields defined and regular on the whole flat chart `V`. Actual
solutions on a symplectic four-manifold are read in charts, such as the Darboux charts of
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DarbouxChart`, so they are only defined on balls. This
file proves the compactness theorem for such fields.

Let the fields `(b n, (α n j)ⱼ)` be regular on the balls `ball (x n) (δ n)`, and blow them up by
`h n` about `x n`. Suppose the blown-up radii `δ n / |h n|` tend to infinity, in the form
`∀ R, ∀ᶠ n, |h n| * R < δ n`. Then every ball `ball 0 R` of the blown-up picture lies in the domain
of the blown-up fields for all large `n`. So the uniform bounds on the blown-up curvatures and
covariant derivatives are only asked for all large `n` on each ball, and the equations at each
blown-up point only for all large `n`. The conclusion is that of the theorem on `V`: along a
subsequence the blown-up fields in radial gauge centred at the origin converge locally uniformly on
the whole of `V`, and the limit solves the unforced flat limiting equations
(`TauCeti.SeibergWitten.`
`exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale_of_contDiffOn`, and
`TauCeti.SeibergWitten.`
`exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale_of_contDiffOn` in every
order).

The proof cuts the fields off. A field regular on `ball (x n) (δ n)` agrees near every point of
`ball (x n) (δ n / 2)` with a field regular on `V`
(`ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed`). On each blown-up ball `ball 0 R` the
cut-off fields eventually agree with the original ones near every point, so they solve the same
equations at each blown-up point for all large `n`, and they satisfy the same bounds there. For the
finitely many remaining indices the bounds hold on the bounded ball by continuity. The theorem on
`V` applies to the cut-off fields. The radial gauge and the radial connection on `ball 0 R` only see
the connection on that ball (`Set.EqOn.radialGauge`, `Set.EqOn.radialConnection`), so on each ball
the fields in radial gauge eventually agree with those of the cut-off fields, and they converge to
the same limit.

## Main results

* `TauCeti.SeibergWitten.`
  `exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale_of_contDiffOn`: Taubes's
  compactness modulo gauge for blown-up solutions on balls whose blown-up radii tend to infinity.
* `TauCeti.SeibergWitten.`
  `exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale_of_contDiffOn`: the same
  in every order, with a smooth limit.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.2).
-/

public section

open CliffordAlgebra Filter Metric Module Set
open scoped Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} (hkl : 2 + 2 = finrank ℝ V)
  {ν κ : Type*} [Fintype ν] [Fintype κ]

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalRealRescalingBallCompactness : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

omit [Fintype κ] in
/-- The cut-off of the fields: fields regular on the balls `ball (x n) (δ n)` agree with fields
regular on `V` near `x n + h n • z` for every `z` in a blown-up ball `ball 0 R`, for all large `n`,
when the blown-up radii tend to infinity. So do the blown-up fields near `z`. -/
private theorem exists_contDiff_eventuallyEq_rescale {N N' : ℕ∞} {h δ : ℕ → ℝ}
    {x : ℕ → V} {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → κ → V → ℂ}
    (hδ : ∀ R, ∀ᶠ n in atTop, |h n| * R < δ n)
    (hb : ∀ n, ContDiffOn ℝ N (b n) (ball (x n) (δ n)))
    (hα : ∀ n j, ContDiffOn ℝ N' (α n j) (ball (x n) (δ n))) :
    ∃ (b' : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ) (α' : ℕ → κ → V → ℂ),
      (∀ n, ContDiff ℝ N (b' n)) ∧ (∀ n j, ContDiff ℝ N' (α' n j)) ∧
      ∀ R, ∀ᶠ n in atTop,
        (∀ z ∈ ball (0 : V) R,
          b' n =ᶠ[𝓝 (x n + h n • z)] b n ∧ ∀ j, α' n j =ᶠ[𝓝 (x n + h n • z)] α n j) ∧
        EqOn (fun z ↦ h n • b' n (x n + h n • z)) (fun z ↦ h n • b n (x n + h n • z)) (ball 0 R) ∧
        ∀ j, EqOn (fun z ↦ α' n j (x n + h n • z)) (fun z ↦ α n j (x n + h n • z)) (ball 0 R) := by
  -- Cut off near the closed half ball, which is empty when the radius is not positive.
  have hK (n : ℕ) : closedBall (x n) (δ n / 2) ∩ {_y | 0 < δ n} ⊆ ball (x n) (δ n) :=
    fun _ hy ↦ closedBall_subset_ball (half_lt_self hy.2) hy.1
  have hKc (n : ℕ) : IsClosed (closedBall (x n) (δ n / 2) ∩ {_y : V | 0 < δ n}) :=
    isClosed_closedBall.inter isClosed_const
  choose b' hb' _ _ hbb using fun n ↦
    (hb n).exists_contDiff_eventuallyEq_on_isClosed (hKc n) isOpen_ball (hK n)
  choose α' hα' _ _ hαα using fun n j ↦
    (hα n j).exists_contDiff_eventuallyEq_on_isClosed (hKc n) isOpen_ball (hK n)
  refine ⟨b', α', hb', hα', fun R ↦ ?_⟩
  filter_upwards [hδ (2 * R)] with n hn
  -- The point `x n + h n • z` lies in the closed half ball.
  have hz' (z : V) (hz : z ∈ ball (0 : V) R) :
      x n + h n • z ∈ closedBall (x n) (δ n / 2) ∩ {_y | 0 < δ n} := by
    rw [mem_ball_zero_iff] at hz
    have h₁ : |h n| * ‖z‖ ≤ |h n| * R := mul_le_mul_of_nonneg_left hz.le (abs_nonneg _)
    have h₂ : 0 ≤ |h n| * ‖z‖ := by positivity
    refine ⟨?_, show 0 < δ n by linarith⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    linarith
  exact ⟨fun z hz ↦ ⟨hbb n _ (hz' z hz), fun j ↦ hαα n j _ (hz' z hz)⟩,
    fun z hz ↦ by simp only [(hbb n _ (hz' z hz)).eq_of_nhds],
    fun j z hz ↦ (hαα n j _ (hz' z hz)).eq_of_nhds⟩

omit [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)] in
/-- Upper bounds on a ball for all large indices extend to all indices, for finitely many families
of continuous functions: the finitely many remaining functions are bounded on the bounded ball. -/
private theorem exists_forall_le_of_eventually [ProperSpace V] {ι : Type*} {s : Set ι}
    (hs : s.Finite) {g : ℕ → ι → V → ℝ} (hg : ∀ n, ∀ i ∈ s, Continuous (g n i)) {R : ℝ}
    (hA : ∃ A, ∀ᶠ n in atTop, ∀ i ∈ s, ∀ z ∈ ball (0 : V) R, g n i z ≤ A) :
    ∃ A, ∀ n, ∀ i ∈ s, ∀ z ∈ ball (0 : V) R, g n i z ≤ A := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  obtain ⟨A', hA'⟩ := ((finite_Iio N).prod hs).exists_forall_of_forall_exists
    (p := fun q A ↦ ∀ z ∈ ball (0 : V) R, g q.1 q.2 z ≤ A)
    (fun _ _ _ _ hab h z hz ↦ (h z hz).trans hab) fun q hq ↦
      let ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
        (hg q.1 q.2 hq.2).continuousOn
      ⟨C, fun z hz ↦ (Real.le_norm_self _).trans (hC z (ball_subset_closedBall hz))⟩
  refine ⟨max A A', fun n i hi z hz ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hA' (n, i) ⟨hn, hi⟩ z hz).trans (le_max_right _ _)
  · exact (hN n hn i hi z hz).trans (le_max_left _ _)

/-- The curvature bounds of finitely many orders `m ∈ s` pass, on every ball about the origin, from
blown-up connections `B n` holding for all large `n` to connections `B' n` that eventually agree
with them on that ball and whose curvature derivatives are continuous, for all `n`. -/
private theorem exists_forall_norm_iteratedFDeriv_extDeriv_le {s : Set ℕ} (hs : s.Finite)
    {B B' : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ}
    (hB' : ∀ n, ∀ m ∈ s, Continuous fun z ↦ ‖iteratedFDeriv ℝ m (extDeriv (B' n)) z‖)
    (hBB : ∀ R, ∀ᶠ n in atTop, EqOn (B' n) (B n) (ball 0 R))
    (hA : ∀ R, ∃ A, ∀ᶠ n in atTop, ∀ m ∈ s, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv (B n)) z‖ ≤ A) (R : ℝ) :
    ∃ A, ∀ n, ∀ m ∈ s, ∀ z ∈ ball (0 : V) R, ‖iteratedFDeriv ℝ m (extDeriv (B' n)) z‖ ≤ A := by
  obtain ⟨A, hA⟩ := hA R
  refine exists_forall_le_of_eventually hs hB' ⟨A, ?_⟩
  filter_upwards [hA, hBB R] with n hn hn' m hm z hz
  rw [((eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hn').extDeriv.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hn m hm z hz

omit [Fintype κ] in
/-- The bounds on the iterated covariant derivatives of finitely many orders `m ∈ s` pass, on every
ball about the origin, from blown-up pairs `(B n, A n)` holding for all large `n` to pairs
`(B' n, A' n)` that eventually agree with them on that ball and whose iterated covariant
derivatives are continuous, for all `n`. -/
private theorem exists_forall_norm_iteratedCovariantDeriv_le [Finite κ] {s : Set ℕ} (hs : s.Finite)
    {B B' : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {A A' : ℕ → κ → V → ℂ}
    (hA' : ∀ n j, ∀ m ∈ s, Continuous fun z ↦ ‖iteratedCovariantDeriv (B' n) (A' n j) m z‖)
    (hBA : ∀ R, ∀ᶠ n in atTop, EqOn (B' n) (B n) (ball 0 R) ∧ ∀ j, EqOn (A' n j) (A n j) (ball 0 R))
    (hC : ∀ R, ∃ C, ∀ᶠ n in atTop, ∀ j, ∀ m ∈ s, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (B n) (A n j) m z‖ ≤ C) (R : ℝ) :
    ∃ C, ∀ n j, ∀ m ∈ s, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (B' n) (A' n j) m z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hC R
  have hev : ∀ᶠ n in atTop, ∀ q ∈ (univ : Set κ) ×ˢ s, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (B' n) (A' n q.1) q.2 z‖ ≤ C := by
    filter_upwards [hC, hBA R] with n hn hn' q hq z hz
    have hz' := isOpen_ball.mem_nhds hz
    rw [((eventuallyEq_of_mem hz' hn'.1).iteratedCovariantDeriv
      (eventuallyEq_of_mem hz' (hn'.2 q.1)) q.2).eq_of_nhds]
    exact hn q.1 q.2 hq.2 z hz
  obtain ⟨C', hC'⟩ := exists_forall_le_of_eventually (finite_univ.prod hs)
    (g := fun n q z ↦ ‖iteratedCovariantDeriv (B' n) (A' n q.1) q.2 z‖)
    (fun n q hq ↦ hA' n q.1 q.2 hq.2) ⟨C, hev⟩
  exact ⟨C', fun n j m hm ↦ hC' n (j, m) ⟨mem_univ j, hm⟩⟩

/-- The large-parameter equations at a point only see the germs of the fields there: fields that
eventually agree near each blown-up point with solutions there solve the same equations there. -/
private theorem eventually_equations_of_eventuallyEq (e : ν → V) (w : κ → positiveHalfSpinors o ρ)
    (ω : ⋀[ℝ]^2 V) {h r : ℕ → ℝ} {x : ℕ → V} {b c : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {α γ : ℕ → κ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V}
    (hag : ∀ y, ∀ᶠ n in atTop,
      c n =ᶠ[𝓝 (x n + h n • y)] b n ∧ ∀ j, γ n j =ᶠ[𝓝 (x n + h n • y)] α n j)
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y)) :
    (∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (c n) (γ n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0) ∧
    ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (c n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (c n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, γ n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · filter_upwards [hD y, hag y] with n hn ⟨hcn, hγn⟩
    have hcd (j : κ) : covariantDeriv (c n) (γ n j) (x n + h n • y) =
        covariantDeriv (b n) (α n j) (x n + h n • y) := by
      ext v
      rw [covariantDeriv_apply, covariantDeriv_apply, (hγn j).fderiv_eq, (hγn j).eq_of_nhds,
        hcn.eq_of_nhds]
    simpa only [hcd] using hn
  · filter_upwards [hF y, hag y] with n hn ⟨hcn, hγn⟩
    simpa only [hcn.extDeriv_eq, (hγn _).eq_of_nhds] using hn

omit [Fact (finrank ℝ V = 4)] in
/-- The transfer of the convergence in radial gauge: if on every ball about the origin two
families of blown-up pairs eventually agree, then along any subsequence the iterated derivatives of
their radial connections, and of their sections in radial gauge, converge to the same limits. -/
private theorem tendstoLocallyUniformly_radialGauge_congr {B B' : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {A A' : ℕ → κ → V → ℂ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hBA : ∀ R, ∀ᶠ n in atTop, EqOn (B' n) (B n) (ball 0 R) ∧ ∀ j, EqOn (A' n j) (A n j) (ball 0 R))
    (m : ℕ) {b₀ : V → V [×m]→L[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ)} {α₀ : V → V [×m]→L[ℝ] (κ → ℂ)} :
    (TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m (radialConnection 0 (B' (φ n)))) b₀
        atTop →
      TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m (radialConnection 0 (B (φ n)))) b₀
        atTop) ∧
    (TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (fun z j ↦ radialGauge 0 (B' (φ n)) z * A' (φ n) j z)) α₀ atTop →
      TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (fun z j ↦ radialGauge 0 (B (φ n)) z * A (φ n) j z)) α₀ atTop) := by
  -- Each point has a ball about the origin as a neighbourhood, star-shaped about the origin.
  have hnhds (z : V) : ball (0 : V) (‖z‖ + 1) ∈ 𝓝[univ] z :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by simp))
  have hstar (R : ℝ) (hR : 0 < R) : StarConvex ℝ (0 : V) (ball 0 R) :=
    (convex_ball 0 R).starConvex (mem_ball_self hR)
  refine ⟨fun hc ↦ tendstoLocallyUniformlyOn_univ.1 ((tendstoLocallyUniformlyOn_univ.2 hc)
      |>.congr_eventually_eqOn fun z _ ↦ ⟨_, hnhds z, ?_⟩),
    fun hc ↦ tendstoLocallyUniformlyOn_univ.1 ((tendstoLocallyUniformlyOn_univ.2 hc)
      |>.congr_eventually_eqOn fun z _ ↦ ⟨_, hnhds z, ?_⟩)⟩
  · filter_upwards [hφ.eventually (hBA (‖z‖ + 1))] with n hn
    -- Functions agreeing on an open ball have the same iterated derivatives there.
    exact fun y hy ↦ ((eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
      (hn.1.radialConnection (hstar _ (by positivity)) isOpen_ball)).iteratedFDeriv ℝ m).eq_of_nhds
  · filter_upwards [hφ.eventually (hBA (‖z‖ + 1))] with n hn
    have hU : EqOn (fun z j ↦ radialGauge 0 (B' (φ n)) z * A' (φ n) j z)
        (fun z j ↦ radialGauge 0 (B (φ n)) z * A (φ n) j z) (ball 0 (‖z‖ + 1)) :=
      fun y hy ↦ funext fun j ↦ by
        simp only [hn.1.radialGauge (hstar _ (by positivity)) hy, hn.2 j hy]
    exact fun y hy ↦
      ((eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hU).iteratedFDeriv ℝ m).eq_of_nhds

/-- **Taubes's compactness modulo gauge for blown-up solutions on balls.** Let `(b n, ∑ⱼ αₙⱼ wⱼ)`
be fields on the balls `ball (x n) (δ n)` of `V`, the connection forms of class `C^(k+2)` and the
spinor coefficients of class `C^(l+1)` there, with `1 ≤ k` and `1 ≤ l ≤ k + 1`, and let
`h n ^ 2 * r n = 1 / 2`. Blow them up by `h n` about `x n`: `Bₙ z = h n • b n (x n + h n • z)`,
`Aₙⱼ z = αₙⱼ (x n + h n • z)`, and suppose the blown-up radii `δ n / |h n|` tend to infinity, in the
form `∀ R, ∀ᶠ n, |h n| * R < δ n`. Suppose that

* at each point `y`, for all large `n`, the fields solve the large-parameter equations
  `∑ₖ ∑ⱼ (∇_{b n} αₙⱼ)(eₖ) c(eₖ) wⱼ = 0`, `F + ⋆F = (r n / 4) ω - q(√(r n) ∑ⱼ αₙⱼ wⱼ) - η n` at
  `x n + h n • y`, with blown-up forcing `h n ^ 2 • η n (x n + h n • y) → 0`;
* on every ball about the origin, for all large `n`, the derivatives of order at most `k + 1` of the
  blown-up curvatures `dBₙ` and the iterated covariant derivatives `∇ʲ_{Bₙ} Aₙⱼ` of order at most
  `l + 1` are bounded uniformly in `n` and `j`.

Then along a subsequence the blown-up fields in radial gauge centred at the origin converge on all
of `V`: the radial connections `K (dBₙ)` with their derivatives of order at most `k`, and the
transformed sections `(uₙ Aₙⱼ)ⱼ`, `uₙ = exp (i K Bₙ)`, with their derivatives of order at most `l`,
locally uniformly. The limit `(b', α')` is of class `Cᵏ × Cˡ` and solves the unforced flat limiting
equations `∑ₖ ∑ⱼ (∇_{b'} α'ⱼ)(eₖ) c(eₖ) wⱼ = 0`, `F + ⋆F = ω / 8 - q(∑ⱼ α'ⱼ wⱼ) / 2` everywhere. -/
theorem exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale_of_contDiffOn (e : ν → V)
    (w : κ → positiveHalfSpinors o ρ) (ω : ⋀[ℝ]^2 V) {h r δ : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → κ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V} {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ k + 1) (hr : ∀ n, h n ^ 2 * r n = 1 / 2)
    (hδ : ∀ R, ∀ᶠ n in atTop, |h n| * R < δ n)
    (hb : ∀ n, ContDiffOn ℝ (k + 2) (b n) (ball (x n) (δ n)))
    (hα : ∀ n j, ContDiffOn ℝ (l + 1) (α n j) (ball (x n) (δ n)))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ R, ∃ A, ∀ᶠ n in atTop, ∀ m ≤ k + 1, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ R, ∃ C, ∀ᶠ n in atTop, ∀ j, ∀ m ≤ l + 1, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (α' : V → κ → ℂ),
      ContDiff ℝ k b' ∧ ContDiff ℝ l α' ∧
      (∀ m ≤ k, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (radialConnection 0 fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m b') atTop) ∧
      (∀ m ≤ l, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (fun z j ↦ radialGauge 0 (fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)) z *
          α (φ n) j (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m α') atTop) ∧
      ∀ y, ∑ i, ∑ j, covariantDeriv b' (fun z ↦ α' z j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0 ∧
        (alternatingFormEquiv V 2).symm (-extDeriv b' y) +
            o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b' y)) =
          (8⁻¹ : ℝ) • ω -
            (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α' y j • w j) : ⋀[ℝ]^2 V) := by
  obtain ⟨c, γ, hc, hγ, hag⟩ := exists_contDiff_eventuallyEq_rescale (V := V) (κ := κ) (h := h)
    (x := x) (b := b) (α := α) (N := ((k + 2 : ℕ) : ℕ∞)) (N' := ((l + 1 : ℕ) : ℕ∞)) hδ
    (fun n ↦ by exact_mod_cast hb n) (fun n j ↦ by exact_mod_cast hα n j)
  replace hc (n : ℕ) : ContDiff ℝ (k + 2) (c n) := by exact_mod_cast hc n
  replace hγ (n : ℕ) (j : κ) : ContDiff ℝ (l + 1) (γ n j) := by exact_mod_cast hγ n j
  -- The cut-off fields solve the equations at each blown-up point for all large `n`.
  obtain ⟨hD', hF'⟩ := eventually_equations_of_eventuallyEq hkl e w ω
    (fun y ↦ (hag (‖y‖ + 1)).mono fun n hn ↦ hn.1 y (by simp)) hD hF
  -- The blown-up cut-off fields have the regularity of the cut-off fields, so they satisfy the
  -- bounds on every ball for all `n`.
  have hdil (n : ℕ) : ContDiff ℝ ⊤ fun z : V ↦ x n + h n • z :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  have hC (n : ℕ) : ContDiff ℝ (k + 2) fun z ↦ h n • c n (x n + h n • z) :=
    ((hc n).comp ((hdil n).of_le le_top)).const_smul (h n)
  have hG (n : ℕ) (j : κ) : ContDiff ℝ (l + 1) fun z ↦ γ n j (x n + h n • z) :=
    (hγ n j).comp ((hdil n).of_le le_top)
  have hBA (R : ℝ) := (hag R).mono fun n hn ↦ hn.2
  obtain ⟨φ, hφ, b', α', hb', hα', hconv, hconvα, hflat⟩ :=
    exists_strictMono_tendstoLocallyUniformly_radialGauge_rescale hkl e w ω hk hl hlk hr hc hγ hD'
      hF' hη
      (exists_forall_norm_iteratedFDeriv_extDeriv_le (finite_Iic (k + 1))
        (fun n m hm ↦ ((contDiff_extDeriv (r := (k + 1 : ℕ)) (hC n)
          (by exact_mod_cast (show k + 1 + 1 ≤ k + 2 by omega))).continuous_iteratedFDeriv
            (by exact_mod_cast mem_Iic.1 hm)).norm)
        (fun R ↦ (hBA R).mono fun n hn ↦ hn.1) hFb)
      (exists_forall_norm_iteratedCovariantDeriv_le (finite_Iic (l + 1))
        (fun n j m hm ↦ (contDiff_iteratedCovariantDeriv (m := 0)
          ((hG n j).of_le (by exact_mod_cast (show m + 0 ≤ l + 1 from mem_Iic.1 hm)))
          ((hC n).of_le (by exact_mod_cast (show m + 0 - 1 ≤ k + 2 by
            have := mem_Iic.1 hm
            omega)))).continuous.norm)
        hBA hcov)
  exact ⟨φ, hφ, b', α', hb', hα',
    fun m hm ↦ (tendstoLocallyUniformly_radialGauge_congr hφ.tendsto_atTop hBA m
      (α₀ := iteratedFDeriv ℝ m α')).1 (hconv m hm),
    fun m hm ↦ (tendstoLocallyUniformly_radialGauge_congr hφ.tendsto_atTop hBA m
      (b₀ := iteratedFDeriv ℝ m b')).2 (hconvα m hm),
    hflat⟩

/-- **Smooth compactness modulo gauge for blown-up solutions on balls.** Let `(b n, ∑ⱼ αₙⱼ wⱼ)` be
fields smooth on the balls `ball (x n) (δ n)` of `V`, with `h n ^ 2 * r n = 1 / 2`, blown up by
`h n` about `x n`: `Bₙ z = h n • b n (x n + h n • z)`, `Aₙⱼ z = αₙⱼ (x n + h n • z)`, and suppose
the blown-up radii `δ n / |h n|` tend to infinity, in the form `∀ R, ∀ᶠ n, |h n| * R < δ n`.
Suppose that

* at each point `y`, for all large `n`, the fields solve the large-parameter equations
  `∑ₖ ∑ⱼ (∇_{b n} αₙⱼ)(eₖ) c(eₖ) wⱼ = 0`, `F + ⋆F = (r n / 4) ω - q(√(r n) ∑ⱼ αₙⱼ wⱼ) - η n` at
  `x n + h n • y`, with blown-up forcing `h n ^ 2 • η n (x n + h n • y) → 0`;
* for every order `m` and on every ball about the origin, for all large `n`, the derivatives of
  order `m` of the blown-up curvatures `dBₙ` and the iterated covariant derivatives `∇ᵐ_{Bₙ} Aₙⱼ`
  are bounded uniformly in `n` and `j`.

Then along one subsequence the blown-up fields in radial gauge centred at the origin converge on
all of `V` in every order: the radial connections `K (dBₙ)` and the transformed sections
`(uₙ Aₙⱼ)ⱼ`, `uₙ = exp (i K Bₙ)`, with their derivatives of every order, locally uniformly. The
limit `(b', α')` is smooth and solves the unforced flat limiting equations
`∑ₖ ∑ⱼ (∇_{b'} α'ⱼ)(eₖ) c(eₖ) wⱼ = 0`, `F + ⋆F = ω / 8 - q(∑ⱼ α'ⱼ wⱼ) / 2` everywhere. -/
theorem exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale_of_contDiffOn
    (e : ν → V) (w : κ → positiveHalfSpinors o ρ) (ω : ⋀[ℝ]^2 V) {h r δ : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ℕ → κ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V}
    (hr : ∀ n, h n ^ 2 * r n = 1 / 2) (hδ : ∀ R, ∀ᶠ n in atTop, |h n| * R < δ n)
    (hb : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (b n) (ball (x n) (δ n)))
    (hα : ∀ n j, ContDiffOn ℝ (⊤ : ℕ∞) (α n j) (ball (x n) (δ n)))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i, ∑ j,
      covariantDeriv (b n) (α n j) (x n + h n • y) (e i) • ρ (ι Q (e i)) (w j : W) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • ω - (quadraticTwoForm o ρ hkl
          (((√(r n) : ℝ) : ℂ) • ∑ j, α n j (x n + h n • y) • w j) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ m R, ∃ A, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcov : ∀ m R, ∃ C, ∀ᶠ n in atTop, ∀ j, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n j (x n + h n • z)) m z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (α' : V → κ → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) b' ∧ ContDiff ℝ (⊤ : ℕ∞) α' ∧
      (∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (radialConnection 0 fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m b') atTop) ∧
      (∀ m, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ m
        (fun z j ↦ radialGauge 0 (fun z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)) z *
          α (φ n) j (x (φ n) + h (φ n) • z)))
          (iteratedFDeriv ℝ m α') atTop) ∧
      ∀ y, ∑ i, ∑ j, covariantDeriv b' (fun z ↦ α' z j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0 ∧
        (alternatingFormEquiv V 2).symm (-extDeriv b' y) +
            o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b' y)) =
          (8⁻¹ : ℝ) • ω -
            (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (∑ j, α' y j • w j) : ⋀[ℝ]^2 V) := by
  obtain ⟨c, γ, hc, hγ, hag⟩ := exists_contDiff_eventuallyEq_rescale (V := V) (κ := κ) (h := h)
    (x := x) (b := b) (α := α) hδ hb hα
  -- The cut-off fields solve the equations at each blown-up point for all large `n`.
  obtain ⟨hD', hF'⟩ := eventually_equations_of_eventuallyEq hkl e w ω
    (fun y ↦ (hag (‖y‖ + 1)).mono fun n hn ↦ hn.1 y (by simp)) hD hF
  -- The blown-up cut-off fields are smooth, so they satisfy the bounds on every ball for all `n`.
  have hdil (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) fun z : V ↦ x n + h n • z :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  have hC (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ h n • c n (x n + h n • z) :=
    ((hc n).comp (hdil n)).const_smul (h n)
  have hBA (R : ℝ) := (hag R).mono fun n hn ↦ hn.2
  have hFb' (m : ℕ) (R : ℝ) : ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • c n (x n + h n • z)) z‖ ≤ A := by
    obtain ⟨A, hA⟩ := exists_forall_norm_iteratedFDeriv_extDeriv_le (finite_singleton m)
      (fun n _ _ ↦ ((contDiff_extDeriv (r := (⊤ : ℕ∞)) (hC n) (by simp)).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).norm)
      (fun R ↦ (hBA R).mono fun n hn ↦ hn.1)
      (fun R ↦ (hFb m R).imp fun A hA ↦ hA.mono fun n hn m' hm' ↦ by
        rw [mem_singleton_iff.1 hm']
        exact hn) R
    exact ⟨A, fun n ↦ hA n m rfl⟩
  have hcov' (m : ℕ) (R : ℝ) : ∃ C, ∀ n j, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • c n (x n + h n • z))
        (fun z ↦ γ n j (x n + h n • z)) m z‖ ≤ C := by
    obtain ⟨C, hC'⟩ := exists_forall_norm_iteratedCovariantDeriv_le (finite_singleton m)
      (fun n j m' _ ↦ (contDiff_iteratedCovariantDeriv (m := 0)
        (contDiff_infty.1 ((hγ n j).comp (hdil n)) _) (contDiff_infty.1 (hC n) _)).continuous.norm)
      hBA (fun R ↦ (hcov m R).imp fun C hC ↦ hC.mono fun n hn j m' hm' ↦ by
        rw [mem_singleton_iff.1 hm']
        exact hn j) R
    exact ⟨C, fun n j ↦ hC' n j m rfl⟩
  obtain ⟨φ, hφ, b', α', hb', hα', hconv, hconvα, hflat⟩ :=
    exists_strictMono_contDiff_tendstoLocallyUniformly_radialGauge_rescale hkl e w ω hr hc hγ hD'
      hF' hη hFb' hcov'
  exact ⟨φ, hφ, b', α', hb', hα',
    fun m ↦ (tendstoLocallyUniformly_radialGauge_congr hφ.tendsto_atTop hBA m
      (α₀ := iteratedFDeriv ℝ m α')).1 (hconv m),
    fun m ↦ (tendstoLocallyUniformly_radialGauge_congr hφ.tendsto_atTop hBA m
      (b₀ := iteratedFDeriv ℝ m b')).2 (hconvα m),
    hflat⟩

end TauCeti.SeibergWitten
