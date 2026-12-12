/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Comp
public import TauCeti.Topology.Compactification.OnePoint.Nhds
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Colliding marked points, ghost components and marks on bubbles

In Gromov compactness for maps with marked points, two or more marked points of the domain may
converge to the same point `z₀`. If the maps themselves converge near `z₀`, nothing bubbles off
there, but the marked points must still be kept apart in the limit: they move onto a new
component of the domain, attached at `z₀`, on which the limit map is constant. This *ghost
component* is found by rescaling at the colliding marks, and this file proves the two facts that
describe it.

* **The rescaled maps converge to a constant.** Let `u i` converge locally uniformly near `z₀` to
  a map `v` continuous at `z₀`, and rescale at centres `c i → z₀` by scales `ε i → 0` to the maps
  `w ↦ u i (c i + ε i • w)`. These converge to the constant map at `v z₀`, uniformly on bounded
  sets (`TendstoLocallyUniformlyOn.tendstoUniformlyOn_comp_add_smul`), hence locally uniformly on
  the whole domain (`TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul`); these
  general facts live in `TauCeti.Topology.UniformSpace.LocallyUniformConvergence`. The
  target is any uniform space, such as a manifold read through an embedding into a normed space.
  If the derivatives of `u i` are bounded near `z₀`, the derivatives of the rescaled maps are `ε i`
  times them and converge uniformly on bounded sets to `0`
  (`TauCeti.tendstoUniformlyOn_fderiv_comp_add_smul_zero`).
* **Rescaling by the spread of the marks separates them.** Let finitely many marks `z k n`
  converge to `z₀`, two of them, `z k₀ n` and `z k₁ n`, distinct for every `n`. Rescale at the
  centre `z k₀ n` by the spread `ε n = max_k ‖z k n - z k₀ n‖ > 0`, which tends to `0`. The
  rescaled marks `(ε n)⁻¹ • (z k n - z k₀ n)` lie in the closed unit ball, and, in a proper (for
  instance finite dimensional) domain, along a subsequence they converge to points `ζ k` with
  `ζ k₀ = 0` and `‖ζ k‖ = 1` for some `k` (`TauCeti.exists_strictMono_tendsto_smul_sub`). So the
  limit marks occupy at least two distinct points of the ghost component, which with its node at
  infinity has at least three special points and is stable. Marks with equal limits `ζ k` collide
  again on the ghost component, and the construction repeats there, giving a tree of ghost
  components.

Both together give one level of the ghost tree at a collision point
(`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_smul`). This is
the counterpart, for marked points, of rescaling at a point where the derivatives blow up
(`TauCeti.exists_tendsto_norm_fderiv_rescale_le`), which produces a nonconstant bubble instead.

**Marks at a bubbling point.** Where the derivatives blow up, the marks converging there are
distributed over the bubble tree. A level of the tree is given by rescaling the maps at centres
`c n` by scales `ε n`, the maps `w ↦ u n (c n + ε n • w)` converging locally uniformly off the
finitely many bubbling points of the level; each mark `z k n` is read in the coordinate of the
level, `(ε n)⁻¹ • (z k n - c n)`.

* Along a subsequence every rescaled mark converges in the one-point compactification of the
  domain, the Riemann sphere of the level when the domain is the plane
  (`TendstoLocallyUniformlyOn.exists_strictMono_tendsto_coe_inv_smul_sub`). A mark whose limit
  `w` is not a bubbling point lies on the level there: its images converge to the value of the
  limit map at `w` (`TendstoLocallyUniformlyOn.tendsto_comp_of_tendsto_inv_smul_sub`). A mark
  whose limit is the point at infinity escapes every bounded set of the level
  (`TauCeti.tendsto_coe_infty_iff_tendsto_cobounded`) and leaves it towards the level below.
  Marks whose limit is a bubbling point are not treated here.
* Marks with the same limit on the level, away from its bubbling points, collide there, and are
  separated by a constant ghost component attached to the level at that point, found by rescaling
  the level once more at the marks
  (`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`). The
  ghost is a rescaling of the original maps at a mark by the product of the two scales.

**Marks in a neck.** The marks that leave a level through infinity but still converge to the
bubbling point below lie in the neck between the two levels, the annuli `K εₙ ≤ ‖w - sₙ‖ ≤ r`
around the centres `sₙ` of the level, of scales `εₙ`. Where the neck estimates hold, that is, for
every `η > 0` some such neck is eventually mapped into the `η`-neighbourhood of the node `p`, the
neck is placed as follows.

* The maps converge to `p` uniformly on annuli `aₙ ≤ ‖w - sₙ‖ ≤ bₙ` with `aₙ / εₙ → ∞` and
  `bₙ → 0` (`TauCeti.eventually_forall_dist_lt_of_neck`). So a mark in the neck has images
  converging to `p` (`TauCeti.tendsto_comp_of_neck`).
* Read at any intermediate scale `τₙ`, with `τₙ / εₙ → ∞` and `τₙ → 0`, the maps converge to the
  constant map at `p`, locally uniformly off `0`
  (`TauCeti.tendstoLocallyUniformlyOn_comp_add_smul_of_neck`): a constant ghost component with
  nodes at `0`, towards the level, and at infinity, towards the level below.
* Finitely many marks in the neck, rescaled at the centres by their spread, converge along a
  subsequence to points of the closed unit ball, at least one on the unit sphere, and the spread is
  then such an intermediate scale
  (`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck`). So the marks sit
  on a stable ghost component in the neck. Marks whose limit is `0` lie deeper in the neck, where
  the construction repeats.

## Main results

* `TauCeti.tendstoUniformlyOn_fderiv_comp_add_smul_zero`: under a derivative bound, the
  derivatives of the rescaled maps converge uniformly on bounded sets to `0`.
* `TauCeti.exists_strictMono_tendsto_smul_sub`: marks rescaled by their spread converge, along a
  subsequence, to at least two distinct points.
* `TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_smul`: the ghost
  component at a collision of marks.
* `TendstoLocallyUniformlyOn.tendsto_comp_of_tendsto_inv_smul_sub`: a mark converging to a point
  of a level that is not a bubbling point has images converging to the value of the level there.
* `TendstoLocallyUniformlyOn.exists_strictMono_tendsto_coe_inv_smul_sub`: the marks at a level of
  the bubble tree converge, along a subsequence, in the one-point compactification of its domain.
* `TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`: the
  ghost component at marks colliding on a level of the bubble tree.
* `TauCeti.tendsto_comp_of_neck`: a mark in a neck has images converging to the node.
* `TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck`: the ghost component
  carrying the marks in a neck.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 5.3 (Gromov convergence of stable maps with marked
  points) and the proof of Theorem 5.3.1, where colliding marked points create ghost bubbles.
-/

public section

open Bornology Filter Function Metric Set Topology Uniformity

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {c : ι → E} {z₀ : E} {B : Set E}

namespace TauCeti

section Field

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {ε : ι → 𝕜}

/-- **The derivatives of maps rescaled at a point tend to zero.** Let the derivatives of `u i`
be bounded by `M` on a ball about `z₀`, eventually. For centres `c i → z₀` and scales `ε i → 0`,
the derivatives of the rescaled maps `w ↦ u i (c i + ε i • w)`, which are `ε i` times those of
`u i`, converge to `0`, uniformly on every bounded set. -/
theorem tendstoUniformlyOn_fderiv_comp_add_smul_zero {u : ι → E → F} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ᶠ i in l, ∀ z ∈ ball z₀ r, ‖fderiv 𝕜 (u i) z‖ ≤ M) (hc : Tendsto c l (𝓝 z₀))
    (hε : Tendsto ε l (𝓝 0)) (hB : IsBounded B) :
    TendstoUniformlyOn (fun i w ↦ fderiv 𝕜 (fun w' ↦ u i (c i + ε i • w')) w) 0 l B := by
  -- The rescaled points eventually lie in the ball where the derivatives are bounded.
  have hin : ∀ᶠ i in l, ∀ w ∈ B, c i + ε i • w ∈ ball z₀ r :=
    eventually_prod_principal_iff.1
      (hc.add_smul_prod_principal hε hB (ball_mem_nhds z₀ hr))
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hsmall : ∀ᶠ i in l, ‖ε i‖ * max M 0 < δ := by
    have h := hε.norm.mul_const (max M 0)
    rw [norm_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds hδ)
  filter_upwards [hM, hin, hsmall] with i hM hin hsmall w hw
  rw [Pi.zero_apply, dist_zero_left, fderiv_comp_add_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left ((hM _ (hin w hw)).trans (le_max_left M 0))
    (norm_nonneg _)).trans_lt hsmall

end Field

variable [NormedSpace ℝ E]

/-- **Colliding marks rescaled by their spread.** Let finitely many sequences of points `z k n` of
a proper (for instance finite dimensional) space converge to the same point `z₀`, with
`z k₁ n ≠ z k₀ n` for every `n`. Let `ε n > 0` be their spread `max_k ‖z k n - z k₀ n‖`, which
tends to `0`. Then along a subsequence the rescaled points `(ε n)⁻¹ • (z k n - z k₀ n)` converge
to points `ζ k` of the closed unit ball with `ζ k₀ = 0` and `‖ζ k‖ = 1` for some `k`. So the
rescaled points do not all come together in the limit. -/
theorem exists_strictMono_tendsto_smul_sub [ProperSpace E] {κ : Type*} [Finite κ]
    {z : κ → ℕ → E} {k₀ k₁ : κ} (hz : ∀ k, Tendsto (z k) atTop (𝓝 z₀))
    (hne : ∀ n, z k₁ n ≠ z k₀ n) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → E, ζ k₀ = 0 ∧ (∀ k, ‖ζ k‖ ≤ 1) ∧
        (∃ k, ‖ζ k‖ = 1) ∧
        ∀ k, Tendsto (fun n ↦ (ε (φ n))⁻¹ • (z k (φ n) - z k₀ (φ n))) atTop (𝓝 (ζ k)) := by
  cases nonempty_fintype κ
  have : Nonempty κ := ⟨k₀⟩
  set ε : ℕ → ℝ := fun n ↦ ⨆ k, ‖z k n - z k₀ n‖
  have hle (n : ℕ) (k : κ) : ‖z k n - z k₀ n‖ ≤ ε n :=
    le_ciSup (f := fun k ↦ ‖z k n - z k₀ n‖) (Set.finite_range _).bddAbove k
  have hpos (n : ℕ) : 0 < ε n := (norm_pos_iff.2 (sub_ne_zero.2 (hne n))).trans_le (hle n k₁)
  -- The spread is squeezed between `0` and the sum of the distances, which tends to `0`.
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ k, ‖z k n - z k₀ n‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦ ((hz k).sub (hz k₀)).norm
    refine squeeze_zero (fun n ↦ (hpos n).le) (fun n ↦ ?_) hsum
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ ‖z k n - z k₀ n‖)
    rw [show ε n = ‖z k n - z k₀ n‖ from hk.symm]
    exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (z k n - z k₀ n)) (Finset.mem_univ k)
  -- The rescaled points lie in the closed unit ball, and one of them on the unit sphere.
  set y : ℕ → κ → E := fun n k ↦ (ε n)⁻¹ • (z k n - z k₀ n)
  have hnorm (n : ℕ) (k : κ) : ‖y n k‖ = ‖z k n - z k₀ n‖ / ε n := by
    simp [y, norm_smul, abs_of_pos (hpos n), div_eq_inv_mul]
  have hy (n : ℕ) : y n ∈ Set.pi univ fun _ ↦ closedBall (0 : E) 1 := fun k _ ↦ by
    rw [mem_closedBall_zero_iff, hnorm, div_le_one (hpos n)]
    exact hle n k
  obtain ⟨ζ, hζ, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).tendsto_subseq hy
  have hlim' (k : κ) : Tendsto (fun n ↦ y (φ n) k) atTop (𝓝 (ζ k)) := tendsto_pi_nhds.1 hlim k
  refine ⟨ε, hpos, hε, φ, hφ, ζ, ?_, fun k ↦ mem_closedBall_zero_iff.1 (hζ k trivial), ?_, hlim'⟩
  · exact tendsto_nhds_unique (hlim' k₀) (by simp [y])
  -- Some mark attains the spread for infinitely many `n`, and its limit lies on the unit sphere.
  have hfreq : ∃ᶠ n in atTop, ∃ k, ‖y (φ n) k‖ = 1 := Eventually.frequently <|
    Eventually.of_forall fun n ↦ by
      obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ ‖z k (φ n) - z k₀ (φ n)‖)
      exact ⟨k, by rw [hnorm, hk, div_self (hpos _).ne']⟩
  obtain ⟨k, hk⟩ := frequently_exists.1 hfreq
  exact ⟨k, mem_sphere_zero_iff_norm.1 (isClosed_sphere.mem_of_frequently_of_tendsto
    (hk.mono fun n hn ↦ mem_sphere_zero_iff_norm.2 hn) (hlim' k))⟩

end TauCeti

namespace TendstoLocallyUniformlyOn

variable {X : Type*} [UniformSpace X] [NormedSpace ℝ E] {v : E → X} {U : Set E}

/-- **The ghost component at colliding marks.** Let `u n` converge locally uniformly on a
neighbourhood `U` of `z₀` to a map `v` continuous at `z₀`, and let finitely many marks `z k n` of a
proper (for instance finite dimensional) domain converge to `z₀`, with `z k₁ n ≠ z k₀ n` for
every `n`. Then there are scales `ε n > 0` tending to `0` and a subsequence along which

* the marks rescaled at `z k₀ n` by `ε n` converge to points `ζ k` of the closed unit ball, with
  `ζ k₀ = 0` and `‖ζ k‖ = 1` for some `k`, so at least two distinct points;
* the maps rescaled in the same way, `w ↦ u n (z k₀ n + ε n • w)`, converge locally uniformly to
  the constant map at `v z₀`.

So the limit is a constant ghost component carrying the marks at at least two distinct points. -/
theorem exists_strictMono_tendstoLocallyUniformly_comp_add_smul [ProperSpace E]
    {u : ℕ → E → X} {κ : Type*} [Finite κ] {z : κ → ℕ → E} {k₀ k₁ : κ}
    (hu : TendstoLocallyUniformlyOn u v atTop U) (hU : U ∈ 𝓝 z₀) (hv : ContinuousAt v z₀)
    (hz : ∀ k, Tendsto (z k) atTop (𝓝 z₀)) (hne : ∀ n, z k₁ n ≠ z k₀ n) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → E, ζ k₀ = 0 ∧ (∀ k, ‖ζ k‖ ≤ 1) ∧
        (∃ k, ‖ζ k‖ = 1) ∧
        (∀ k, Tendsto (fun n ↦ (ε (φ n))⁻¹ • (z k (φ n) - z k₀ (φ n))) atTop (𝓝 (ζ k))) ∧
        TendstoLocallyUniformly (fun n w ↦ u (φ n) (z k₀ (φ n) + ε (φ n) • w))
          (fun _ ↦ v z₀) atTop := by
  obtain ⟨ε, hpos, hε, φ, hφ, ζ, hζ₀, hζ, hζ₁, hlim⟩ :=
    TauCeti.exists_strictMono_tendsto_smul_sub hz hne
  refine ⟨ε, hpos, hε, φ, hφ, ζ, hζ₀, hζ, hζ₁, hlim, ?_⟩
  -- Along the subsequence the maps still converge locally uniformly.
  exact (hu.comp_tendsto hφ.tendsto_atTop).tendstoLocallyUniformly_comp_add_smul hU hv
    ((hz k₀).comp hφ.tendsto_atTop) (hε.comp hφ.tendsto_atTop)

/-- **A mark on a bubble.** Let the maps `u n` rescaled at centres `c n` by nonzero scales `ε n`,
`w ↦ u n (c n + ε n • w)`, converge locally uniformly on a neighbourhood `U` of `w₀` to a map `v`
continuous at `w₀`, as near a point of a level of the bubble tree that is not a bubbling point of
that level. If marks `z n`, read in the rescaled coordinate `(ε n)⁻¹ • (z n - c n)`, converge to
`w₀`, then their images `u n (z n)` converge to `v w₀`: the mark lies on the level at `w₀`. -/
theorem tendsto_comp_of_tendsto_inv_smul_sub {u : ι → E → X} {ε : ι → ℝ} {z : ι → E}
    {w₀ : E} (hu : TendstoLocallyUniformlyOn (fun n w ↦ u n (c n + ε n • w)) v l U)
    (hU : U ∈ 𝓝 w₀) (hv : ContinuousAt v w₀) (hε : ∀ᶠ n in l, ε n ≠ 0)
    (hz : Tendsto (fun n ↦ (ε n)⁻¹ • (z n - c n)) l (𝓝 w₀)) :
    Tendsto (fun n ↦ u n (z n)) l (𝓝 (v w₀)) := by
  refine (hu.tendsto_comp hv.continuousWithinAt (mem_of_mem_nhds hU)
    (by rwa [nhdsWithin_eq_nhds.2 hU])).congr' ?_
  filter_upwards [hε] with n hn
  rw [smul_inv_smul₀ hn, add_sub_cancel]

/-- **The marks at a level of the bubble tree.** Let the maps `u n` rescaled at centres `c n` by
nonzero scales `ε n`, `w ↦ u n (c n + ε n • w)`, converge locally uniformly on an open set `U` of
a proper (for instance finite dimensional) domain to a map `v` continuous on `U`, as off the finite
set of bubbling points of a level of the bubble tree, and let finitely many marks `z k n` be
given. Then along a subsequence every mark, read in the rescaled coordinate
`(ε n)⁻¹ • (z k n - c n)`, converges to a point `ζ k` of the one-point compactification of the
domain, the Riemann sphere of the level when the domain is the plane, and

* if `ζ k` is a point `w` of `U`, the images `u n (z k n)` converge to `v w`, so the mark lies on
  the level at `w`;
* if `ζ k = ∞`, the rescaled marks escape every bounded set
  (`TauCeti.tendsto_coe_infty_iff_tendsto_cobounded`), so the mark leaves the level through its
  point at infinity, towards the level below.

The theorem gives no information about a limit `ζ k` that is a point outside `U`.

Marks with the same limit in `U` collide on the level, and are separated by a ghost component
there (`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`). -/
theorem exists_strictMono_tendsto_coe_inv_smul_sub [ProperSpace E] {u : ℕ → E → X}
    {c : ℕ → E} {ε : ℕ → ℝ} {κ : Type*} [Finite κ] (z : κ → ℕ → E)
    (hu : TendstoLocallyUniformlyOn (fun n w ↦ u n (c n + ε n • w)) v atTop U) (hU : IsOpen U)
    (hv : ContinuousOn v U) (hε : ∀ n, ε n ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → OnePoint E,
      (∀ k, Tendsto (fun n ↦ (((ε (φ n))⁻¹ • (z k (φ n) - c (φ n)) : E) : OnePoint E)) atTop
        (𝓝 (ζ k))) ∧
      ∀ k, ∀ w ∈ U, ζ k = w → Tendsto (fun n ↦ u (φ n) (z k (φ n))) atTop (𝓝 (v w)) := by
  -- The rescaled marks lie in the compact, first countable space `κ → OnePoint E`.
  obtain ⟨ζ, -, φ, hφ, hlim⟩ := (isCompact_univ (X := κ → OnePoint E)).tendsto_subseq
    (x := fun n k ↦ (((ε n)⁻¹ • (z k n - c n) : E) : OnePoint E)) fun _ ↦ mem_univ _
  have hlim' (k : κ) := tendsto_pi_nhds.1 hlim k
  refine ⟨φ, hφ, ζ, hlim', fun k w hw hζ ↦ ?_⟩
  have hk := hlim' k
  rw [hζ] at hk
  exact (hu.comp_tendsto hφ.tendsto_atTop).tendsto_comp_of_tendsto_inv_smul_sub
    (hU.mem_nhds hw) (hv.continuousAt (hU.mem_nhds hw)) (Eventually.of_forall fun n ↦ hε _)
    (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hk)

/-- **The ghost component at marks colliding on a bubble.** Let the maps `u n` rescaled at centres
`c n` by nonzero scales `ε n`, `w ↦ u n (c n + ε n • w)`, converge locally uniformly on a
neighbourhood `U` of `w₀` to a map `v` continuous at `w₀`, and let finitely many marks `z k n` of a
proper (for instance finite dimensional) domain, read in the rescaled coordinate
`(ε n)⁻¹ • (z k n - c n)`, all converge to `w₀`, with `z k₁ n ≠ z k₀ n` for every `n`. Then there
are scales `δ n > 0` tending to `0` and a subsequence along which

* the marks rescaled at `z k₀ n` by the composite scales `ε n * δ n` converge to points `ζ k` of
  the closed unit ball, with `ζ k₀ = 0` and `‖ζ k‖ = 1` for some `k`, so at least two distinct
  points;
* the maps rescaled in the same way, `w ↦ u n (z k₀ n + (ε n * δ n) • w)`, converge locally
  uniformly to the constant map at `v w₀`.

So the marks are separated on a constant ghost component attached to the level at `w₀`, whose
coordinate is that of the level rescaled again at the marks. -/
theorem exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul [ProperSpace E]
    {u : ℕ → E → X} {c : ℕ → E} {ε : ℕ → ℝ} {w₀ : E} {κ : Type*} [Finite κ] {z : κ → ℕ → E}
    {k₀ k₁ : κ} (hu : TendstoLocallyUniformlyOn (fun n w ↦ u n (c n + ε n • w)) v atTop U)
    (hU : U ∈ 𝓝 w₀) (hv : ContinuousAt v w₀) (hε : ∀ n, ε n ≠ 0)
    (hz : ∀ k, Tendsto (fun n ↦ (ε n)⁻¹ • (z k n - c n)) atTop (𝓝 w₀))
    (hne : ∀ n, z k₁ n ≠ z k₀ n) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → E, ζ k₀ = 0 ∧ (∀ k, ‖ζ k‖ ≤ 1) ∧
        (∃ k, ‖ζ k‖ = 1) ∧
        (∀ k, Tendsto (fun n ↦ (ε (φ n) * δ (φ n))⁻¹ • (z k (φ n) - z k₀ (φ n))) atTop
          (𝓝 (ζ k))) ∧
        TendstoLocallyUniformly (fun n w ↦ u (φ n) (z k₀ (φ n) + (ε (φ n) * δ (φ n)) • w))
          (fun _ ↦ v w₀) atTop := by
  -- Apply the ghost component at colliding marks,
  -- `exists_strictMono_tendstoLocallyUniformly_comp_add_smul`, to the rescaled maps and marks.
  set y : κ → ℕ → E := fun k n ↦ (ε n)⁻¹ • (z k n - c n)
  have hy (k : κ) (n : ℕ) : c n + ε n • y k n = z k n := by
    simp only [y, smul_inv_smul₀ (hε n), add_sub_cancel]
  have hyne (n : ℕ) : y k₁ n ≠ y k₀ n := fun h ↦ hne n (by rw [← hy k₁ n, h, hy])
  obtain ⟨δ, hδ, hδ0, φ, hφ, ζ, hζ₀, hζ, hζ₁, hlim, hconv⟩ :=
    hu.exists_strictMono_tendstoLocallyUniformly_comp_add_smul hU hv hz hyne
  refine ⟨δ, hδ, hδ0, φ, hφ, ζ, hζ₀, hζ, hζ₁, fun k ↦ (hlim k).congr fun n ↦ ?_, ?_⟩
  · simp only [← smul_sub, smul_smul, sub_sub_sub_cancel_right, mul_inv, mul_comm]
  · convert hconv using 3 with n w
    rw [smul_add, ← add_assoc, hy, smul_smul]

end TendstoLocallyUniformlyOn

namespace TauCeti

/-! ### Marks in a neck between two levels -/

section Neck

variable {X : Type*} [PseudoMetricSpace X] {v : ι → E → X} {s : ι → E} {ε : ι → ℝ} {p : X}

/-- **A neck maps close to its node, on every annulus well inside it.** Suppose that the maps `v n`
send the necks `K εₙ ≤ ‖w - sₙ‖ ≤ r` around centres `sₙ` close to a point `p`: for every `η > 0`
there are `K` and `r > 0` with `dist (v n w) p < η` on that neck, eventually. Let annuli
`aₙ ≤ ‖w - sₙ‖ ≤ bₙ` have inner radii much larger than the scales, `aₙ / εₙ → ∞`, and outer radii
`bₙ → 0`. Then `v n` converges to `p` uniformly on these annuli. -/
theorem eventually_forall_dist_lt_of_neck
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in l, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in l, 0 < ε n) {a b : ι → ℝ} (ha : Tendsto (fun n ↦ a n / ε n) l atTop)
    (hb : Tendsto b l (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in l, ∀ w, a n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ b n → dist (v n w) p < η := by
  obtain ⟨K, r, hr, h⟩ := hneck η hη
  filter_upwards [h, hε, ha.eventually_ge_atTop K, hb.eventually (gt_mem_nhds hr)]
    with n hn hεn hKa hbr w haw hwb
  exact hn w (((le_div_iff₀ hεn).1 hKa).trans haw) (hwb.trans hbr.le)

variable [NormedSpace ℝ E]

/-- **A mark in a neck converges to its node.** Under the neck hypothesis of
`TauCeti.eventually_forall_dist_lt_of_neck`, let marks `zₙ` leave the level of scale `εₙ` around
`sₙ` through its point at infinity, `εₙ⁻¹ • (zₙ - sₙ) → ∞`, while `zₙ - sₙ → 0`, so that they
stay in the neck. Then their images `v n zₙ` converge to `p`. -/
theorem tendsto_comp_of_neck
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in l, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in l, 0 < ε n) {z : ι → E}
    (hz : Tendsto (fun n ↦ (ε n)⁻¹ • (z n - s n)) l (cobounded E))
    (hz₀ : Tendsto (fun n ↦ z n - s n) l (𝓝 0)) :
    Tendsto (fun n ↦ v n (z n)) l (𝓝 p) := by
  have ha : Tendsto (fun n ↦ ‖z n - s n‖ / ε n) l atTop := by
    refine (tendsto_norm_cobounded_atTop.comp hz).congr' ?_
    filter_upwards [hε] with n hn
    simp [norm_smul, abs_of_pos hn, div_eq_inv_mul]
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  filter_upwards [eventually_forall_dist_lt_of_neck hneck hε ha (by simpa using hz₀.norm) hη]
    with n hn using hn (z n) le_rfl le_rfl

/-- **The ghost component in a neck.** Under the neck hypothesis of
`TauCeti.eventually_forall_dist_lt_of_neck`, let `τₙ` be intermediate scales, much larger than
`εₙ`, `τₙ / εₙ → ∞`, and tending to `0`. Then the maps rescaled at the centres by these scales,
`w ↦ v n (sₙ + τₙ • w)`, converge to the constant map at `p`, locally uniformly off `0`. So the
neck, read at any intermediate scale, is a constant component with its nodes at `0`, towards the
level of scale `εₙ`, and at infinity, towards the level below. -/
theorem tendstoLocallyUniformlyOn_comp_add_smul_of_neck
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in l, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in l, 0 < ε n) {τ : ι → ℝ} (hτε : Tendsto (fun n ↦ τ n / ε n) l atTop)
    (hτ : Tendsto τ l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n w ↦ v n (s n + τ n • w)) (fun _ ↦ p) l {0}ᶜ := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun η hη w₀ hw₀ ↦ ?_
  have hw₀' : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  -- Near `w₀`, the rescaled points lie on the annuli `‖w₀‖ τₙ / 2 ≤ ‖w - sₙ‖ ≤ 2 ‖w₀‖ τₙ`.
  have hopen : IsOpen {w : E | ‖w₀‖ / 2 < ‖w‖ ∧ ‖w‖ < 2 * ‖w₀‖} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨by linarith, by linarith⟩), ?_⟩
  have hτpos : ∀ᶠ n in l, 0 < τ n := by
    filter_upwards [hε, hτε.eventually_gt_atTop 0] with n hn hτn
    exact (div_pos_iff_of_pos_right hn).1 hτn
  have ha : Tendsto (fun n ↦ ‖w₀‖ / 2 * τ n / ε n) l atTop := by
    simpa only [mul_div_assoc] using hτε.const_mul_atTop (by positivity : 0 < ‖w₀‖ / 2)
  have hb : Tendsto (fun n ↦ 2 * ‖w₀‖ * τ n) l (𝓝 0) := by
    simpa using hτ.const_mul (2 * ‖w₀‖)
  filter_upwards [eventually_forall_dist_lt_of_neck hneck hε ha hb hη, hτpos] with n hn hτn w hw
  have hnorm : ‖s n + τ n • w - s n‖ = τ n * ‖w‖ := by
    rw [add_sub_cancel_left, norm_smul_of_nonneg hτn.le]
  rw [dist_comm]
  refine hn _ ?_ ?_ <;> rw [hnorm] <;> nlinarith [hw.1, hw.2]

/-- **The marks in a neck lie on a ghost component.** Under the neck hypothesis of
`TauCeti.eventually_forall_dist_lt_of_neck`, along a sequence, let finitely many marks `z k n` of a
proper (for instance finite dimensional) domain lie in the neck: `εₙ⁻¹ • (z k n - sₙ) → ∞` and
`z k n - sₙ → 0` for every `k`. Then there are a subsequence and scales `τₙ > 0` along it, tending
to `0` with `τₙ / εₙ → ∞`, such that

* the marks rescaled at the centres by these scales, `τₙ⁻¹ • (z k n - sₙ)`, converge to points
  `ζ k` of the closed unit ball, with `‖ζ k‖ = 1` for some `k`;
* the maps rescaled in the same way, `w ↦ v n (sₙ + τₙ • w)`, converge to the constant map at `p`,
  locally uniformly off `0` (`TauCeti.tendstoLocallyUniformlyOn_comp_add_smul_of_neck`).

So the marks sit on a constant ghost component in the neck, with nodes at `0` and at infinity and
at least one mark away from both. A mark with `ζ k ≠ 0` lies on it at `ζ k`, with images
converging to `p`; marks with `ζ k = 0` lie deeper in the neck, where the construction repeats;
marks colliding at a point `ζ k ≠ 0` are separated by a ghost component there
(`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`). -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck [ProperSpace E]
    {v : ℕ → E → X} {s : ℕ → E} {ε : ℕ → ℝ}
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in atTop, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in atTop, 0 < ε n) {κ : Type*} [Finite κ] [Nonempty κ] {z : κ → ℕ → E}
    (hz : ∀ k, Tendsto (fun n ↦ (ε n)⁻¹ • (z k n - s n)) atTop (cobounded E))
    (hz₀ : ∀ k, Tendsto (fun n ↦ z k n - s n) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ τ n / ε (φ n)) atTop atTop ∧
      ∃ ζ : κ → E, (∀ k, ‖ζ k‖ ≤ 1) ∧ (∃ k, ‖ζ k‖ = 1) ∧
        (∀ k, Tendsto (fun n ↦ (τ n)⁻¹ • (z k (φ n) - s (φ n))) atTop (𝓝 (ζ k))) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ v (φ n) (s (φ n) + τ n • w)) (fun _ ↦ p) atTop
          {0}ᶜ := by
  obtain ⟨k₁⟩ := ‹Nonempty κ›
  -- From some index `N` on, the mark `z k₁ n` differs from the centre `sₙ`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hz k₁).eventually (eventually_ne_cobounded 0))
  have hne (n : ℕ) : z k₁ (n + N) - s (n + N) ≠ 0 := fun h ↦
    hN (n + N) (Nat.le_add_left N n) (by rw [h, smul_zero])
  -- Rescale the marks at the centres by their spread, with the centre itself as the mark `none`.
  obtain ⟨τ, hτ, hτ0, φ, hφ, ζ, hζ₀, hζ, ⟨o, ho⟩, hlim⟩ :=
    exists_strictMono_tendsto_smul_sub (z₀ := (0 : E)) (k₀ := none) (k₁ := some k₁)
      (z := fun o n ↦ Option.elim o 0 fun k ↦ z k (n + N) - s (n + N))
      (fun o ↦ o.casesOn tendsto_const_nhds fun k ↦ (hz₀ k).comp (tendsto_add_atTop_nat N))
      hne
  have hlim' (k : κ) :
      Tendsto (fun n ↦ (τ (φ n))⁻¹ • (z k (φ n + N) - s (φ n + N))) atTop (𝓝 (ζ (some k))) := by
    simpa using hlim (some k)
  have hψ : StrictMono fun n ↦ φ n + N := fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N
  -- The mark attaining the unit sphere is not the centre, and its distance to the centre is much
  -- larger than `εₙ`, so the spread is too.
  obtain ⟨k₂, rfl⟩ : ∃ k, o = some k := by
    cases o with
    | none => rw [hζ₀, norm_zero] at ho; exact absurd ho zero_ne_one
    | some k => exact ⟨k, rfl⟩
  have hεψ : ∀ᶠ n in atTop, 0 < ε (φ n + N) := hψ.tendsto_atTop.eventually hε
  have hτε : Tendsto (fun n ↦ τ (φ n) / ε (φ n + N)) atTop atTop := by
    refine (tendsto_atTop_iff_of_tendsto_div_nhds_one ?_).1
      (tendsto_norm_cobounded_atTop.comp ((hz k₂).comp hψ.tendsto_atTop))
    refine ((hlim' k₂).norm.congr' ?_).trans (by rw [ho])
    filter_upwards [hεψ] with n hn
    simp only [comp_apply, norm_smul, norm_inv, Real.norm_of_nonneg (hτ _).le,
      Real.norm_of_nonneg hn.le]
    field_simp [(hτ (φ n)).ne']
  refine ⟨_, hψ, fun n ↦ τ (φ n), fun n ↦ hτ _, hτ0.comp hφ.tendsto_atTop, hτε,
    fun k ↦ ζ (some k), fun k ↦ hζ _, ⟨k₂, ho⟩, hlim', ?_⟩
  exact tendstoLocallyUniformlyOn_comp_add_smul_of_neck
    (fun η hη ↦ (hneck η hη).imp fun K ⟨r, hr, h⟩ ↦ ⟨r, hr, hψ.tendsto_atTop.eventually h⟩)
    hεψ hτε (hτ0.comp hφ.tendsto_atTop)

end Neck

end TauCeti
