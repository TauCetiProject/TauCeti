/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Colliding marked points and constant ghost components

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
  the whole domain (`TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul`). The
  target is any uniform space, such as a manifold read through an embedding into a normed space.
  If the derivatives of `u i` are bounded near `z₀`, the derivatives of the rescaled maps are `ε i`
  times them and converge uniformly on bounded sets to `0`
  (`TauCeti.tendstoUniformlyOn_fderiv_comp_add_smul_zero`): the convergence to the constant
  ghost component is `C¹`.
* **Rescaling by the spread of the marks separates them.** Let finitely many marks `z k n`
  converge to `z₀`, two of them, `z k₀ n` and `z k₁ n`, distinct for every `n`. Rescale at the
  centre `z k₀ n` by the spread `ε n = max_k ‖z k n - z k₀ n‖ > 0`, which tends to `0`. The
  rescaled marks `(ε n)⁻¹ • (z k n - z k₀ n)` lie in the closed unit ball, and, in a finite
  dimensional domain, along a subsequence they converge to points `ζ k` with `ζ k₀ = 0` and
  `‖ζ k‖ = 1` for some `k` (`TauCeti.exists_strictMono_tendsto_smul_sub`). So the limit marks
  occupy at least two distinct points of the ghost component, which with its node at infinity
  has at least three special points and is stable. Marks with equal limits `ζ k` collide again
  on the ghost component, and the construction repeats there, giving a tree of ghost components.

Both together give one level of the ghost tree at a collision point
(`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_smul`). This is
the counterpart, for marked points, of rescaling at a point where the derivatives blow up
(`TauCeti.exists_tendsto_norm_fderiv_rescale_le`), which produces a nonconstant bubble instead.
Collisions of marks at a point where the derivatives blow up, where the marks are distributed
over the bubble tree, are not treated here.

## Main results

* `TendstoLocallyUniformlyOn.tendstoUniformlyOn_comp_add_smul`: maps rescaled at a point of
  locally uniform convergence converge uniformly on bounded sets to a constant.
* `TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul`: the same, locally uniformly.
* `TauCeti.tendstoUniformlyOn_fderiv_comp_add_smul_zero`: under a derivative bound, the
  derivatives of the rescaled maps converge uniformly on bounded sets to `0`.
* `TauCeti.exists_strictMono_tendsto_smul_sub`: marks rescaled by their spread converge, along a
  subsequence, to at least two distinct points.
* `TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_smul`: the ghost
  component at a collision of marks.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 5.3 (Gromov convergence of stable maps with marked
  points) and the proof of Theorem 5.3.1, where colliding marked points create ghost bubbles.
-/

public section

open Bornology Filter Function Metric Set Topology Uniformity

variable {ι E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformSpace X]
  {l : Filter ι} {c : ι → E} {ε : ι → ℝ} {z₀ : E} {B : Set E}

namespace TauCeti

/-- Points `c i + ε i • w` with `c i → z₀`, `ε i → 0` and `w` in a bounded set `B` converge to
`z₀`, uniformly in `w ∈ B`. -/
theorem tendsto_add_smul_prod_principal (hc : Tendsto c l (𝓝 z₀)) (hε : Tendsto ε l (𝓝 0))
    (hB : IsBounded B) :
    Tendsto (fun q : ι × E ↦ c q.1 + ε q.1 • q.2) (l ×ˢ 𝓟 B) (𝓝 z₀) := by
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  have hbdd : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓟 B) (norm ∘ fun q : ι × E ↦ q.2) :=
    isBoundedUnder_of_eventually_le ((eventually_principal.2 hR).prod_inr l)
  simpa using (hc.comp tendsto_fst).add ((hε.comp tendsto_fst).zero_smul_isBoundedUnder_le hbdd)

end TauCeti

namespace TendstoLocallyUniformlyOn

variable {u : ι → E → X} {v : E → X} {U : Set E}

/-- **Rescaling at a point of convergence gives a constant limit.** Let `u i` converge locally
uniformly on a neighbourhood `U` of `z₀` to a map `v` continuous at `z₀`. For centres `c i → z₀`
and scales `ε i → 0`, the rescaled maps `w ↦ u i (c i + ε i • w)` converge to the constant map at
`v z₀`, uniformly on every bounded set. -/
theorem tendstoUniformlyOn_comp_add_smul (hu : TendstoLocallyUniformlyOn u v l U)
    (hU : U ∈ 𝓝 z₀) (hv : ContinuousAt v z₀) (hc : Tendsto c l (𝓝 z₀)) (hε : Tendsto ε l (𝓝 0))
    (hB : IsBounded B) :
    TendstoUniformlyOn (fun i w ↦ u i (c i + ε i • w)) (fun _ ↦ v z₀) l B := by
  have hφ := TauCeti.tendsto_add_smul_prod_principal hc hε hB
  -- Near `z₀` the maps `u i` are uniformly close to `v`, and `v` is close to `v z₀`.
  have h₁ := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hu z₀ (mem_of_mem_nhds hU)
  rw [nhdsWithin_eq_nhds.2 hU] at h₁
  rw [tendstoUniformlyOn_iff_tendsto]
  exact (Uniform.tendsto_nhds_right.1 (hv.tendsto.comp hφ)).uniformity_trans
    (h₁.comp (tendsto_fst.prodMk hφ))

/-- **Rescaling at a point of convergence gives a constant limit, locally uniformly.** Let `u i`
converge locally uniformly on a neighbourhood `U` of `z₀` to a map `v` continuous at `z₀`. For
centres `c i → z₀` and scales `ε i → 0`, the rescaled maps `w ↦ u i (c i + ε i • w)` converge
locally uniformly on the whole domain to the constant map at `v z₀`. -/
theorem tendstoLocallyUniformly_comp_add_smul (hu : TendstoLocallyUniformlyOn u v l U)
    (hU : U ∈ 𝓝 z₀) (hv : ContinuousAt v z₀) (hc : Tendsto c l (𝓝 z₀))
    (hε : Tendsto ε l (𝓝 0)) :
    TendstoLocallyUniformly (fun i w ↦ u i (c i + ε i • w)) (fun _ ↦ v z₀) l :=
  fun s hs w ↦ ⟨ball w 1, ball_mem_nhds w one_pos,
    hu.tendstoUniformlyOn_comp_add_smul hU hv hc hε isBounded_ball s hs⟩

end TendstoLocallyUniformlyOn

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The derivatives of maps rescaled at a point tend to zero.** Let the derivatives of `u i`
be bounded by `M` on a ball about `z₀`, eventually. For centres `c i → z₀` and scales `ε i → 0`,
the derivatives of the rescaled maps `w ↦ u i (c i + ε i • w)`, which are `ε i` times those of
`u i`, converge to `0`, uniformly on every bounded set. -/
theorem tendstoUniformlyOn_fderiv_comp_add_smul_zero {u : ι → E → F} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ᶠ i in l, ∀ z ∈ ball z₀ r, ‖fderiv ℝ (u i) z‖ ≤ M) (hc : Tendsto c l (𝓝 z₀))
    (hε : Tendsto ε l (𝓝 0)) (hB : IsBounded B) :
    TendstoUniformlyOn (fun i w ↦ fderiv ℝ (fun w' ↦ u i (c i + ε i • w')) w) 0 l B := by
  -- The rescaled points eventually lie in the ball where the derivatives are bounded.
  have hin : ∀ᶠ i in l, ∀ w ∈ B, c i + ε i • w ∈ ball z₀ r :=
    eventually_prod_principal_iff.1
      (tendsto_add_smul_prod_principal hc hε hB (ball_mem_nhds z₀ hr))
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

/-- **Colliding marks rescaled by their spread.** Let finitely many sequences of points `z k n` of
a finite dimensional space converge to the same point `z₀`, with `z k₁ n ≠ z k₀ n` for every `n`.
Let `ε n > 0` be their spread `max_k ‖z k n - z k₀ n‖`, which tends to `0`. Then along a
subsequence the rescaled points `(ε n)⁻¹ • (z k n - z k₀ n)` converge to points `ζ k` of the
closed unit ball with `ζ k₀ = 0` and `‖ζ k‖ = 1` for some `k`. So the rescaled points do not all
come together in the limit. -/
theorem exists_strictMono_tendsto_smul_sub [FiniteDimensional ℝ E] {κ : Type*} [Finite κ]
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

variable {v : E → X} {U : Set E}

/-- **The ghost component at colliding marks.** Let `u n` converge locally uniformly on a
neighbourhood `U` of `z₀` to a map `v` continuous at `z₀`, and let finitely many marks `z k n` of a
finite dimensional domain converge to `z₀`, with `z k₁ n ≠ z k₀ n` for every `n`. Then there are
scales `ε n > 0` tending to `0` and a subsequence along which

* the marks rescaled at `z k₀ n` by `ε n` converge to points `ζ k` of the closed unit ball, with
  `ζ k₀ = 0` and `‖ζ k‖ = 1` for some `k`, so at least two distinct points;
* the maps rescaled in the same way, `w ↦ u n (z k₀ n + ε n • w)`, converge locally uniformly to
  the constant map at `v z₀`.

So the limit is a constant ghost component carrying the marks at at least two distinct points. -/
theorem exists_strictMono_tendstoLocallyUniformly_comp_add_smul [FiniteDimensional ℝ E]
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
  have huφ : TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U := fun s hs w hw ↦
    let ⟨t, ht, h⟩ := hu s hs w hw
    ⟨t, ht, hφ.tendsto_atTop.eventually h⟩
  exact huφ.tendstoLocallyUniformly_comp_add_smul hU hv ((hz k₀).comp hφ.tendsto_atTop)
    (hε.comp hφ.tendsto_atTop)

end TendstoLocallyUniformlyOn
