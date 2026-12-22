/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Gluing.Centre
import TauCeti.Analysis.Normed.Group.Lipschitz

/-!
# Gluing in a fixed time through the split hyperbolic box

Let the flow near a critical point be the split hyperbolic flow
`φ t (x, y) = (e^{-t} x, e^t y)` (`TauCeti.splitQuadraticFlow`), and let a broken orbit arrive
along the stable set `y = 0` and leave along the unstable set `x = 0`. Near the arrival point take
a disc transverse to the stable set, written as a Lipschitz graph `y ↦ (g y, y)` over the
expanding factor, and near the departure point a disc transverse to the unstable set, written as a
Lipschitz graph `x ↦ (x, k x)` over the contracting factor. Neither disc has to lie in a face of a
box, and neither has to pass through the centre.

This file shows that for every large time `T` exactly one point of the first disc reaches the
second disc at time `T`. The orbit through `(g y, y)` is at `(e^{-T} g y, e^T y)` at time `T`, so
it lies on the graph of `k` exactly when `y` is a fixed point of

`y ↦ e^{-T} • k (e^{-T} • g y)`

(`TauCeti.splitQuadraticFlow_snd_eq_iff`). For large `T` this map sends a closed ball of the
expanding factor into itself and contracts it with constant `e^{-2T} Kk Kg`, so Banach's fixed point
theorem gives exactly one solution
(`TauCeti.eventually_existsUnique_splitQuadraticFlow_snd_eq`). As `T → ∞` the solution tends to
`0`, so the starting point tends to the arrival point `(g 0, 0)` and the point reached at time `T`
tends to the departure point `(0, k 0)`
(`TauCeti.tendsto_splitQuadraticFlow_of_splitQuadraticFlow_snd_eq`). The solution also depends
continuously on `T`: two solutions at times `T` and `T'` differ by at most a constant times
`|e^{-T} - e^{-T'}|`, since the contraction constant absorbs half of their difference
(`TauCeti.norm_sub_le_of_splitQuadraticFlow_snd_eq`), so the glued points form a continuous family
in the time (`TauCeti.eventually_continuousAt_of_splitQuadraticFlow_snd_eq`).

The same estimate gives uniqueness among all orbits between two sets which are Lipschitz graphs in
the same sense, without parametrizing them: the flow multiplies the difference of the expanding
coordinates of two orbits by `e^T` and that of the contracting coordinates by `e^{-T}`, so two
orbits of length `T` from a Lipschitz graph over the expanding factor to a Lipschitz graph over the
contracting factor agree once `e^{2T}` exceeds the product of the Lipschitz constants
(`TauCeti.eq_of_norm_sub_le_of_norm_splitQuadraticFlow_sub_le`). Discs given by strictly
differentiable maps, transverse to the stable or the unstable set, contain such graphs near the
point, by the inverse function theorem
(`TauCeti.exists_lipschitzOnWith_graph_snd_of_hasStrictFDerivAt`,
`TauCeti.exists_lipschitzOnWith_graph_fst_of_hasStrictFDerivAt`).

This is the local model of gluing with a long neck: inserting a long flow time at an intermediate
critical point between two transverse discs produces exactly one orbit of each large length near
the broken one. In Morse homology it is the local step in comparing the composite of two
continuation maps with the continuation map along the concatenated data with a long flow time at
the intermediate Morse function.

## Main results

* `TauCeti.splitQuadraticFlow_snd_eq_iff`: the orbit of `(x, y)` meets the graph of `k` at time
  `T` exactly when `y = e^{-T} • k (e^{-T} • x)`.
* `TauCeti.eventually_existsUnique_splitQuadraticFlow_snd_eq`: for all large `T`, exactly one
  point of the graph of `g` reaches the graph of `k` at time `T`.
* `TauCeti.tendsto_splitQuadraticFlow_of_splitQuadraticFlow_snd_eq`: these orbits converge to the
  broken orbit through `(g 0, 0)` and `(0, k 0)`.
* `TauCeti.norm_sub_le_of_splitQuadraticFlow_snd_eq`: glued points at nearby times are close.
* `TauCeti.eventually_continuousAt_of_splitQuadraticFlow_snd_eq`: the glued points depend
  continuously on the time.
* `TauCeti.eq_of_norm_sub_le_of_norm_splitQuadraticFlow_sub_le`: orbits of a fixed large length
  between two Lipschitz graphs are unique.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing with a pseudo-gradient linear near the critical points).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]

/-- **Meeting a graph at a fixed time.** The orbit of `(x, y)` under the split hyperbolic flow
meets the graph `x ↦ (x, k x)` at time `T` exactly when `y = e^{-T} • k (e^{-T} • x)`. -/
theorem splitQuadraticFlow_snd_eq_iff {k : Eₛ → Eᵤ} {T : ℝ} {x : Eₛ} {y : Eᵤ} :
    (splitQuadraticFlow T (WithLp.toLp 2 (x, y))).snd =
        k (splitQuadraticFlow T (WithLp.toLp 2 (x, y))).fst ↔
      y = Real.exp (-T) • k (Real.exp (-T) • x) := by
  simp only [splitQuadraticFlow_apply, WithLp.toLp_fst, WithLp.toLp_snd, Real.exp_neg]
  exact (eq_inv_smul_iff₀ (Real.exp_pos T).ne').symm

/-- **Gluing in a fixed time through the split hyperbolic box.** Let `y ↦ (g y, y)` be a
`Kg`-Lipschitz graph over the closed ball of radius `δ > 0` of the expanding factor, and
`x ↦ (x, k x)` a `Kk`-Lipschitz graph over the closed ball of radius `η > 0` of the contracting
factor. For all large `T`, exactly one point `(g y, y)` of the first graph, with `‖y‖ ≤ δ`, is
carried by the split hyperbolic flow in time `T` to a point of the second graph over the ball of
radius `η`. When the first graph lies in the face `‖g y‖ = ε` and `k 0 = 0`, so that the second
graph passes through the centre, the existence half is
`TauCeti.eventually_exists_splitQuadraticFlow_snd_eq`. The point is the fixed point of the gluing
map of `TauCeti.existsUnique_smul_comp_smul_eq_self` at the rate `e^{-T}`. -/
theorem eventually_existsUnique_splitQuadraticFlow_snd_eq [CompleteSpace Eᵤ] {δ η : ℝ}
    {Kg Kk : ℝ≥0} {g : Eᵤ → Eₛ} {k : Eₛ → Eᵤ} (hδ : 0 < δ) (hη : 0 < η)
    (hg : LipschitzOnWith Kg g (closedBall 0 δ)) (hk : LipschitzOnWith Kk k (closedBall 0 η)) :
    ∀ᶠ T in atTop, ∃! y : Eᵤ, y ∈ closedBall 0 δ ∧
      (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst ∈ closedBall 0 η ∧
      (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).snd =
        k (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst := by
  -- The rate `e^{-T}` eventually beats every constant.
  have hsmall (C c : ℝ) (hc : 0 < c) : ∀ᶠ T in atTop, Real.exp (-T) * C < c := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C).eventually
      (gt_mem_nhds (by rwa [zero_mul]))
  filter_upwards [eventually_ge_atTop 0, hsmall (‖g 0‖ + Kg * δ) η hη,
    hsmall (‖k 0‖ + Kk * η) δ hδ, hsmall (Kk * Kg) 1 one_pos] with T hT h₁ h₂ h₃
  set l := Real.exp (-T) with hldef
  have hl : 0 < l := Real.exp_pos _
  have hl₁ : l ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- The gluing map `y ↦ l • k (l • g y)` contracts the ball of radius `δ`.
  have hgA (y : Eᵤ) (hy : y ∈ closedBall 0 δ) : ‖g y‖ ≤ ‖g 0‖ + Kg * δ :=
    hg.norm_le_norm_zero_add_mul_of_mem_closedBall hy
  have h₂' : l * (‖k 0‖ + Kk * (l * (‖g 0‖ + Kg * δ))) ≤ δ :=
    (mul_le_mul_of_nonneg_left (by gcongr) hl.le).trans h₂.le
  have h₃' : l * (Kk * (l * Kg)) < 1 :=
    calc l * (Kk * (l * Kg)) = l * (Kk * Kg) * l := by ring
      _ ≤ l * (Kk * Kg) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  obtain ⟨hgη, -⟩ := mapsTo_and_dist_smul_comp_smul_le hg hgA hk hl.le h₁.le h₂'
  -- The orbit of `(g y, y)` meets the graph of `k` at time `T` exactly when `y` is a fixed point.
  have hiff : ∀ y ∈ closedBall (0 : Eᵤ) δ,
      ((splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst ∈ closedBall 0 η ∧
        (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).snd =
          k (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst) ↔ l • k (l • g y) = y :=
    fun y hy ↦ by
      rw [splitQuadraticFlow_snd_eq_iff, splitQuadraticFlow_apply, WithLp.toLp_fst, ← hldef,
        eq_comm (a := y)]
      exact and_iff_right (hgη y hy)
  obtain ⟨y, ⟨hy, hfix⟩, huniq⟩ :=
    existsUnique_smul_comp_smul_eq_self hδ.le hg hgA hk hl.le h₁.le h₂' h₃'
  exact ⟨y, ⟨hy, (hiff y hy).2 hfix⟩, fun y' ⟨hy', h'⟩ ↦ huniq y' ⟨hy', (hiff y' hy').1 h'⟩⟩

/-- **Glued orbits converge to the broken orbit.** Let `y ↦ (g y, y)` be a `Kg`-Lipschitz graph
over the closed ball of radius `δ` of the expanding factor, and `x ↦ (x, k x)` a `Kk`-Lipschitz
graph over the closed ball of radius `η` of the contracting factor. Let times `τ i` tend to
`+∞` along a filter `l`. If, eventually along `l`, the point `(g (y i), y i)` with `‖y i‖ ≤ δ` is
carried in time `τ i` to a point of the graph of `k` over the ball of radius `η`, then `y i → 0`,
so the starting points tend to `(g 0, 0)`, and the points reached at time `τ i` tend to
`(0, k 0)`. -/
theorem tendsto_splitQuadraticFlow_of_splitQuadraticFlow_snd_eq {δ η : ℝ} {Kg Kk : ℝ≥0}
    {g : Eᵤ → Eₛ} {k : Eₛ → Eᵤ}
    (hg : LipschitzOnWith Kg g (closedBall 0 δ)) (hk : LipschitzOnWith Kk k (closedBall 0 η))
    {ι : Type*} {l : Filter ι} {τ : ι → ℝ} (hτ : Tendsto τ l atTop) {y : ι → Eᵤ}
    (hy : ∀ᶠ i in l, y i ∈ closedBall 0 δ ∧
      (splitQuadraticFlow (τ i) (WithLp.toLp 2 (g (y i), y i))).fst ∈ closedBall 0 η ∧
      (splitQuadraticFlow (τ i) (WithLp.toLp 2 (g (y i), y i))).snd =
        k (splitQuadraticFlow (τ i) (WithLp.toLp 2 (g (y i), y i))).fst) :
    Tendsto y l (𝓝 0) ∧
      Tendsto (fun i ↦ WithLp.toLp 2 (g (y i), y i)) l (𝓝 (WithLp.toLp 2 (g 0, 0))) ∧
      Tendsto (fun i ↦ splitQuadraticFlow (τ i) (WithLp.toLp 2 (g (y i), y i))) l
        (𝓝 (WithLp.toLp 2 (0, k 0))) := by
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hτ
  -- The contracting coordinate at time `τ i` is `e^{-τ i} g (y i)`, with `g` bounded on the ball.
  have hfst : Tendsto (fun i ↦ (splitQuadraticFlow (τ i) (WithLp.toLp 2 (g (y i), y i))).fst) l
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hexp.mul_const (‖g 0‖ + Kg * δ))
    filter_upwards [hy] with i ⟨hyδ, _⟩
    rw [splitQuadraticFlow_apply, WithLp.toLp_fst, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hg.norm_le_norm_zero_add_mul_of_mem_closedBall hyδ)
      (Real.exp_pos _).le
  -- The expanding coordinate at time `0` is `e^{-τ i}` times `k` at the point above.
  have hy0 : Tendsto y l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hexp.mul_const (‖k 0‖ + Kk * η))
    filter_upwards [hy] with i ⟨_, hη', hi⟩
    rw [splitQuadraticFlow_snd_eq_iff] at hi
    rw [hi, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (hk.norm_le_norm_zero_add_mul_of_mem_closedBall ?_)
      (Real.exp_pos _).le
    simpa only [splitQuadraticFlow_apply, WithLp.toLp_fst] using hη'
  -- `g` and `k` are continuous at `0` within their balls, which contain `0` unless `l = ⊥`.
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨i, hyi, hfi, -⟩ := hy.exists
  have hgc := ((hg.continuousOn 0 (mem_closedBall_self (dist_nonneg.trans hyi))).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨hy0, hy.mono fun _ h ↦ h.1⟩)
  have hkc := ((hk.continuousOn 0 (mem_closedBall_self (dist_nonneg.trans hfi))).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨hfst, hy.mono fun _ h ↦ h.2.1⟩)
  refine ⟨hy0, ((WithLp.prod_continuous_toLp 2 Eₛ Eᵤ).tendsto _).comp (hgc.prodMk_nhds hy0), ?_⟩
  refine (((WithLp.prod_continuous_toLp 2 Eₛ Eᵤ).tendsto _).comp
    (hfst.prodMk_nhds hkc)).congr' ?_
  filter_upwards [hy] with i ⟨_, _, hi⟩
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using hi.symm))

/-- **Glued points move little with the time.** Let `y ↦ (g y, y)` be a `Kg`-Lipschitz graph over
the closed ball of radius `δ` of the expanding factor, and `x ↦ (x, k x)` a `Kk`-Lipschitz graph
over the closed ball of radius `η` of the contracting factor. Let the points `(g y, y)` and
`(g y', y')`, with `‖y‖, ‖y'‖ ≤ δ`, be carried by the split hyperbolic flow in times `T` and `T'` to
points of the graph of `k` over the ball of radius `η`. If `2 Kk Kg ≤ e^{2T}`, then
`‖y - y'‖ ≤ 2 (e^{-T} Kk (‖g 0‖ + Kg δ) + ‖k 0‖ + Kk η) |e^{-T} - e^{-T'}|`. -/
theorem norm_sub_le_of_splitQuadraticFlow_snd_eq {δ η T T' : ℝ} {Kg Kk : ℝ≥0}
    {g : Eᵤ → Eₛ} {k : Eₛ → Eᵤ}
    (hg : LipschitzOnWith Kg g (closedBall 0 δ)) (hk : LipschitzOnWith Kk k (closedBall 0 η))
    {y y' : Eᵤ}
    (hy : y ∈ closedBall 0 δ ∧
      (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst ∈ closedBall 0 η ∧
      (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).snd =
        k (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst)
    (hy' : y' ∈ closedBall 0 δ ∧
      (splitQuadraticFlow T' (WithLp.toLp 2 (g y', y'))).fst ∈ closedBall 0 η ∧
      (splitQuadraticFlow T' (WithLp.toLp 2 (g y', y'))).snd =
        k (splitQuadraticFlow T' (WithLp.toLp 2 (g y', y'))).fst)
    (hT : 2 * (Kk * Kg) ≤ Real.exp (2 * T)) :
    ‖y - y'‖ ≤ 2 * (Real.exp (-T) * Kk * (‖g 0‖ + Kg * δ) + (‖k 0‖ + Kk * η)) *
      |Real.exp (-T) - Real.exp (-T')| := by
  obtain ⟨hyδ, hyη, hyk⟩ := hy
  obtain ⟨hy'δ, hy'η, hy'k⟩ := hy'
  set l := Real.exp (-T)
  set l' := Real.exp (-T')
  have hl : 0 ≤ l := (Real.exp_pos _).le
  rw [splitQuadraticFlow_snd_eq_iff] at hyk hy'k
  simp only [splitQuadraticFlow_apply, WithLp.toLp_fst] at hyη hy'η
  -- `y - y' = l • (k (l • g y) - k (l' • g y')) + (l - l') • k (l' • g y')`.
  have hsplit : y - y' = l • (k (l • g y) - k (l' • g y')) + (l - l') • k (l' • g y') := by
    conv_lhs => rw [hyk, hy'k]
    rw [smul_sub, sub_smul]
    abel
  have hgy : l • g y - l' • g y' = l • (g y - g y') + (l - l') • g y' := by
    rw [smul_sub, sub_smul]
    abel
  have hkdiff : ‖k (l • g y) - k (l' • g y')‖ ≤ Kk * ‖l • g y - l' • g y'‖ := by
    simpa only [dist_eq_norm] using hk.dist_le_mul _ hyη _ hy'η
  have hgdiff : ‖g y - g y'‖ ≤ Kg * ‖y - y'‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul _ hyδ _ hy'δ
  have hgnorm : ‖g y'‖ ≤ ‖g 0‖ + Kg * δ := hg.norm_le_norm_zero_add_mul_of_mem_closedBall hy'δ
  have hknorm : ‖k (l' • g y')‖ ≤ ‖k 0‖ + Kk * η :=
    hk.norm_le_norm_zero_add_mul_of_mem_closedBall hy'η
  -- Hence `‖y - y'‖ ≤ l² Kk Kg ‖y - y'‖ + |l - l'| (l Kk (‖g 0‖ + Kg δ) + ‖k 0‖ + Kk η)`.
  have hgy' : ‖l • g y - l' • g y'‖ ≤ l * (Kg * ‖y - y'‖) + |l - l'| * (‖g 0‖ + Kg * δ) := by
    rw [hgy]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left hgdiff hl
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hgnorm (abs_nonneg _)
  have hmain : ‖y - y'‖ ≤ l ^ 2 * (Kk * Kg) * ‖y - y'‖ +
      |l - l'| * (l * Kk * (‖g 0‖ + Kg * δ) + (‖k 0‖ + Kk * η)) := by
    calc ‖y - y'‖ ≤ l * (Kk * (l * (Kg * ‖y - y'‖) + |l - l'| * (‖g 0‖ + Kg * δ))) +
          |l - l'| * (‖k 0‖ + Kk * η) := by
          conv_lhs => rw [hsplit]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg hl]
            exact mul_le_mul_of_nonneg_left (hkdiff.trans
              (mul_le_mul_of_nonneg_left hgy' Kk.coe_nonneg)) hl
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hknorm (abs_nonneg _)
      _ = _ := by ring
  -- The contraction factor `l² Kk Kg` is at most `1 / 2`.
  have hl2 : l ^ 2 * (Kk * Kg) ≤ 1 / 2 := by
    have he : l ^ 2 * Real.exp (2 * T) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, show -T + -T + 2 * T = 0 by ring, Real.exp_zero]
    nlinarith [sq_nonneg l, mul_le_mul_of_nonneg_left hT (sq_nonneg l)]
  nlinarith [mul_le_mul_of_nonneg_right hl2 (norm_nonneg (y - y'))]

/-- **Glued points depend continuously on the time.** Let `y ↦ (g y, y)` be a `Kg`-Lipschitz graph
over the closed ball of radius `δ` of the expanding factor, and `x ↦ (x, k x)` a `Kk`-Lipschitz
graph over the closed ball of radius `η` of the contracting factor. Let times `τ T` tend to `+∞`
with `T`, continuously for all large `T`. If for all large `T` the point `(g (y T), y T)`, with
`‖y T‖ ≤ δ`, is carried by the split hyperbolic flow in time `τ T` to a point of the graph of `k`
over the ball of radius `η`, then `y` is continuous at every large `T`. -/
theorem eventually_continuousAt_of_splitQuadraticFlow_snd_eq {δ η : ℝ} {Kg Kk : ℝ≥0}
    {g : Eᵤ → Eₛ} {k : Eₛ → Eᵤ}
    (hg : LipschitzOnWith Kg g (closedBall 0 δ)) (hk : LipschitzOnWith Kk k (closedBall 0 η))
    {τ : ℝ → ℝ} (hτ : Tendsto τ atTop atTop) (hτc : ∀ᶠ T in atTop, ContinuousAt τ T)
    {y : ℝ → Eᵤ}
    (hy : ∀ᶠ T in atTop, y T ∈ closedBall 0 δ ∧
      (splitQuadraticFlow (τ T) (WithLp.toLp 2 (g (y T), y T))).fst ∈ closedBall 0 η ∧
      (splitQuadraticFlow (τ T) (WithLp.toLp 2 (g (y T), y T))).snd =
        k (splitQuadraticFlow (τ T) (WithLp.toLp 2 (g (y T), y T))).fst) :
    ∀ᶠ T in atTop, ContinuousAt y T := by
  have hexp : ∀ᶠ T in atTop, 2 * (Kk * Kg) ≤ Real.exp (2 * τ T) :=
    (Real.tendsto_exp_atTop.comp (hτ.const_mul_atTop two_pos)).eventually (eventually_ge_atTop _)
  obtain ⟨T₀, hT₀⟩ := (hy.and hexp).exists_forall_of_atTop
  filter_upwards [eventually_gt_atTop T₀, hτc] with T hT hτT
  -- Near `T`, the glued point is within `C |e^{-τ T} - e^{-τ T'}|` of the one at `T`, which tends
  -- to `0` by the continuity of `τ` at `T`.
  set C := 2 * (Real.exp (-τ T) * Kk * (‖g 0‖ + Kg * δ) + (‖k 0‖ + Kk * η))
  have hC : Tendsto (fun T' ↦ C * |Real.exp (-τ T) - Real.exp (-τ T')|) (𝓝 T) (𝓝 0) := by
    have he : Tendsto (fun T' ↦ Real.exp (-τ T')) (𝓝 T) (𝓝 (Real.exp (-τ T))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hτT
    simpa using ((tendsto_const_nhds (x := Real.exp (-τ T))).sub he).abs.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hC)
  filter_upwards [Ioi_mem_nhds hT] with T' hT'
  rw [norm_norm, norm_sub_rev]
  exact norm_sub_le_of_splitQuadraticFlow_snd_eq hg hk (hT₀ T hT.le).1 (hT₀ T' (le_of_lt hT')).1
    (hT₀ T hT.le).2

/-- **Orbits of a fixed length between two Lipschitz graphs are unique.** Let `z` and `z'` lie on
a set which is a Lipschitz graph over the expanding factor, `‖z - z'‖ ≤ KA ‖z.snd - z'.snd‖`, and
let the split hyperbolic flow carry them in time `T` to a set which is a Lipschitz graph over the
contracting factor, `‖e - e'‖ ≤ KZ ‖e.fst - e'.fst‖` for their images `e` and `e'`. If
`KA KZ < e^{2T}`, then `z = z'`: the flow expands the difference of the expanding coordinates by
`e^T` and contracts that of the contracting coordinates by `e^{-T}`. -/
theorem eq_of_norm_sub_le_of_norm_splitQuadraticFlow_sub_le {KA KZ T : ℝ}
    {z z' : WithLp 2 (Eₛ × Eᵤ)} (hz : ‖z - z'‖ ≤ KA * ‖z.snd - z'.snd‖)
    (he : ‖splitQuadraticFlow T z - splitQuadraticFlow T z'‖ ≤
      KZ * ‖(splitQuadraticFlow T z).fst - (splitQuadraticFlow T z').fst‖)
    (hK : KA * KZ < Real.exp (2 * T)) : z = z' := by
  -- Only `max KZ 0` matters.
  replace he := he.trans (mul_le_mul_of_nonneg_right (le_max_left KZ 0) (norm_nonneg _))
  replace hK : KA * max KZ 0 < Real.exp (2 * T) := by
    rcases le_total 0 KZ with h | h
    · rwa [max_eq_left h]
    · rw [max_eq_right h, mul_zero]; exact Real.exp_pos _
  set KZ := max KZ 0
  set d := ‖z.snd - z'.snd‖
  have hsnd : ‖(splitQuadraticFlow T z).snd - (splitQuadraticFlow T z').snd‖ =
      Real.exp T * d := by
    simp only [splitQuadraticFlow_apply, WithLp.toLp_snd, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, d]
  have hfst : ‖(splitQuadraticFlow T z).fst - (splitQuadraticFlow T z').fst‖ =
      Real.exp (-T) * ‖z.fst - z'.fst‖ := by
    simp only [splitQuadraticFlow_apply, WithLp.toLp_fst, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  -- `e^T d ≤ KZ e^{-T} KA d`, so `e^{2T} d ≤ KA KZ d`.
  have hd : Real.exp T * d ≤ KZ * (Real.exp (-T) * (KA * d)) := by
    calc Real.exp T * d ≤ KZ * (Real.exp (-T) * ‖z.fst - z'.fst‖) := by
          rw [← hsnd, ← hfst]
          exact (WithLp.norm_snd_le _ _).trans he
      _ ≤ KZ * (Real.exp (-T) * (KA * d)) := by
          gcongr
          exact (WithLp.norm_fst_le _ (z - z')).trans hz
  have hd' : Real.exp (2 * T) * d ≤ KA * KZ * d := by
    calc Real.exp (2 * T) * d = Real.exp T * (Real.exp T * d) := by rw [two_mul, Real.exp_add]; ring
      _ ≤ Real.exp T * (KZ * (Real.exp (-T) * (KA * d))) := by gcongr
      _ = KA * KZ * d := by rw [Real.exp_neg]; field_simp
  have hd0 : d = 0 := by
    by_contra hne
    have hdpos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    linarith [mul_lt_mul_of_pos_right hK hdpos]
  rw [hd0, mul_zero] at hz
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hz)

end TauCeti
