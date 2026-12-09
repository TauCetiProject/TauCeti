/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Gluing.Centre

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
(`TauCeti.tendsto_splitQuadraticFlow_of_splitQuadraticFlow_snd_eq`).

The same estimate gives uniqueness among all orbits between two sets which are Lipschitz graphs in
the same sense, without parametrizing them: the flow multiplies the difference of the expanding
coordinates of two orbits by `e^T` and that of the contracting coordinates by `e^{-T}`, so two
orbits of length `T` from a Lipschitz graph over the expanding factor to a Lipschitz graph over the
contracting factor agree once `e^{2T}` exceeds the product of the Lipschitz constants
(`TauCeti.eq_of_norm_sub_le_of_norm_splitQuadraticFlow_sub_le`). Discs given by strictly
differentiable maps, transverse to the stable or the unstable set, are such graphs near the point,
by the inverse function theorem (`TauCeti.exists_lipschitzOnWith_graph_snd_of_hasStrictFDerivAt`,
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
* `TauCeti.eq_of_norm_sub_le_of_norm_splitQuadraticFlow_sub_le`: orbits of a fixed large length
  between two Lipschitz graphs are unique.
* `TauCeti.exists_lipschitzOnWith_graph_snd_of_hasStrictFDerivAt`,
  `TauCeti.exists_lipschitzOnWith_graph_fst_of_hasStrictFDerivAt`: discs transverse to the stable
  or the unstable set are Lipschitz graphs near a point of that set.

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
  simp only [splitQuadraticFlow_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  constructor
  · intro h
    rw [← h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · intro h
    rw [h, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- A map that is Lipschitz on the closed ball of radius `r` around `0` is bounded there by its
value at `0` plus the Lipschitz constant times `r`. -/
private theorem norm_le_of_lipschitzOnWith {F G : Type*} [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] {K : ℝ≥0} {h : F → G} {r : ℝ}
    (hh : LipschitzOnWith K h (closedBall 0 r)) {z : F} (hz : z ∈ closedBall 0 r) :
    ‖h z‖ ≤ ‖h 0‖ + K * r := by
  have h0 : (0 : F) ∈ closedBall 0 r := mem_closedBall_self (dist_nonneg.trans hz)
  have := hh.norm_sub_le hz h0
  rw [sub_zero] at this
  calc ‖h z‖ ≤ ‖h z - h 0‖ + ‖h 0‖ := norm_le_norm_sub_add _ _
    _ ≤ K * ‖z‖ + ‖h 0‖ := by gcongr
    _ ≤ K * r + ‖h 0‖ := by gcongr; exact mem_closedBall_zero_iff.1 hz
    _ = ‖h 0‖ + K * r := add_comm _ _

/-- The gluing map `y ↦ l • k (l • g y)` of the graphs of `g` and `k` at the rate `l ∈ [0, 1]`.
When `l (‖g 0‖ + Kg δ) ≤ η` and `l (‖k 0‖ + Kk η) ≤ δ`, the point `l • g y` lies over the ball of
radius `η` on which `k` is defined, the map sends the ball of radius `δ` into itself, and it is
Lipschitz there with constant `l Kk Kg`. -/
private theorem mapsTo_and_dist_smul_comp_smul_le {δ η l : ℝ} {Kg Kk : ℝ≥0} {g : Eᵤ → Eₛ}
    {k : Eₛ → Eᵤ} (hg : LipschitzOnWith Kg g (closedBall 0 δ))
    (hk : LipschitzOnWith Kk k (closedBall 0 η)) (hl : 0 ≤ l) (hl₁ : l ≤ 1)
    (h₁ : l * (‖g 0‖ + Kg * δ) ≤ η) (h₂ : l * (‖k 0‖ + Kk * η) ≤ δ) :
    (∀ y ∈ closedBall (0 : Eᵤ) δ, l • g y ∈ closedBall (0 : Eₛ) η) ∧
      MapsTo (fun y ↦ l • k (l • g y)) (closedBall (0 : Eᵤ) δ) (closedBall 0 δ) ∧
      ∀ y ∈ closedBall (0 : Eᵤ) δ, ∀ y' ∈ closedBall (0 : Eᵤ) δ,
        dist (l • k (l • g y)) (l • k (l • g y')) ≤ l * (Kk * Kg) * dist y y' := by
  have hgη : ∀ y ∈ closedBall (0 : Eᵤ) δ, l • g y ∈ closedBall (0 : Eₛ) η := fun y hy ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left (norm_le_of_lipschitzOnWith hg hy) hl).trans h₁
  refine ⟨hgη, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left (norm_le_of_lipschitzOnWith hk (hgη y hy)) hl).trans h₂
  calc dist (l • k (l • g y)) (l • k (l • g y')) = l * dist (k (l • g y)) (k (l • g y')) := by
        rw [dist_smul₀, Real.norm_of_nonneg hl]
    _ ≤ l * (Kk * dist (l • g y) (l • g y')) := by
        gcongr
        exact hk.dist_le_mul _ (hgη y hy) _ (hgη y' hy')
    _ = l * (Kk * (l * dist (g y) (g y'))) := by rw [dist_smul₀, Real.norm_of_nonneg hl]
    _ ≤ l * (Kk * (l * (Kg * dist y y'))) := by
        gcongr
        exact hg.dist_le_mul _ hy _ hy'
    _ = l * (Kk * Kg) * dist y y' * l := by ring
    _ ≤ l * (Kk * Kg) * dist y y' * 1 := by gcongr
    _ = l * (Kk * Kg) * dist y y' := mul_one _

/-- **Gluing in a fixed time through the split hyperbolic box.** Let `y ↦ (g y, y)` be a
`Kg`-Lipschitz graph over the closed ball of radius `δ > 0` of the expanding factor, and
`x ↦ (x, k x)` a `Kk`-Lipschitz graph over the closed ball of radius `η > 0` of the contracting
factor. For all large `T`, exactly one point `(g y, y)` of the first graph, with `‖y‖ ≤ δ`, is
carried by the split hyperbolic flow in time `T` to a point of the second graph over the ball of
radius `η`. When `k 0 = 0`, so that the second graph passes through the centre, the existence half
is `TauCeti.eventually_exists_splitQuadraticFlow_snd_eq`. -/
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
  obtain ⟨hgη, hmaps, hdist⟩ := mapsTo_and_dist_smul_comp_smul_le hg hk hl.le
    (Real.exp_le_one_iff.2 (by linarith)) h₁.le h₂.le
  have hc : 0 ≤ l * (Kk * Kg) := by positivity
  have hcontr : ContractingWith (l * (Kk * Kg)).toNNReal (hmaps.restrict _ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast [Real.coe_toNNReal _ hc]; exact h₃,
      LipschitzWith.of_dist_le_mul fun y y' ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      Real.coe_toNNReal _ hc]
    exact hdist y y.property y' y'.property
  -- The orbit of `(g y, y)` meets the graph of `k` at time `T` exactly when `y` is a fixed point.
  have hiff : ∀ y ∈ closedBall (0 : Eᵤ) δ,
      ((splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst ∈ closedBall 0 η ∧
        (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).snd =
          k (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst) ↔ l • k (l • g y) = y :=
    fun y hy ↦ by
      rw [splitQuadraticFlow_snd_eq_iff, splitQuadraticFlow_apply, WithLp.toLp_fst, ← hldef,
        eq_comm (a := y)]
      exact and_iff_right (hgη y hy)
  obtain ⟨y, hy, hFy, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcontr (mem_closedBall_self hδ.le) (edist_ne_top _ _)
  have hFy' : l • k (l • g y) = y := hFy
  refine ⟨y, ⟨hy, (hiff y hy).2 hFy'⟩, fun y' ⟨hy', h'⟩ ↦ ?_⟩
  -- Two fixed points of a contraction agree.
  have hd := hdist y' hy' y hy
  rw [(hiff y' hy').1 h', hFy'] at hd
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := y') (y := y)])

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
    exact mul_le_mul_of_nonneg_left (norm_le_of_lipschitzOnWith hg hyδ) (Real.exp_pos _).le
  -- The expanding coordinate at time `0` is `e^{-τ i}` times `k` at the point above.
  have hy0 : Tendsto y l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hexp.mul_const (‖k 0‖ + Kk * η))
    filter_upwards [hy] with i ⟨_, hη', hi⟩
    rw [splitQuadraticFlow_snd_eq_iff] at hi
    rw [hi, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (norm_le_of_lipschitzOnWith hk ?_) (Real.exp_pos _).le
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
  apply WithLp.ofLp_injective
  simp only [Function.comp_apply, WithLp.ofLp_toLp]
  rw [← hi]
  rfl

/-- **A disc transverse to the stable plane is a graph over the expanding factor.** Let `ψ` be a
disc in the split model through a point `(x₀, 0)` of the stable plane, strictly differentiable at
`0` with the derivative of its expanding component the identity. Near `(x₀, 0)` its points form a
Lipschitz graph `v ↦ (g v, v)` over a closed ball of the expanding factor, with `g 0 = x₀`, each
point of which is `ψ z` for some `z` in a prescribed neighbourhood `V` of `0`. -/
theorem exists_lipschitzOnWith_graph_snd_of_hasStrictFDerivAt [CompleteSpace Eᵤ]
    {ψ : Eᵤ → WithLp 2 (Eₛ × Eᵤ)}
    {ψ' : Eᵤ →L[ℝ] WithLp 2 (Eₛ × Eᵤ)} (hψ : HasStrictFDerivAt ψ ψ' 0)
    (hψ' : WithLp.sndL 2 ℝ Eₛ Eᵤ ∘L ψ' = ContinuousLinearMap.id ℝ Eᵤ) (hψ₀ : (ψ 0).snd = 0)
    {V : Set Eᵤ} (hV : V ∈ 𝓝 0) :
    ∃ δ > 0, ∃ (K : ℝ≥0) (g : Eᵤ → Eₛ), LipschitzOnWith K g (closedBall 0 δ) ∧
      g 0 = (ψ 0).fst ∧ ∀ v ∈ closedBall 0 δ, ∃ z ∈ V, ψ z = WithLp.toLp 2 (g v, v) := by
  -- Exchange the two factors and move `(x₀, 0)` to the centre.
  set e := (LinearIsometryEquiv.withLpProdComm 2 ℝ Eₛ Eᵤ).toContinuousLinearEquiv
  set c : WithLp 2 (Eₛ × Eᵤ) := WithLp.toLp 2 ((ψ 0).fst, 0)
  have hχ : HasStrictFDerivAt (fun z ↦ e (ψ z - c)) ((e : _ →L[ℝ] _) ∘L ψ') 0 :=
    e.hasStrictFDerivAt.comp 0 (hψ.sub_const c)
  have hχ' : (WithLp.fstL 2 ℝ Eᵤ Eₛ ∘L ((e : _ →L[ℝ] _) ∘L ψ')).IsInvertible := by
    have : WithLp.fstL 2 ℝ Eᵤ Eₛ ∘L ((e : _ →L[ℝ] _) ∘L ψ') = WithLp.sndL 2 ℝ Eₛ Eᵤ ∘L ψ' := by
      ext v; simp [e]
    rw [this, hψ']
    exact ⟨.refl ℝ _, rfl⟩
  have hχ₀ : e (ψ 0 - c) = 0 := by
    have : ψ 0 - c = 0 := WithLp.ofLp_injective 2 (Prod.ext (by simp [c]) (by simp [c, hψ₀]))
    rw [this, map_zero]
  obtain ⟨δ, hδ, K, g, hg, hg₀, hpts, -⟩ :=
    exists_lipschitzOnWith_graph_of_hasStrictFDerivAt hχ hχ' hχ₀ hV
  refine ⟨δ, hδ, K, fun v ↦ (ψ 0).fst + g v, fun v hv w hw ↦ ?_, by simp [hg₀], fun v hv ↦ ?_⟩
  · simpa only [edist_add_left] using hg hv hw
  obtain ⟨z, hz, hzv⟩ := hpts v hv
  refine ⟨z, hz, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · have h : (ψ z).fst - (ψ 0).fst = g v := by
      simpa [e, c] using congrArg (fun w ↦ (WithLp.ofLp w).2) hzv
    exact (add_sub_cancel _ _).symm.trans (congrArg _ h)
  · simpa [e, c] using congrArg (fun w ↦ (WithLp.ofLp w).1) hzv

/-- **A disc transverse to the unstable plane is a graph over the contracting factor.** Let `χ` be
a disc in the split model through a point `(0, y₀)` of the unstable plane, strictly differentiable
at `0` with the derivative of its contracting component the identity. Near `(0, y₀)` its points
form a Lipschitz graph `u ↦ (u, k u)` over a closed ball of the contracting factor, with
`k 0 = y₀`, each point of which is `χ z` for some `z` in a prescribed neighbourhood `V` of `0`. -/
theorem exists_lipschitzOnWith_graph_fst_of_hasStrictFDerivAt [CompleteSpace Eₛ]
    {χ : Eₛ → WithLp 2 (Eₛ × Eᵤ)}
    {χ' : Eₛ →L[ℝ] WithLp 2 (Eₛ × Eᵤ)} (hχ : HasStrictFDerivAt χ χ' 0)
    (hχ' : WithLp.fstL 2 ℝ Eₛ Eᵤ ∘L χ' = ContinuousLinearMap.id ℝ Eₛ) (hχ₀ : (χ 0).fst = 0)
    {V : Set Eₛ} (hV : V ∈ 𝓝 0) :
    ∃ η > 0, ∃ (K : ℝ≥0) (k : Eₛ → Eᵤ), LipschitzOnWith K k (closedBall 0 η) ∧
      k 0 = (χ 0).snd ∧ ∀ u ∈ closedBall 0 η, ∃ z ∈ V, χ z = WithLp.toLp 2 (u, k u) := by
  -- Move `(0, y₀)` to the centre.
  set c : WithLp 2 (Eₛ × Eᵤ) := WithLp.toLp 2 (0, (χ 0).snd)
  have hχc : HasStrictFDerivAt (fun z ↦ χ z - c) χ' 0 := hχ.sub_const c
  have hχc₀ : χ 0 - c = 0 :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp [c, hχ₀]) (by simp [c]))
  obtain ⟨η, hη, K, k, hk, hk₀, hpts, -⟩ :=
    exists_lipschitzOnWith_graph_of_hasStrictFDerivAt hχc (by rw [hχ']; exact ⟨.refl ℝ _, rfl⟩)
      hχc₀ hV
  refine ⟨η, hη, K, fun u ↦ (χ 0).snd + k u, fun u hu w hw ↦ ?_, by simp [hk₀], fun u hu ↦ ?_⟩
  · simpa only [edist_add_left] using hk hu hw
  obtain ⟨z, hz, hzu⟩ := hpts u hu
  refine ⟨z, hz, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · simpa [c] using congrArg (fun w ↦ (WithLp.ofLp w).1) hzu
  · have h : (χ z).snd - (χ 0).snd = k u := by
      simpa [c] using congrArg (fun w ↦ (WithLp.ofLp w).2) hzu
    exact (add_sub_cancel _ _).symm.trans (congrArg _ h)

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
    have h₁ : Real.exp T * Real.exp T = Real.exp (2 * T) := by rw [← Real.exp_add]; ring_nf
    have h₂ : Real.exp T * Real.exp (-T) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (2 * T) * d = Real.exp T * (Real.exp T * d) := by rw [← h₁]; ring
      _ ≤ Real.exp T * (KZ * (Real.exp (-T) * (KA * d))) :=
          mul_le_mul_of_nonneg_left hd (Real.exp_pos T).le
      _ = KA * KZ * d * (Real.exp T * Real.exp (-T)) := by ring
      _ = KA * KZ * d := by rw [h₂, mul_one]
  have hd0 : d = 0 := by
    by_contra hne
    have hdpos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    linarith [mul_lt_mul_of_pos_right hK hdpos]
  rw [hd0, mul_zero] at hz
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hz)

end TauCeti
