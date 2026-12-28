/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import Mathlib.Data.Fin.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sequences
import TauCeti.Dynamics.Flow.Lyapunov
-- Private: used only to keep one limit out of each run of translates.
import TauCeti.Geometry.Symplectic.Floer.Breaking.Levels
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.Sequences.Basic

/-!
# Convergence of connecting orbits to a broken orbit

Let `φ` be a flow of `ℝ` on a compact Hausdorff first-countable space `X` with finitely many rest
points, and let `f : X → ℝ` be a continuous Lyapunov function: it is antitone along every orbit, and
constant only along the orbits of the rest points. A sequence of orbits running from a rest point
`p` to a rest point `q ≠ p` has a subsequence that converges to a *broken orbit*: a chain of orbits
running from `p = y 0` to `y 1`, from `y 1` to `y 2`, …, and from `y ℓ` to `y (ℓ + 1) = q`
(`Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet`). Each orbit of the chain is
the limit of the given orbits after shifts of time, and the shifts of consecutive orbits of the
chain drift infinitely far apart.

This is the topological part of compactness up to breaking for the trajectories of Morse theory and
of Floer theory, where `X` is a compact space of solutions, `φ` the translation flow and `f` the
action. Nothing is assumed about the flow near its rest points.

## Proof

* **Regular values.** The function has finitely many values at rest points. Values
  `v 0 > ⋯ > v m` that are not among them separate those between `f p` and `f q`, so that there is
  at most one of them between two consecutive `v i`
  (`Set.Finite.exists_strictMono_notMem_inter_Icc_eq_singleton`). Each orbit passes through the
  level `v i` at some time `σ i`, and along a subsequence the points reached at the times `σ i`
  converge.
* **Necks.** If the times `σ i` and `σ (i + 1)` drift apart, the limit `g i` at the first runs to a
  rest point `y` and the limit `g (i + 1)` at the second comes from a rest point `y'` with
  `f y = f y'`. Then `y = y'`: otherwise the orbits leave disjoint neighbourhoods of the rest points
  in between, at points accumulating at a point whose orbit has constant value `f y`. This point is
  a rest point outside the neighbourhoods, which is absurd. If instead the times stay close, then
  `g (i + 1)` lies on the orbit of `g i`.
* **Selection.** Keeping one limit from each run of limits on the same orbit gives the chain
  (`TauCeti.Floer.exists_levels_of_translate_or_neck`).

`TauCeti.Dynamics.Flow.Breaking` contains a local version of the neck argument, at a single rest
point with trapping hypotheses in a ball and with no Lyapunov function.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness of spaces of trajectories).
-/

public section

open Filter Function Set Topology

namespace Flow

variable {X : Type*} [TopologicalSpace X] {φ : _root_.Flow ℝ X} {f : X → ℝ}

/-- The translates of a convergent sequence of points of orbits converge to the orbit of the
limit. -/
private theorem tendsto_add_apply {x : ℕ → X} {σ : ℕ → ℝ} {a : X}
    (h : Tendsto (fun n ↦ φ (σ n) (x n)) atTop (𝓝 a)) (T : ℝ) :
    Tendsto (fun n ↦ φ (σ n + T) (x n)) atTop (𝓝 (φ T a)) := by
  simpa only [comp_def, ← φ.map_add, add_comm T] using ((φ.continuous_toFun T).tendsto a).comp h

/-- **Values across a neck.** Let `φ (σ n) (x n) → a` and `φ (σ' n) (x n) → b` with
`σ' n - σ n → ∞`. A function antitone along orbits takes at every point of the orbit of `b` a value
at most its value at every point of the orbit of `a`. -/
private theorem apply_le_apply_of_neck (hf : Continuous f)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x)) {x : ℕ → X} {σ σ' : ℕ → ℝ} {a b : X}
    (ha : Tendsto (fun n ↦ φ (σ n) (x n)) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ φ (σ' n) (x n)) atTop (𝓝 b))
    (hσ : Tendsto (fun n ↦ σ' n - σ n) atTop atTop) (s t : ℝ) : f (φ t b) ≤ f (φ s a) := by
  refine le_of_tendsto_of_tendsto ((hf.tendsto _).comp (tendsto_add_apply hb t))
    ((hf.tendsto _).comp (tendsto_add_apply ha s)) ?_
  filter_upwards [hσ.eventually_ge_atTop (s - t)] with n hn
  exact hanti (x n) (by linarith)

/-- **The two sides of a neck end at the same rest point.** Let `φ (σ n) (x n) → a` and
`φ (σ' n) (x n) → b` with `σ' n - σ n → ∞`, where `a` flows to `y` in forward time and `b` to `y'`
in backward time. If a function `f`, antitone along orbits and constant only along the orbits of
the rest points, which are finite in number, takes the same value at `y` and `y'`, then `y = y'`:
otherwise the necks would accumulate at a point of the same level that is not a rest point. -/
private theorem eq_of_neck [T2Space X] [SeqCompactSpace X] (hf : Continuous f)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hfix : ∀ x, (∀ t, f (φ t x) = f x) → ∀ t, φ t x = x)
    (hfin : {x | ∀ t, φ t x = x}.Finite) {x : ℕ → X} {σ σ' : ℕ → ℝ} {a b y y' : X}
    (ha : Tendsto (fun n ↦ φ (σ n) (x n)) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ φ (σ' n) (x n)) atTop (𝓝 b))
    (hσ : Tendsto (fun n ↦ σ' n - σ n) atTop atTop)
    (hay : a ∈ φ.stableSet y) (hby : b ∈ φ.unstableSet y') (hyy' : f y = f y') : y = y' := by
  by_contra hne
  rw [mem_stableSet] at hay
  rw [mem_unstableSet] at hby
  -- Disjoint open sets `U`, around `y`, and `V`, around `y'` and all other rest points.
  obtain ⟨U, V, hU, hV, hyU, hFV, hUV⟩ := SeparatedNhds.of_finite (finite_singleton y)
    ((hfin.subset sdiff_subset).union (finite_singleton y')) (t := ({x | _} \ {y}) ∪ {y'})
    (by simp [hne])
  have hyU : y ∈ U := hyU rfl
  have hy'V : y' ∈ V := hFV (.inr rfl)
  -- For every `k`, the orbit of some late `x n` leaves `U ∪ V` at a time at distance at least `k`
  -- from both ends of its neck.
  have key (k : ℕ) : ∃ n ≥ k, ∃ ρ, σ n + k ≤ ρ ∧ ρ ≤ σ' n - k ∧ φ ρ (x n) ∈ (U ∪ V)ᶜ := by
    obtain ⟨T, hTU, hTk⟩ :=
      ((hay.eventually (hU.mem_nhds hyU)).and (eventually_ge_atTop (k : ℝ))).exists
    obtain ⟨T', hTV, hTk'⟩ :=
      ((hby.eventually (hV.mem_nhds hy'V)).and (eventually_le_atBot (-k : ℝ))).exists
    obtain ⟨n, hnU, hnV, hnσ, hnk⟩ := (((tendsto_add_apply ha T).eventually (hU.mem_nhds hTU)).and
      (((tendsto_add_apply hb T').eventually (hV.mem_nhds hTV)).and
        ((hσ.eventually_ge_atTop (T - T')).and (eventually_ge_atTop k)))).exists
    have hle : σ n + T ≤ σ' n + T' := by linarith
    by_contra! hcov
    have hpre : IsPreconnected ((fun t ↦ φ t (x n)) '' Icc (σ n + T) (σ' n + T')) :=
      isPreconnected_Icc.image _ (φ.continuous continuous_id continuous_const).continuousOn
    have hsub := hpre.subset_left_of_subset_union hU hV hUV
      (image_subset_iff.2 fun ρ hρ ↦ not_notMem.1
        (hcov n hnk ρ (by linarith [hρ.1]) (by linarith [hρ.2])))
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 hle), hnU⟩
    exact hUV.notMem_of_mem_right hnV (hsub (mem_image_of_mem _ (right_mem_Icc.2 hle)))
  choose n hn ρ hρ hρ' hρU using key
  obtain ⟨z, ψ, hψ, hz⟩ := SeqCompactSpace.tendsto_subseq fun k ↦ φ (ρ k) (x (n k))
  have hnψ : Tendsto (n ∘ ψ) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hψ.tendsto_atTop
  have hψk : Tendsto (fun k ↦ (ψ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  -- The function is constant along the orbit of the limit `z`, which is therefore a rest point.
  have hzc (t : ℝ) : f (φ t z) = f y := le_antisymm
    (ge_of_tendsto' ((hf.tendsto y).comp hay) fun s ↦ apply_le_apply_of_neck hf hanti
      (ha.comp hnψ) hz (tendsto_atTop_mono
        (fun k ↦ le_sub_iff_add_le'.2 (hρ (ψ k))) hψk) s t)
    (hyy' ▸ le_of_tendsto' ((hf.tendsto y').comp hby) fun s ↦ apply_le_apply_of_neck hf hanti
      hz (hb.comp hnψ) (tendsto_atTop_mono
        (fun k ↦ le_sub_comm.1 (hρ' (ψ k))) hψk) t s)
  have hzfix := hfix z fun t ↦ (hzc t).trans (φ.map_zero_apply z ▸ (hzc 0).symm)
  -- But `z` lies outside the open sets `U` and `V`, which cover the rest points.
  have hzU : z ∈ (U ∪ V)ᶜ :=
    (hU.union hV).isClosed_compl.mem_of_tendsto hz (.of_forall fun k ↦ hρU (ψ k))
  by_cases hzy : z = y
  · exact hzU (.inl (hzy ▸ hyU))
  · exact hzU (.inr (hFV (.inl ⟨hzfix, hzy⟩)))

/-- Along points whose orbits all start at `p`, there are times before any prescribed times, by
margins tending to infinity, at which the orbits converge to `p`. -/
private theorem exists_tendsto_of_mem_unstableSet [FirstCountableTopology X] {x : ℕ → X} {p : X}
    (hp : ∀ n, x n ∈ φ.unstableSet p) (σ : ℕ → ℝ) :
    ∃ σ' : ℕ → ℝ, Tendsto (fun n ↦ σ n - σ' n) atTop atTop ∧
      Tendsto (fun n ↦ φ (σ' n) (x n)) atTop (𝓝 p) := by
  obtain ⟨U, hU⟩ := (𝓝 p).exists_antitone_basis
  choose σ' hσ' hσ'U using fun n ↦ ((eventually_le_atBot (σ n - n)).and
    ((mem_unstableSet.1 (hp n)).eventually (hU.mem n))).exists
  exact ⟨σ', tendsto_atTop_mono (fun n ↦ by linarith [hσ' n]) tendsto_natCast_atTop_atTop,
    hU.tendsto hσ'U⟩

/-- **The first limit starts at the common start of the orbits.** -/
private theorem mem_unstableSet_of_tendsto_of_forall_mem [T2Space X] [CompactSpace X]
    [FirstCountableTopology X] (hf : Continuous f) (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hfix : ∀ x, (∀ t, f (φ t x) = f x) → ∀ t, φ t x = x)
    (hfin : {x | ∀ t, φ t x = x}.Finite) {x : ℕ → X} {σ : ℕ → ℝ} {p g : X}
    (hp : ∀ n, x n ∈ φ.unstableSet p) (hpfix : ∀ t, φ t p = p)
    (hg : Tendsto (fun n ↦ φ (σ n) (x n)) atTop (𝓝 g))
    (hval : ∀ y, (∀ t, φ t y = y) → f g ≤ f y → f y ≤ f p → f y = f p) :
    g ∈ φ.unstableSet p := by
  obtain ⟨y, ⟨hy, -⟩, hgy⟩ := exists_tendsto_atBot_of_antitone (φ := φ) isCompact_univ (by simp)
    (C := {x | ∀ t, φ t x = x}) (hanti g) (hfin.inter_of_left univ).countable.isTotallyDisconnected
    (fun _ _ _ _ ↦ hf.continuousAt) fun z _ ↦ hfix z
  obtain ⟨σ', hσ', hpσ'⟩ := exists_tendsto_of_mem_unstableSet hp σ
  have hps : p ∈ φ.stableSet p := self_mem_stableSet_iff.2 hpfix
  have hle : f y ≤ f p := le_of_tendsto' ((hf.tendsto y).comp hgy) fun t ↦ by
    simpa using apply_le_apply_of_neck hf hanti hpσ' hg hσ' 0 t
  have hgu : g ∈ φ.unstableSet y := mem_unstableSet.2 hgy
  rwa [eq_of_neck hf hanti hfix hfin hpσ' hg hσ' hps hgu (hval y hy
    (le_of_mem_unstableSet_of_antitone hgu hf.continuousAt (hanti g)) hle).symm]

/-- **The last limit ends at the common end of the orbits.** -/
private theorem mem_stableSet_of_tendsto_of_forall_mem [T2Space X] [CompactSpace X]
    [FirstCountableTopology X] (hf : Continuous f) (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hfix : ∀ x, (∀ t, f (φ t x) = f x) → ∀ t, φ t x = x)
    (hfin : {x | ∀ t, φ t x = x}.Finite) {x : ℕ → X} {σ : ℕ → ℝ} {q g : X}
    (hq : ∀ n, x n ∈ φ.stableSet q) (hqfix : ∀ t, φ t q = q)
    (hg : Tendsto (fun n ↦ φ (σ n) (x n)) atTop (𝓝 g))
    (hval : ∀ y, (∀ t, φ t y = y) → f y ≤ f g → f q ≤ f y → f y = f q) :
    g ∈ φ.stableSet q := by
  -- Reverse the flow and change the sign of `f`.
  have hrest {x : X} : (∀ t, φ.reverse t x = x) ↔ ∀ t, φ t x = x :=
    ⟨fun h t ↦ by simpa using h (-t), fun h t ↦ by simpa using h (-t)⟩
  rw [← unstableSet_reverse]
  refine mem_unstableSet_of_tendsto_of_forall_mem (φ := φ.reverse) (f := -f) (σ := fun n ↦ -σ n)
    hf.neg (fun x ↦ antitone_reverse_neg (hanti x))
    (fun x hx ↦ hrest.2 (hfix x fun t ↦ by simpa using hx (-t))) (by simpa only [hrest] using hfin)
    (by simpa only [unstableSet_reverse] using hq) (hrest.2 hqfix) (by simpa using hg)
    fun y hy h₁ h₂ ↦ ?_
  simpa using hval y (hrest.1 hy) (by simpa using h₁) (by simpa using h₂)

/-- **Regular values between two rest values.** Let every `x n` run from the rest point `p` to the
rest point `q ≠ p`. There are values `v 0, …, v m`, none of them a value at a rest point,
separating the values at rest points between `f p` and `f q`, and times `σ i n`, increasing in `i`,
at which the orbit of `x n` has value `v i`. -/
private theorem exists_regular_values (hf : Continuous f) (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hfin : {x | ∀ t, φ t x = x}.Finite) {x : ℕ → X} {p q : X}
    (hp : ∀ n, x n ∈ φ.unstableSet p) (hq : ∀ n, x n ∈ φ.stableSet q)
    (hpfix : ∀ t, φ t p = p) (hqfix : ∀ t, φ t q = q) (hpq : f q < f p) :
    ∃ (m : ℕ) (v : Fin (m + 1) → ℝ) (σ : Fin (m + 1) → ℕ → ℝ),
      (∀ i y, (∀ t, φ t y = y) → f y ≠ v i) ∧
      (∀ y, (∀ t, φ t y = y) → v 0 ≤ f y → f y ≤ f p → f y = f p) ∧
      (∀ y, (∀ t, φ t y = y) → f y ≤ v (Fin.last m) → f q ≤ f y → f y = f q) ∧
      (∀ (i : Fin m) y y', (∀ t, φ t y = y) → (∀ t, φ t y' = y') →
        f y ∈ Icc (v i.succ) (v i.castSucc) → f y' ∈ Icc (v i.succ) (v i.castSucc) → f y = f y') ∧
      (∀ i n, f (φ (σ i n) (x n)) = v i) ∧ ∀ (i : Fin m) n, σ i.castSucc n ≤ σ i.succ n := by
  -- Separate the values of `-f` at the rest points, so that the values come in increasing order.
  obtain ⟨m, b, hb, hbC, hb0, hbm, hbp, hbq, hbi⟩ :=
    (hfin.image (-f)).exists_strictMono_notMem_inter_Icc_eq_singleton
      (mem_image_of_mem (-f) hpfix) (mem_image_of_mem (-f) hqfix) (neg_lt_neg hpq)
  have hmem {y : X} (hy : ∀ t, φ t y = y) : -f y ∈ (-f) '' {x | ∀ t, φ t x = x} :=
    mem_image_of_mem (-f) hy
  -- Each orbit takes the value `-b i`, by the intermediate value theorem.
  have hσ (i : Fin (m + 1)) (n : ℕ) : ∃ t, f (φ t (x n)) = -b i := by
    have hlo : f q < -b i := lt_neg_of_lt_neg (((hb.monotone (Fin.le_last i)).trans_lt hbm))
    have hhi : -b i < f p := neg_lt_of_neg_lt (hb0.trans_le (hb.monotone (Fin.zero_le i)))
    exact mem_range_of_exists_le_of_exists_ge
      (hf.comp (φ.continuous continuous_id continuous_const))
      ((((hf.tendsto q).comp (mem_stableSet.1 (hq n))).eventually_lt_const hlo).exists.imp
        fun _ ↦ le_of_lt)
      ((((hf.tendsto p).comp (mem_unstableSet.1 (hp n))).eventually_const_lt hhi).exists.imp
        fun _ ↦ le_of_lt)
  choose σ hσ using hσ
  refine ⟨m, fun i ↦ -b i, σ, fun i y hy h ↦ hbC i ?_, fun y hy h₁ h₂ ↦ ?_, fun y hy h₁ h₂ ↦ ?_,
    fun i y y' hy hy' h h' ↦ ?_, hσ, fun i n ↦ ?_⟩
  · simpa [h] using hmem hy
  · exact neg_injective (hbp.subset ⟨hmem hy, neg_le_neg h₂, neg_le.1 (by simpa using h₁)⟩)
  · exact neg_injective (hbq.subset ⟨hmem hy, le_neg.1 h₁, neg_le_neg h₂⟩)
  · obtain ⟨c, hc⟩ := hbi i
    exact neg_injective ((hc.subset ⟨hmem hy, le_neg.1 h.2, neg_le.1 h.1⟩).trans
      (hc.subset ⟨hmem hy', le_neg.1 h'.2, neg_le.1 h'.1⟩).symm)
  · refine ((hanti (x n)).reflect_lt ?_).le
    simpa only [hσ] using neg_lt_neg (hb (Fin.castSucc_lt_succ (i := i)))

/-- **Consecutive limits.** Let the orbits of the points `x n` pass at times `σ n ≤ σ' n` through
points converging to `g` and `g'`, and let at most one value at rest points lie between `f g'` and
`f g`. If `σ' n - σ n` converges, then `g'` starts wherever `g` does. If it tends to infinity, then
`g` and `g'` meet at a rest point. -/
private theorem translate_or_neck [T2Space X] [CompactSpace X] [FirstCountableTopology X]
    (hf : Continuous f) (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hfix : ∀ x, (∀ t, f (φ t x) = f x) → ∀ t, φ t x = x)
    (hfin : {x | ∀ t, φ t x = x}.Finite) {x : ℕ → X} {σ σ' : ℕ → ℝ} {g g' : X}
    (hg : Tendsto (fun n ↦ φ (σ n) (x n)) atTop (𝓝 g))
    (hg' : Tendsto (fun n ↦ φ (σ' n) (x n)) atTop (𝓝 g'))
    (hval : ∀ y y', (∀ t, φ t y = y) → (∀ t, φ t y' = y') → f y ∈ Icc (f g') (f g) →
      f y' ∈ Icc (f g') (f g) → f y = f y')
    (h : (∃ δ, Tendsto (fun n ↦ σ' n - σ n) atTop (𝓝 δ)) ∨
      Tendsto (fun n ↦ σ' n - σ n) atTop atTop) :
    (∃ δ, Tendsto (fun n ↦ σ' n - σ n) atTop (𝓝 δ) ∧
        ∀ y, g ∈ φ.unstableSet y → g' ∈ φ.unstableSet y) ∨
      (Tendsto (fun n ↦ σ' n - σ n) atTop atTop ∧ ∃ y, (∀ t, φ t y = y) ∧
        g ∈ φ.stableSet y ∧ g' ∈ φ.unstableSet y) := by
  rcases h with ⟨δ, hδ⟩ | h
  · refine .inl ⟨δ, hδ, fun y hy ↦ ?_⟩
    -- The limit `g'` is the translate of `g` by `δ`.
    exact φ.apply_eq_of_tendsto_sub hg hg' hδ ▸ isInvariant_unstableSet φ y δ hy
  · have hC := (hfin.inter_of_left univ).countable.isTotallyDisconnected
    obtain ⟨y, ⟨hy, -⟩, hlim⟩ := exists_tendsto_atTop_of_antitone (φ := φ)
      (C := {x | ∀ t, φ t x = x}) isCompact_univ (by simp) (hanti g) hC
      (fun _ _ _ _ ↦ hf.continuousAt) fun z _ ↦ hfix z
    obtain ⟨y', ⟨hy', -⟩, hlim'⟩ := exists_tendsto_atBot_of_antitone (φ := φ)
      (C := {x | ∀ t, φ t x = x}) isCompact_univ (by simp) (hanti g') hC
      (fun _ _ _ _ ↦ hf.continuousAt) fun z _ ↦ hfix z
    have hgy : g ∈ φ.stableSet y := mem_stableSet.2 hlim
    have hgy' : g' ∈ φ.unstableSet y' := mem_unstableSet.2 hlim'
    have hle (s t : ℝ) := apply_le_apply_of_neck hf hanti hg hg' h s t
    have hyy' : f y = f y' := hval y y' hy hy'
      ⟨ge_of_tendsto' ((hf.tendsto y).comp hlim) fun t ↦ by simpa using hle t 0,
        le_of_mem_stableSet_of_antitone hgy hf.continuousAt (hanti g)⟩
      ⟨le_of_mem_unstableSet_of_antitone hgy' hf.continuousAt (hanti g'),
        le_of_tendsto' ((hf.tendsto y').comp hlim') fun t ↦ by simpa using hle 0 t⟩
    exact .inr ⟨h, y, hy, hgy,
      eq_of_neck hf hanti hfix hfin hg hg' h hgy hgy' hyy' ▸ hgy'⟩

/-- **Connecting orbits converge to a broken orbit.** Let `φ` be a flow of `ℝ` on a compact
Hausdorff first-countable space `X`, with finitely many rest points, and let `f : X → ℝ` be a
continuous function that is antitone along every orbit, and constant only along the orbits of the
rest points. Let the points `x n` lie on orbits running from `p` to `q`, for two fixed points
`p ≠ q` of `X`, which are then rest points.

Then there are a subsequence `ψ`, a number `ℓ`, shifts `τ 0, …, τ ℓ` whose consecutive differences
tend to infinity, points `g 0, …, g ℓ` and rest points `p = y 0, y 1, …, y (ℓ + 1) = q`, such that
`φ (τ j n) (x (ψ n))` converges to `g j`, the orbit of `g j` runs from `y j` to `y (j + 1)`, and
`f (y (j + 1)) < f (g j) < f (y j)`. In particular no `g j` is a rest point, and the `y j` are
pairwise distinct. -/
theorem exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet [T2Space X] [CompactSpace X]
    [FirstCountableTopology X] (hf : Continuous f) (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hfix : ∀ x, (∀ t, f (φ t x) = f x) → ∀ t, φ t x = x)
    (hfin : {x | ∀ t, φ t x = x}.Finite) {x : ℕ → X} {p q : X} (hpq : p ≠ q)
    (hx : ∀ n, x n ∈ φ.unstableSet p ∩ φ.stableSet q) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ, ∃ g : Fin (ℓ + 1) → X,
      ∃ y : Fin (ℓ + 2) → X, y 0 = p ∧ y (Fin.last (ℓ + 1)) = q ∧ (∀ i t, φ t (y i) = y i) ∧
        (∀ j, Tendsto (fun n ↦ φ (τ j n) (x (ψ n))) atTop (𝓝 (g j))) ∧
        (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
        (∀ j, g j ∈ φ.unstableSet (y j.castSucc) ∩ φ.stableSet (y j.succ)) ∧
        ∀ j, f (y j.succ) < f (g j) ∧ f (g j) < f (y j.castSucc) := by
  have hp (n : ℕ) := (hx n).1
  have hq (n : ℕ) := (hx n).2
  have hpfix := fixed_of_mem_unstableSet (hp 0)
  have hqfix := fixed_of_mem_stableSet (hq 0)
  -- The function decreases strictly from `p` to `q`.
  have hge := le_of_mem_unstableSet_of_antitone (hp 0) hf.continuousAt (hanti _)
  have hle := le_of_mem_stableSet_of_antitone (hq 0) hf.continuousAt (hanti _)
  have hlt : f q < f p := by
    refine lt_of_le_of_ne (hle.trans hge) fun heq ↦ hpq ?_
    have hrest := hfix (x 0) fun t ↦ le_antisymm
      ((le_of_mem_unstableSet_of_antitone (isInvariant_unstableSet φ p t (hp 0)) hf.continuousAt
        (hanti _)).trans (heq ▸ hle))
      (hge.trans (heq ▸ le_of_mem_stableSet_of_antitone (isInvariant_stableSet φ q t (hq 0))
        hf.continuousAt (hanti _)))
    have hp0 := mem_unstableSet.1 (hp 0)
    have hq0 := mem_stableSet.1 (hq 0)
    simp only [hrest] at hp0 hq0
    exact (tendsto_nhds_unique hp0 tendsto_const_nhds).trans
      (tendsto_nhds_unique tendsto_const_nhds hq0)
  obtain ⟨m, v, σ, hv, hvp, hvq, hvi, hσ, hσle⟩ :=
    exists_regular_values hf hanti hfin hp hq hpfix hqfix hlt
  -- Along a common subsequence the orbits converge at the times `σ i`, and the differences of
  -- consecutive times converge or tend to infinity.
  obtain ⟨G, ψ₁, hψ₁, hG⟩ := SeqCompactSpace.tendsto_subseq fun n i ↦ φ (σ i n) (x n)
  obtain ⟨ψ₂, hψ₂, hdiff⟩ := TauCeti.exists_subseq_forall_tendsto_or_tendsto_atTop
    (x := fun (i : Fin m) n ↦ σ i.succ (ψ₁ n) - σ i.castSucc (ψ₁ n)) fun i ↦
      ⟨0, forall_mem_range.2 fun n ↦ sub_nonneg.2 (hσle i _)⟩
  have hG' (i : Fin (m + 1)) :
      Tendsto (fun n ↦ φ (σ i (ψ₁ (ψ₂ n))) (x (ψ₁ (ψ₂ n)))) atTop (𝓝 (G i)) :=
    (tendsto_pi_nhds.1 hG i).comp hψ₂.tendsto_atTop
  have hGv (i : Fin (m + 1)) : f (G i) = v i :=
    tendsto_nhds_unique ((hf.tendsto _).comp (hG' i))
      (tendsto_const_nhds.congr fun n ↦ (hσ i _).symm)
  obtain ⟨ℓ, r, y, hy0, hyl, hy, hlev, hdiv, -⟩ :=
    TauCeti.Floer.exists_levels_of_translate_or_neck (P := fun y ↦ ∀ t, φ t y = y)
      (S := fun g y ↦ g ∈ φ.unstableSet y) (T := fun g y ↦ g ∈ φ.stableSet y) m
      (fun i n ↦ σ i (ψ₁ (ψ₂ n))) G p q hpfix hqfix
      (mem_unstableSet_of_tendsto_of_forall_mem hf hanti hfix hfin (fun n ↦ hp _) hpfix (hG' 0)
        (by simpa only [hGv] using hvp))
      (mem_stableSet_of_tendsto_of_forall_mem hf hanti hfix hfin (fun n ↦ hq _) hqfix
        (hG' (Fin.last m)) (by simpa only [hGv] using hvq))
      fun i ↦ translate_or_neck hf hanti hfix hfin (hG' i.castSucc) (hG' i.succ)
        (by simpa only [hGv] using hvi i) (hdiff i)
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ℓ, fun j n ↦ σ (r j) (ψ₁ (ψ₂ n)), fun j ↦ G (r j), y, hy0, hyl, hy,
    fun j ↦ hG' (r j), hdiv, hlev, fun j ↦ ⟨lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne ?_ ?_⟩⟩
  · exact le_of_mem_stableSet_of_antitone (hlev j).2 hf.continuousAt (hanti _)
  · exact hGv (r j) ▸ hv (r j) _ (hy _)
  · exact le_of_mem_unstableSet_of_antitone (hlev j).1 hf.continuousAt (hanti _)
  · exact hGv (r j) ▸ (hv (r j) _ (hy _)).symm

end Flow
