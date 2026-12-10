/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.UniformTime
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousOn.NhdsWithin

/-!
# Extending solutions of nonautonomous ODEs past a finite endpoint

Let `E` be a real Banach space and `V : ℝ × E → E` a time-dependent vector field. Near a point
`(t₀, x₀)` assume `V` continuous and Lipschitz in the state, uniformly in time: there are a
neighbourhood `s` of `(t₀, x₀)` and a constant `K` such that `V (r, ·)` is `K`-Lipschitz on the
slice `{x | (r, x) ∈ s}` for every time `r`. No regularity in time beyond continuity is assumed.
This is the setting of horizontal lifts `y' = A (γ t, y) γ' t` along a `C¹` path `γ`, whose
velocity is merely continuous. The Picard–Lindelöf theorem on a fixed box around `(t₀, x₀)` then
gives solutions through all nearby initial states at all nearby initial times on one common time
interval, staying in any prescribed neighbourhood of `(t₀, x₀)`
(`TauCeti.exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem`
in `TauCeti.Analysis.ODE.UniformTime`).

Consequently a solution `γ` of `γ' t = V (t, γ t)` on `Ioo a b`, with `b` finite, extends to a
solution on a strictly longer interval `Ioo a c` as soon as it accumulates as `t → b⁻` at a state
`y` near which `V` satisfies these hypotheses: the local solution through a point `(t₁, γ t₁)`
close to `(b, y)` lives past `b` and agrees with `γ` by uniqueness. No hypothesis on `V` along the
rest of the curve is needed. For a field continuous on an open set `U ⊆ ℝ × E` and Lipschitz in
the state, locally uniformly in time, on `U`, a solution whose states return near `b` to a compact
set `K` with `{b} × K ⊆ U` therefore extends past `b`. Contrapositively, the graph `t ↦ (t, γ t)`
of a solution admitting no extension past `b` eventually leaves every compact subset of `U` as
`t → b⁻`.

The same holds at a finite left endpoint `a`, by reversing time.

## Main results

* `TauCeti.ode_exists_gt_of_mapClusterPt`: the extension criterion at a finite right endpoint,
  and `TauCeti.ode_exists_lt_of_mapClusterPt` at a finite left endpoint.
* `TauCeti.ode_hasDerivWithinAt_Ici_of_continuousWithinAt` and
  `TauCeti.ode_hasDerivWithinAt_Iic_of_continuousWithinAt`: a solution on an open interval which is
  continuous at an endpoint, where the field is continuous, solves the equation there with a
  one-sided derivative.
* `TauCeti.ode_hasDerivAt_comp_neg` and `TauCeti.ode_lipschitzOnWith_neg`: reversing time turns
  a solution, and the Lipschitz bound in the state, into those of `z' t = -V (-t, z t)`;
  `TauCeti.ode_isOpen_neg` and `TauCeti.ode_continuousOn_neg` carry openness of `U` and
  continuity of `V` on it over to the reflected set `{(t, x) | (-t, x) ∈ U}`.
* `TauCeti.ode_exists_gt_of_frequently_mem` and `TauCeti.ode_exists_lt_of_frequently_mem`:
  a solution returning to a compact set of states near the endpoint extends past it.
* `TauCeti.ode_eventually_prodMk_notMem_nhdsLT` and `TauCeti.ode_eventually_prodMk_notMem_nhdsGT`:
  the graph of a nonextendable solution eventually leaves every compact subset of `U`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.6, Corollary 2.15.
-/

public section

open Set Filter Topology Metric ODE
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace TauCeti

variable {V : ℝ × E → E} {U : Set (ℝ × E)} {γ : ℝ → E} {a b : ℝ}

/-- **The finite-endpoint extension criterion for nonautonomous ODEs.** Let `γ` solve
`γ' t = V (t, γ t)` on `Ioo a b` and accumulate at `y` as `t → b⁻`. If `V` is continuous near
`(b, y)` and Lipschitz in the state, uniformly in time, near `(b, y)`, then `γ` extends to a
solution on a strictly longer interval `Ioo a c`. -/
theorem ode_exists_gt_of_mapClusterPt {y : E} (hVc : ∀ᶠ p in 𝓝 (b, y), ContinuousAt V p)
    (hVL : ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (b, y) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) (hy : MapClusterPt y (𝓝[<] b) γ) :
    ∃ c > b, ∃ δ : ℝ → E, (∀ t ∈ Ioo a c, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) := by
  obtain ⟨K, s, hs, hK⟩ := hVL
  -- Local solutions near `(b, y)` stay in the interior of `s`, where `V` is Lipschitz.
  obtain ⟨r, hr, τ, hτ, hloc⟩ :=
    exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem hVc
      ⟨K, s, hs, hK⟩ (interior_mem_nhds.2 hs)
  rcases le_or_gt b a with hba | hab
  · -- The interval `Ioo a b` is empty: any local solution near `b` will do.
    obtain ⟨z, -, hz⟩ := hloc b ⟨by linarith, by linarith⟩ y (mem_closedBall_self hr.le)
    exact ⟨b + τ, by linarith, z, fun t ht ↦ (hz t ⟨by linarith [ht.1], ht.2⟩).1,
      fun t ht ↦ absurd (ht.1.trans ht.2) hba.not_gt⟩
  -- A time `t₁ ∈ (b - τ, b)` after `a` at which `γ` is within `r` of `y`, and the local solution
  -- `z` through `γ t₁` at time `t₁`, defined on `(b - τ, b + τ)`.
  have hmem : Ioo (max a (b - τ)) b ∈ 𝓝[<] b := Ioo_mem_nhdsLT (max_lt hab (by linarith))
  obtain ⟨t₁, ht₁y, ht₁⟩ :=
    ((mapClusterPt_iff_frequently.1 hy _ (closedBall_mem_nhds y hr)).and_eventually hmem).exists
  have ht₁τ : b - τ < t₁ := (le_max_right _ _).trans_lt ht₁.1
  obtain ⟨z, hz₁, hz⟩ := hloc t₁ ⟨ht₁τ, by linarith [ht₁.2]⟩ _ ht₁y
  have hIz {t : ℝ} (ht : t ∈ Ioo (max a (b - τ)) b) : t ∈ Ioo (b - τ) (b + τ) :=
    ⟨(le_max_right _ _).trans_lt ht.1, by linarith [ht.2]⟩
  have hIγ {t : ℝ} (ht : t ∈ Ioo (max a (b - τ)) b) : t ∈ Ioo a b :=
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  -- The two solutions agree on `(max a (b - τ), b)` by uniqueness.
  have heq : EqOn z γ (Ioo (max a (b - τ)) b) :=
    isPreconnected_Ioo.ode_eqOn
      (fun t ht ↦ ⟨K, s, mem_interior_iff_mem_nhds.1 (hz t (hIz ht)).2, hK⟩) ht₁ hz₁
      (fun t ht ↦ (hz t (hIz ht)).1.hasDerivWithinAt) (fun t ht ↦ (hγ t (hIγ ht)).hasDerivWithinAt)
  -- Glue `γ` on `(a, b)` to `z` from `b` on.
  refine ⟨b + τ, by linarith, (Ioo a b).piecewise γ z, fun t ht ↦ ?_, piecewise_eqOn _ _ _⟩
  rcases le_or_gt t t₁ with htt₁ | htt₁
  · have htab : t ∈ Ioo a b := ⟨ht.1, htt₁.trans_lt ht₁.2⟩
    have hev : (Ioo a b).piecewise γ z =ᶠ[𝓝 t] γ :=
      eventually_of_mem (Ioo_mem_nhds htab.1 htab.2) fun u hu ↦ piecewise_eq_of_mem _ _ _ hu
    rw [hev.eq_of_nhds]
    exact (hγ t htab).congr_of_eventuallyEq hev
  · have hev : (Ioo a b).piecewise γ z =ᶠ[𝓝 t] z := by
      refine eventually_of_mem (Ioo_mem_nhds htt₁ ht.2) fun u hu ↦ ?_
      by_cases hub : u ∈ Ioo a b
      · rw [piecewise_eq_of_mem _ _ _ hub]
        exact (heq ⟨ht₁.1.trans hu.1, hub.2⟩).symm
      · exact piecewise_eq_of_notMem _ _ _ hub
    rw [hev.eq_of_nhds]
    exact (hz t ⟨by linarith, ht.2⟩).1.congr_of_eventuallyEq hev

omit [CompleteSpace E] in
/-- **Time reversal of a solution.** If `γ` solves `γ' t = V (t, γ t)` on `Ioo a b`, then
`t ↦ γ (-t)` solves the time-reversed equation `z' t = -V (-t, z t)` on `Ioo (-b) (-a)`. -/
theorem ode_hasDerivAt_comp_neg (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) :
    ∀ t ∈ Ioo (-b) (-a), HasDerivAt (fun u ↦ γ (-u)) (-V (-t, γ (-t))) t := by
  intro t ht
  have h := (hγ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)
  rwa [neg_one_smul] at h

omit [CompleteSpace E] in
/-- **A solution solves the equation at a left endpoint where it is continuous.** If `γ` solves
`γ' t = V (t, γ t)` on `Ioo a b`, is continuous from the right at `a`, and `V` is continuous at
`(a, γ a)`, then `γ` has right derivative `V (a, γ a)` at `a`. -/
theorem ode_hasDerivWithinAt_Ici_of_continuousWithinAt (hab : a < b)
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) (hγc : ContinuousWithinAt γ (Ioi a) a)
    (hV : ContinuousAt V (a, γ a)) : HasDerivWithinAt γ (V (a, γ a)) (Ici a) a := by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht ↦ (hγ t ht).differentiableAt.differentiableWithinAt)
    (hγc.mono Ioo_subset_Ioi_self) (Ioo_mem_nhdsGT hab) ?_
  refine (hV.tendsto.comp (continuousWithinAt_id.prodMk hγc).tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht using ((hγ t ht).deriv).symm

omit [CompleteSpace E] in
/-- **A solution solves the equation at a right endpoint where it is continuous.** If `γ` solves
`γ' t = V (t, γ t)` on `Ioo a b`, is continuous from the left at `b`, and `V` is continuous at
`(b, γ b)`, then `γ` has left derivative `V (b, γ b)` at `b`. -/
theorem ode_hasDerivWithinAt_Iic_of_continuousWithinAt (hab : a < b)
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) (hγc : ContinuousWithinAt γ (Iio b) b)
    (hV : ContinuousAt V (b, γ b)) : HasDerivWithinAt γ (V (b, γ b)) (Iic b) b := by
  refine hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht ↦ (hγ t ht).differentiableAt.differentiableWithinAt)
    (hγc.mono Ioo_subset_Iio_self) (Ioo_mem_nhdsLT hab) ?_
  refine (hV.tendsto.comp (continuousWithinAt_id.prodMk hγc).tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht using ((hγ t ht).deriv).symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **Time reversal of the Lipschitz bound.** If `V` is Lipschitz in the state, uniformly in time,
near `(-t, x)`, then the time-reversed field `(r, x) ↦ -V (-r, x)` is Lipschitz in the state,
uniformly in time, near `(t, x)`, with the same constant. -/
theorem ode_lipschitzOnWith_neg {t : ℝ} {x : E}
    (hVL : ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (-t, x) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s}) :
    ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (t, x) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ -V (-r, x)) {x | (r, x) ∈ s} := by
  obtain ⟨K, s, hs, hK⟩ := hVL
  exact ⟨K, (fun p : ℝ × E ↦ (-p.1, p.2)) ⁻¹' s,
    (by fun_prop : Continuous fun p : ℝ × E ↦ (-p.1, p.2)).continuousAt.preimage_mem_nhds hs,
    fun r ↦ (hK (-r)).neg⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **Time reversal of the domain.** The reflected set `{(t, x) | (-t, x) ∈ U}` of an open set
`U` is open. -/
theorem ode_isOpen_neg (hU : IsOpen U) : IsOpen {p : ℝ × E | (-p.1, p.2) ∈ U} :=
  hU.preimage (by fun_prop)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **Time reversal of continuity.** If `V` is continuous on `U`, then the time-reversed field
`(t, x) ↦ -V (-t, x)` is continuous on the reflected set `{(t, x) | (-t, x) ∈ U}`. -/
theorem ode_continuousOn_neg (hVc : ContinuousOn V U) :
    ContinuousOn (fun p : ℝ × E ↦ -V (-p.1, p.2)) {p | (-p.1, p.2) ∈ U} :=
  (hVc.comp (by fun_prop : Continuous fun p : ℝ × E ↦ (-p.1, p.2)).continuousOn
    fun _ hp ↦ hp).neg

/-- **The finite-endpoint extension criterion at the left endpoint.** Let `γ` solve
`γ' t = V (t, γ t)` on `Ioo a b` and accumulate at `y` as `t → a⁺`. If `V` is continuous near
`(a, y)` and Lipschitz in the state, uniformly in time, near `(a, y)`, then `γ` extends to a
solution on a strictly longer interval `Ioo c b`. -/
theorem ode_exists_lt_of_mapClusterPt {y : E} (hVc : ∀ᶠ p in 𝓝 (a, y), ContinuousAt V p)
    (hVL : ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (a, y) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) (hy : MapClusterPt y (𝓝[>] a) γ) :
    ∃ c < a, ∃ δ : ℝ → E, (∀ t ∈ Ioo c b, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) := by
  -- Reverse time: `t ↦ γ (-t)` solves the equation of the field `(t, x) ↦ -V (-t, x)` on
  -- `Ioo (-b) (-a)`, and accumulates at `y` as `t → (-a)⁻`.
  have hσc : Continuous fun p : ℝ × E ↦ (-p.1, p.2) := by fun_prop
  have hσt : Tendsto (fun p : ℝ × E ↦ (-p.1, p.2)) (𝓝 (-a, y)) (𝓝 (a, y)) := by
    simpa using hσc.tendsto (-a, y)
  have hσy : MapClusterPt y (𝓝[<] (-a)) fun t ↦ γ (-t) := by
    refine MapClusterPt.of_comp (φ := Neg.neg) (p := 𝓝[>] a) ?_ ?_
    · simpa using tendsto_neg_nhdsGT_neg (a := -a)
    · simpa [Function.comp_def] using hy
  obtain ⟨c, hc, δ, hδ, hδγ⟩ := ode_exists_gt_of_mapClusterPt (V := fun p ↦ -V (-p.1, p.2))
    ((hσt.eventually hVc).mono fun _ hp ↦
      (hp.comp (f := fun p : ℝ × E ↦ (-p.1, p.2)) hσc.continuousAt).neg)
    (ode_lipschitzOnWith_neg (by rwa [neg_neg])) (ode_hasDerivAt_comp_neg hγ) hσy
  refine ⟨-c, by linarith, fun t ↦ δ (-t), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa using ode_hasDerivAt_comp_neg (V := fun p ↦ -V (-p.1, p.2)) hδ t (by simpa using ht)
  · simpa using hδγ (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Compact containment forces extension.** Let `V` be continuous on an open set `U` and
Lipschitz in the state, locally uniformly in time, on `U`. A solution of `γ' t = V (t, γ t)` on
`Ioo a b` which returns, at times arbitrarily close to `b`, to a compact set `K` of states with
`{b} × K ⊆ U` extends to a solution on a strictly longer interval `Ioo a c`. -/
theorem ode_exists_gt_of_frequently_mem (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) {K : Set E} (hK : IsCompact K)
    (hKU : ∀ y ∈ K, (b, y) ∈ U) (hγK : ∃ᶠ t in 𝓝[<] b, γ t ∈ K) :
    ∃ c > b, ∃ δ : ℝ → E, (∀ t ∈ Ioo a c, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) :=
  let ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt_of_frequently hγK
  ode_exists_gt_of_mapClusterPt (hVc.eventually_continuousAt (hU.mem_nhds (hKU y hyK)))
    (hVL _ (hKU y hyK)) hγ hy

/-- **Compact containment forces extension at the left endpoint.** Let `V` be continuous on an
open set `U` and Lipschitz in the state, locally uniformly in time, on `U`. A solution of
`γ' t = V (t, γ t)` on `Ioo a b` which returns, at times arbitrarily close to `a`, to a compact
set `K` of states with `{a} × K ⊆ U` extends to a solution on a strictly longer interval
`Ioo c b`. -/
theorem ode_exists_lt_of_frequently_mem (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) {K : Set E} (hK : IsCompact K)
    (hKU : ∀ y ∈ K, (a, y) ∈ U) (hγK : ∃ᶠ t in 𝓝[>] a, γ t ∈ K) :
    ∃ c < a, ∃ δ : ℝ → E, (∀ t ∈ Ioo c b, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) :=
  let ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt_of_frequently hγK
  ode_exists_lt_of_mapClusterPt (hVc.eventually_continuousAt (hU.mem_nhds (hKU y hyK)))
    (hVL _ (hKU y hyK)) hγ hy

/-- **The escape lemma for nonautonomous ODEs.** Let `V` be continuous on an open set `U` and
Lipschitz in the state, locally uniformly in time, on `U`. The graph `t ↦ (t, γ t)` of a solution
of `γ' t = V (t, γ t)` on `Ioo a b` that admits no extension past its finite right endpoint `b`
eventually leaves every compact subset of `U` as `t → b⁻`. -/
theorem ode_eventually_prodMk_notMem_nhdsLT (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t)
    (hmax : ∀ c > b, ∀ δ : ℝ → E, (∀ t ∈ Ioo a c, HasDerivAt δ (V (t, δ t)) t) →
      ¬EqOn δ γ (Ioo a b))
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∀ᶠ t in 𝓝[<] b, (t, γ t) ∉ C := by
  refine not_frequently.1 fun h ↦ ?_
  obtain ⟨y, hyC, hy⟩ := hC.exists_mem_mapClusterPt_of_frequently_prodMk_mem nhdsWithin_le_nhds h
  obtain ⟨c, hc, δ, hδ, hδγ⟩ := ode_exists_gt_of_mapClusterPt
    (hVc.eventually_continuousAt (hU.mem_nhds (hCU hyC))) (hVL _ (hCU hyC)) hγ hy
  exact hmax c hc δ hδ hδγ

/-- **The escape lemma at the left endpoint.** Let `V` be continuous on an open set `U` and
Lipschitz in the state, locally uniformly in time, on `U`. The graph `t ↦ (t, γ t)` of a solution
of `γ' t = V (t, γ t)` on `Ioo a b` that admits no extension before its finite left endpoint `a`
eventually leaves every compact subset of `U` as `t → a⁺`. -/
theorem ode_eventually_prodMk_notMem_nhdsGT (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t)
    (hmax : ∀ c < a, ∀ δ : ℝ → E, (∀ t ∈ Ioo c b, HasDerivAt δ (V (t, δ t)) t) →
      ¬EqOn δ γ (Ioo a b))
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∀ᶠ t in 𝓝[>] a, (t, γ t) ∉ C := by
  refine not_frequently.1 fun h ↦ ?_
  obtain ⟨y, hyC, hy⟩ := hC.exists_mem_mapClusterPt_of_frequently_prodMk_mem nhdsWithin_le_nhds h
  obtain ⟨c, hc, δ, hδ, hδγ⟩ := ode_exists_lt_of_mapClusterPt
    (hVc.eventually_continuousAt (hU.mem_nhds (hCU hyC))) (hVL _ (hCU hyC)) hγ hy
  exact hmax c hc δ hδ hδγ

end TauCeti
