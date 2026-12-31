/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.UniversalCoverBranch
public import TauCeti.Topology.Homotopy.Path
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The global branch of a germ on a simply connected domain

`Monodromy.lean` proves that analytic continuation along a path depends on the path only through
its homotopy class. This file draws the conclusion that makes monodromy usable: **on a simply
connected domain, a germ that continues along every path is the germ of a single holomorphic
function on the whole domain**. Equivalently, on such a domain continuation creates no new
branches, so "multi-valued analytic function" is a phenomenon of the topology of the domain and
not of the germ.

The hypothesis is `TauCeti.ContinuesInside f₀ U z₀` from `Conformal/Continuation/Basic.lean`:
the germ of `f₀` at `z₀` continues along *every* path in `U` issuing from `z₀`. It is exactly what a
holomorphic function on `U` supplies (`TauCeti.ContinuesInside.of_differentiableOn`), and by the
two-way form below it is supplied by nothing else once `U` is simply connected.

## Main results

* `TauCeti.ContinuesInside.eventuallyEq_at_one` — **path independence**: on a simply connected `U`,
  two continuations of one germ along two paths in `U` with the same endpoints end at the same
  germ.
* `TauCeti.ContinuesInside.exists_analyticOnNhd` — **the monodromy theorem for a simply connected
  domain**: a germ that continues along every path of a simply connected open `U` is the germ of
  a function analytic on all of `U`.
* `TauCeti.continuesInside_iff_exists_analyticOnNhd` — the two-way form on a simply connected open
  set: continuable along every path inside `U` ⟺ the germ of a function analytic on `U`.
* `TauCeti.exists_analyticOnNhd_of_forall_exists_nhds` — on a simply connected open `U`, a germ with
  a property that extends locally is the germ of a function analytic on `U` with that property
  everywhere.
* `TauCeti.exists_analyticOnNhd_forall_mem` — on a simply connected open `U`, a germ with values in
  sets `S z` that are locally the values of finitely many analytic functions, for instance a germ of
  roots of a polynomial depending on `z`, extends to all of `U` with values in the same sets.

The branch produced is unique as soon as `U` is preconnected, by the identity principle
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`); no uniqueness statement is added here.

## The construction

Path independence is monodromy plus simple connectivity: two paths in `U` with the same endpoints
are joined by a homotopy whose every intermediate path is again inside `U`
(`Path.exists_homotopy_forall_mem_of_isSimplyConnected`), which lifts into `↥U` so
`TauCeti.ContinuesInside.eventuallyEq_of_homotopic` applies directly.

The global branch is `F w = (value at w of the terminal germ of a continuation to w)`, chosen once
per point of `U` by path connectedness; path independence says the choice does not matter. The
work is in showing `F` analytic, that is, in comparing the terminal germs at two *different*
points. The comparison uses the metric stability of continuation
(`TauCeti.IsAnalyticContinuationAlong.exists_isAnalyticContinuationAlong_of_dist_lt`): a
continuation along a path `δ` ending at `z` is carried by a family that continues along *every*
path uniformly `ρ`-close to `δ`, so the sheared path `x ↦ δ x + x • (w - z)`, which ends at a
nearby `w`, is continued by that same family. The shear leaves `δ` by less than `ρ`, and by less
than the distance from the compact set `δ '' I` to the complement of `U`, so it stays inside `U`
and path independence applies to it. Hence `F` agrees near `z` with a fixed analytic
representative of the terminal germ at `z`, which is what analyticity at `z` needs. The same
identification at `z₀`, applied to the constant path, is what gives `F` the prescribed germ
there.

## Generality

The germ carried is the germ of a map `ℂ → E` into a complex Banach space, as in
`Continuation/Basic.lean`, where the choice is discussed; the conformal-mapping consumers
instantiate `E = ℂ`. The domain `U` is a subset of `ℂ` throughout: it is the topology of `U` that
the theorem is about, and the shear that moves the endpoint of a path is a statement about paths
in `ℂ`.

## Use

This is the monodromy theorem (continuations along homotopic paths agree) in the form its
consumers use: the passage from local germ data to a single-valued function on a simply connected
domain, which is what reflection and analytic continuation hand to their consumers.

## Relation to Mathlib

Mathlib has the abstract monodromy statement `IsLocalHomeomorph.monodromy_theorem` and the lifting
criterion `IsCoveringMap.existsUnique_continuousMap_lifts` for a simply connected base
(`Mathlib/Topology/Homotopy/Lifting.lean`), but consuming them for germs of holomorphic functions
require the étale space of those germs as a topological space, which Mathlib does not have;
`TauCeti/Analysis/Complex/HolomorphicSheaf.lean` builds it and `Conformal/Continuation/Etale.lean`
supplies the continuation/lift correspondence needed to apply the abstract theorem to it.
Mathlib's simple-connectivity and path
homotopy APIs are consumed rather than restated: `IsSimplyConnected.isPathConnected` here, and
`SimplyConnectedSpace.paths_homotopic` with `Path.Homotopy.map` through
`Path.exists_homotopy_forall_mem_of_isSimplyConnected`. So is its metric thickening of a compact
set.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 8 §1.3.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX §3.
* W. Rudin, *Real and Complex Analysis*, Ch. 16 (the monodromy theorem).
-/

public section

namespace TauCeti

open Filter Metric Set Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set ℂ} {z₀ : ℂ} {f₀ : ℂ → E} {γ δ : I → ℂ} {f g : I → ℂ → E}

/-! ### Path independence and the global branch -/

namespace ContinuesInside

/-- **Path independence of continuation on a simply connected domain.** Two continuations of one
germ, along two paths in `U` that start at `z₀` and share their endpoint, carry the same germ at
the endpoint. -/
theorem eventuallyEq_at_one (hUc : IsSimplyConnected U) (H : ContinuesInside f₀ U z₀)
    (hγ : Continuous γ) (hγU : ∀ x, γ x ∈ U) (hγ0 : γ 0 = z₀)
    (hδ : Continuous δ) (hδU : ∀ x, δ x ∈ U) (hδ0 : δ 0 = z₀) (hend : δ 1 = γ 1)
    (hf : IsAnalyticContinuationAlong f γ univ) (hf0 : f 0 =ᶠ[𝓝 z₀] f₀)
    (hg : IsAnalyticContinuationAlong g δ univ) (hg0 : g 0 =ᶠ[𝓝 z₀] f₀) :
    f 1 =ᶠ[𝓝 (γ 1)] g 1 := by
  -- Simple connectivity joins the two paths by a homotopy that stays in `U`, which lifts into
  -- `↥U` so `eventuallyEq_of_homotopic` applies.
  let P : Path z₀ (γ 1) := { toFun := γ, continuous_toFun := hγ, source' := hγ0, target' := rfl }
  let Q : Path z₀ (γ 1) := { toFun := δ, continuous_toFun := hδ, source' := hδ0, target' := hend }
  obtain ⟨K, hKmem⟩ :=
    Path.exists_homotopy_forall_mem_of_isSimplyConnected hUc (p := P) (q := Q) hγU hδU
  let P' : Path (⟨z₀, hγ0 ▸ hγU 0⟩ : U) ⟨γ 1, hγU 1⟩ :=
    { toFun := fun t => ⟨γ t, hγU t⟩, continuous_toFun := hγ.subtype_mk _,
      source' := Subtype.ext hγ0, target' := rfl }
  let Q' : Path (⟨z₀, hγ0 ▸ hγU 0⟩ : U) ⟨γ 1, hγU 1⟩ :=
    { toFun := fun t => ⟨δ t, hδU t⟩, continuous_toFun := hδ.subtype_mk _,
      source' := Subtype.ext hδ0, target' := Subtype.ext hend }
  have hPQ : Path.Homotopic P' Q' := ⟨{
    toFun := fun p => ⟨K p, hKmem p.1 p.2⟩
    continuous_toFun := K.continuous.subtype_mk _
    map_zero_left := fun x => Subtype.ext (by simp [P, P'])
    map_one_left := fun x => Subtype.ext (by simp [Q, Q'])
    prop' := fun t x hx => by rcases hx with rfl | rfl <;> exact Subtype.ext (by simp [P', hγ0]) }⟩
  exact H.eventuallyEq_of_homotopic hPQ hf hf0 hg hg0

/-- **A nearby path with a prescribed endpoint.** Given a point `w` within `r` of the endpoint of a
path, there is a continuous path with the same start, ending at `w`, staying everywhere within `r`
of the original.

The witness is the shear `x ↦ δ x + x • (w - δ 1)`, which moves each point by at most
`dist w (δ 1)`. Purely a statement about paths in `ℂ`: no analytic continuation, and no reference
to `U`. -/
private lemma exists_continuous_path_dist_lt {w : ℂ} {r : ℝ} (hδ : Continuous δ)
    (hw : dist w (δ 1) < r) :
    ∃ δ' : I → ℂ, Continuous δ' ∧ (∀ x, dist (δ' x) (δ x) < r) ∧ δ' 0 = δ 0 ∧ δ' 1 = w := by
  refine ⟨fun x => δ x + (x : ℝ) • (w - δ 1), by fun_prop, fun x => ?_, by simp, by simp⟩
  have hx : |(x : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [x.property.1], x.property.2⟩
  have hd : dist (δ x + (x : ℝ) • (w - δ 1)) (δ x) = |(x : ℝ)| * dist w (δ 1) := by
    rw [dist_eq_norm, dist_eq_norm]
    simp
  have hle : |(x : ℝ)| * dist w (δ 1) ≤ dist w (δ 1) :=
    mul_le_of_le_one_left dist_nonneg hx
  linarith [hd ▸ hle]

/-- **The key step behind the monodromy theorem.** Given, for each `w ∈ U`, a chosen path `γ w`
from `z₀` to `w` and a continuation `f w` along it, the candidate branch `w ↦ f w 1 w` agrees near
the endpoint of *any* continuation `g` along *any* path `δ` that starts at `z₀` and stays in `U`,
with that continuation's terminal germ.

This is what makes the branch well defined: it says the value produced by the chosen paths does not
depend on the choice. -/
private theorem eventuallyEq_terminal_germ [CompleteSpace E] (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (H : ContinuesInside f₀ U z₀) {γ : ℂ → I → ℂ} {f : ℂ → I → ℂ → E}
    (hγc : ∀ w ∈ U, Continuous (γ w)) (hγU : ∀ w ∈ U, ∀ x, γ w x ∈ U)
    (hγ0 : ∀ w ∈ U, γ w 0 = z₀) (hγ1 : ∀ w ∈ U, γ w 1 = w)
    (hf : ∀ w ∈ U, IsAnalyticContinuationAlong (f w) (γ w) univ)
    (hf₀' : ∀ w ∈ U, f w 0 =ᶠ[𝓝 z₀] f₀) {z : ℂ} {δ : I → ℂ} {g : I → ℂ → E}
    (hδ : Continuous δ) (hδU : ∀ x, δ x ∈ U) (hδ0 : δ 0 = z₀) (hδ1 : δ 1 = z)
    (hg : IsAnalyticContinuationAlong g δ univ) (hg0 : g 0 =ᶠ[𝓝 z₀] f₀) :
    (fun w => f w 1 w) =ᶠ[𝓝 z] g 1 := by
  -- One family of germs continues along every path uniformly `ρ`-close to `δ`, ...
  obtain ⟨ρ, hρ, G, hGg, hGcont⟩ :=
    hg.exists_isAnalyticContinuationAlong_of_dist_lt isCompact_univ
  -- ... and an `ε`-neighbourhood of the compact `δ '' I` is still inside `U`.
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range hδ).exists_thickening_subset_open hUo
    (range_subset_iff.2 hδU)
  have hGone : G 1 =ᶠ[𝓝 z] g 1 := hδ1 ▸ hGg 1 (mem_univ 1)
  filter_upwards [ball_mem_nhds z (lt_min hρ hε), hGone] with w hw hwG
  -- The path `δ` sheared to end at `w` instead of `z`.
  obtain ⟨δ', hδ'c, hdist, hδ'start, hδ'1⟩ :=
    exists_continuous_path_dist_lt hδ (r := min ρ ε) (hδ1 ▸ mem_ball.1 hw)
  have hδ'U : ∀ x, δ' x ∈ U := fun x =>
    hεU (mem_thickening_iff.2 ⟨δ x, mem_range_self x, (hdist x).trans_le (min_le_right _ _)⟩)
  have hwU : w ∈ U := hδ'1 ▸ hδ'U 1
  have hGδ' : IsAnalyticContinuationAlong G δ' univ :=
    hGcont δ' hδ'c.continuousOn fun t _ => (hdist t).trans_le (min_le_left _ _)
  have hG0 : G 0 =ᶠ[𝓝 z₀] f₀ := (hδ0 ▸ hGg 0 (mem_univ 0)).trans hg0
  -- Path independence: the chosen continuation to `w` and `G` end at the same germ.
  have hval := (H.eventuallyEq_at_one hUc (hγc w hwU) (hγU w hwU) (hγ0 w hwU) hδ'c hδ'U
    (hδ'start.trans hδ0) (by rw [hδ'1, hγ1 w hwU]) (hf w hwU) (hf₀' w hwU) hGδ' hG0).eq_of_nhds
  rw [hγ1 w hwU] at hval
  exact hval.trans hwG

/-- **The monodromy theorem for a simply connected domain.** A germ that continues along every
path of a simply connected open set `U` issuing from `z₀` is the germ at `z₀` of a single function
analytic on all of `U`.

So on a simply connected domain analytic continuation produces no new branches, and a
"multi-valued analytic function" there is single-valued after all. -/
theorem exists_analyticOnNhd [CompleteSpace E] (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hz₀ : z₀ ∈ U) (H : ContinuesInside f₀ U z₀) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ F =ᶠ[𝓝 z₀] f₀ := by
  -- A path from `z₀` to each point of `U`, and a continuation of the germ along it.
  have hpath : ∀ w ∈ U, ∃ γ : I → ℂ,
      Continuous γ ∧ (∀ x, γ x ∈ U) ∧ γ 0 = z₀ ∧ γ 1 = w := fun w hw =>
    have h := hUc.isPathConnected.joinedIn z₀ hz₀ w hw
    ⟨h.somePath, h.somePath.continuous, h.somePath_mem, h.somePath.source, h.somePath.target⟩
  choose! γ hγc hγU hγ0 hγ1 using hpath
  choose! f hf hf₀ using fun w (hw : w ∈ U) =>
    continuesAlong_iff_exists.1 (H.continuesAlong (hγc w hw) (hγU w hw) (hγ0 w hw))
  have hf₀' : ∀ w ∈ U, f w 0 =ᶠ[𝓝 z₀] f₀ := fun w hw => by
    have := hf₀ w hw; rwa [hγ0 w hw] at this
  -- The candidate branch: the value at `w` of the terminal germ of the chosen continuation.
  set F : ℂ → E := fun w => f w 1 w with hFdef
  refine ⟨F, fun z hz => ?_, ?_⟩
  · -- Analyticity at `z`: `F` agrees near `z` with the terminal germ of the continuation to `z`.
    have han : AnalyticAt ℂ (f z 1) z := by
      simpa [hγ1 z hz] using (hf z hz).analyticAt 1 (mem_univ 1)
    simpa only [hFdef] using han.congr
      (eventuallyEq_terminal_germ hUo hUc H hγc hγU hγ0 hγ1 hf hf₀'
        (hγc z hz) (hγU z hz) (hγ0 z hz) (hγ1 z hz) (hf z hz) (hf₀' z hz)).symm
  · -- The prescribed germ at `z₀`: apply the key step to the constant path.
    simpa only [hFdef] using
      eventuallyEq_terminal_germ hUo hUc H hγc hγU hγ0 hγ1 hf hf₀' continuous_const
        (fun _ => hz₀) rfl rfl (.const continuousOn_const fun _ _ => H.analyticAt hz₀) .rfl

end ContinuesInside

/-- **The monodromy theorem, in two-way form.** On a simply connected open set `U`, a germ at a
point `z₀ ∈ U` continues along every path in `U` from `z₀` if and only if it is the germ of a
function analytic on all of `U`.

The forward direction is `TauCeti.ContinuesInside.exists_analyticOnNhd`; the reverse is the
observation that a holomorphic function is its own continuation. -/
theorem continuesInside_iff_exists_analyticOnNhd [CompleteSpace E] (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hz₀ : z₀ ∈ U) :
    ContinuesInside f₀ U z₀ ↔ ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ F =ᶠ[𝓝 z₀] f₀ := by
  refine ⟨fun H => H.exists_analyticOnNhd hUo hUc hz₀, ?_⟩
  rintro ⟨F, hF, hFeq⟩
  exact .of_forall fun c hc hcU hc0 =>
    (ContinuesAlong.of_analyticAt hc fun x => hF _ (hcU x)).congr (hc0 ▸ hFeq)

/-- **Global branches by local extension.** Let `P z f` be a condition on the germ of `f` at `z`
which implies that `f` is analytic at `z`. Suppose every point of a simply connected open set `U`
has a neighbourhood `V` such that each `f` with `P w f` at some `w ∈ V` agrees near `w` with a
function satisfying `P` at every point of `V`. Then a germ satisfying `P` at a point of `U` is the
germ of a function analytic on `U` which satisfies `P` at every point of `U`. -/
theorem exists_analyticOnNhd_of_forall_exists_nhds [CompleteSpace E] {P : ℂ → (ℂ → E) → Prop}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hP : ∀ z f, P z f → AnalyticAt ℂ f z)
    (hcongr : ∀ z f g, f =ᶠ[𝓝 z] g → P z f → P z g)
    (hext : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ f, P w f → ∃ g, g =ᶠ[𝓝 w] f ∧ ∀ w' ∈ V, P w' g)
    (hz₀ : z₀ ∈ U) (hf₀ : P z₀ f₀) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ F =ᶠ[𝓝 z₀] f₀ ∧ ∀ z ∈ U, P z F := by
  obtain ⟨F, hF, hFf⟩ :=
    (ContinuesInside.of_forall_exists_nhds hP hext hf₀).exists_analyticOnNhd hUo hUc hz₀
  refine ⟨F, hF, hFf, fun z hz ↦ ?_⟩
  -- `F` and a continuation by germs satisfying `P` agree along a path from `z₀` to `z`
  obtain ⟨c, hcU⟩ := hUc.isPathConnected.joinedIn z₀ hz₀ z hz
  obtain ⟨G, hG, hG0, hGP⟩ := exists_isAnalyticContinuationAlong_of_forall_exists_nhds hP hext
    c.continuous hcU (c.source.symm ▸ hf₀)
  have hFG : G 1 =ᶠ[𝓝 (c 1)] F :=
    hG.eventuallyEq (.const c.continuous.continuousOn fun t _ ↦ hF _ (hcU t)) isPreconnected_univ
      (mem_univ 0) (mem_univ 1) (hG0.trans (c.source.symm ▸ hFf.symm))
  exact c.target ▸ hcongr _ _ _ hFG (hGP 1)

/-- **Branches of a finite-valued function.** Let `S z` be a set of values for each `z`, and
suppose that near every point of a simply connected open set `U` it is the set of values of
finitely many analytic functions. Then every analytic germ at a point of `U` with values in `S`
extends to a function analytic on `U` with values in `S`. The sets `S z` of roots of a polynomial
depending on `z` are the example to keep in mind. -/
theorem exists_analyticOnNhd_forall_mem [CompleteSpace E] {S : ℂ → Set E} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U)
    (hS : ∀ z ∈ U, ∃ T : Set (ℂ → E), T.Finite ∧ (∀ v ∈ T, AnalyticAt ℂ v z) ∧
      ∀ᶠ w in 𝓝 z, S w = (fun v ↦ v w) '' T)
    (hz₀ : z₀ ∈ U) (hf₀ : AnalyticAt ℂ f₀ z₀) (hf₀S : ∀ᶠ z in 𝓝 z₀, f₀ z ∈ S z) :
    ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ F =ᶠ[𝓝 z₀] f₀ ∧ ∀ z ∈ U, F z ∈ S z := by
  refine (exists_analyticOnNhd_of_forall_exists_nhds
    (P := fun z f ↦ AnalyticAt ℂ f z ∧ ∀ᶠ w in 𝓝 z, f w ∈ S w) hUo hUc (fun _ _ h ↦ h.1)
    (fun z f g hfg h ↦ ⟨h.1.congr hfg, h.2.mp (hfg.mono fun w hw hf ↦ hw ▸ hf)⟩)
    (fun z hz ↦ ?_) hz₀ ⟨hf₀, hf₀S⟩).imp fun F ⟨hF, hFf, hFS⟩ ↦
      ⟨hF, hFf, fun z hz ↦ (hFS z hz).2.self_of_nhds⟩
  obtain ⟨T, hT, hTan, hTS⟩ := hS z hz
  refine ⟨_, eventually_eventually_nhds.mpr
    (((eventually_all_finite hT).mpr fun v hv ↦ (hTan v hv).eventually_analyticAt).and hTS),
    fun w hw f hf ↦ ?_⟩
  -- a germ at `w` with values in `S` agrees with one of the finitely many functions in `T`
  obtain ⟨v, hv, hvf⟩ : ∃ v ∈ T, ∃ᶠ x in 𝓝[≠] w, v x = f x := by
    have h : ∀ᶠ x in 𝓝[≠] w, ∃ v ∈ T, v x = f x := by
      filter_upwards [nhdsWithin_le_nhds hf.2, nhdsWithin_le_nhds hw] with x hx hxT
      rwa [hxT.2] at hx
    by_contra! hnot
    obtain ⟨x, ⟨v, hv, hvx⟩, hx⟩ := (h.and ((eventually_all_finite hT).mpr hnot)).exists
    exact hx v hv hvx
  exact ⟨v, (((hw.self_of_nhds).1 v hv).frequently_eq_iff_eventually_eq hf.1).mp hvf,
    fun w' hw' ↦ ⟨(hw'.self_of_nhds).1 v hv, hw'.mono fun x hx ↦ hx.2 ▸ mem_image_of_mem _ hv⟩⟩

end TauCeti
