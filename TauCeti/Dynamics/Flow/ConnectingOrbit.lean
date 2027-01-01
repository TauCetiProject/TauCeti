/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Topology.Path.Extend.Real

/-!
# Connecting orbits of a real flow

Time translation on the points of a set `S` defines `Flow.orbitRelOn`, with no separation
assumption on the phase space; reversing time does not change it (`Flow.orbitRelOn_reverse`). If
`S` is invariant, flowing a point does not change its class (`Flow.quotient_mk_restrict_apply`), so
convergence of time translates of points gives convergence of their classes
(`Flow.tendsto_quotient_mk_of_tendsto_apply`), and the quotient is compact when it is
pseudometrizable and every sequence has such convergent translates of a subsequence
(`Flow.compactSpace_quotient_orbitRelOn`). The projection from `S` to the quotient is open
(`Flow.isOpenMap_quotient_mk_orbitRelOn`). So, conversely, convergence of classes lifts to
convergence of time translates of representatives
(`Flow.neBot_comap_fst_inf_comap_of_tendsto_quotient_mk`). For the connecting set
`S = Wᵘ(p) ∩ Wˢ(q)` the relation `Flow.orbitRelOn` is `Flow.connectingOrbitSetoid`, whose quotient
represents unparametrized connecting orbits; unions of connecting sets, such as the trajectories
between two critical submanifolds of a Morse–Bott function, are handled the same way.

A periodic orbit with a forward or backward limit is constant. A nonconstant orbit with either
limit is therefore injectively parametrized by time. In particular, an orbit connecting distinct
backward and forward limits has the freeness needed to divide parametrized Morse trajectories by
time translation when constructing their moduli spaces.

The argument uses only continuity of the flow and uniqueness of limits, so it also applies to
connecting trajectories in other dynamical systems. The trajectory-space interpretation follows
M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer, 2014, Chapter 2.

A point `y` whose trajectory tends to `p` in backward time and to `q` in forward time traces a path
from `p` to `q`, `Flow.connectingPath`: the trajectory `t ↦ φ t y`, read along the
logit `s ↦ log (s / (1 - s))`, which reparametrises the open unit interval by the real line, and
completed by its limits at the two ends. Its homotopy class is what parallel transport in a local
coefficient system needs, for instance for Morse boundaries with twisted coefficients. Reversing
time reverses this path (`Flow.connectingPath_eq_symm_of_eq_reverse`), which is how transport along
the trajectories of `-f` compares with transport along those of `f`. Before its end the path stays
in the unstable set of its start, and after its start in the stable set of its end
(`Flow.connectingPath_mem_unstableSet`, `Flow.connectingPath_mem_stableSet`), when these sets
contain the endpoints. A continuous map intertwining two flows carries connecting paths to
connecting paths (`Flow.connectingPath_map`), for instance the projections of a product flow onto
its factors, and the path traced by a fixed point is constant (`Flow.connectingPath_eq_refl`).
The range of the path is the orbit of `y` together with `p` and `q`
(`Flow.range_connectingPath`), so in a Hausdorff space this set is closed
(`Flow.isClosed_insert_insert_orbit`), and it is the closure of the orbit (`Flow.closure_orbit`).
A closed part of this closure avoiding `p` is carried into any neighbourhood of `q` by some time
map of the flow (`Flow.exists_mapsTo_of_subset_insert_orbit`). In a Hausdorff space such closed
connecting orbits are disjoint as soon as their pairs of limits are
(`Flow.disjoint_insert_insert_orbit`).
-/

public section

open Filter Set Topology

namespace Flow

section OrbitRelation

variable {E : Type*} [TopologicalSpace E] {φ : _root_.Flow ℝ E} {S : Set E}

/-- Time translation on the points of a set `S`, obtained by restricting the ambient orbit relation.
The topology on its quotient is the quotient of the subspace topology of `S`. For the connecting set
`S = Wᵘ(p) ∩ Wˢ(q)` its classes are the unparametrized orbits from `p` to `q`. -/
def orbitRelOn (φ : _root_.Flow ℝ E) (S : Set E) : Setoid ↥S :=
  (@AddAction.orbitRel ℝ E _ φ.toAddAction).comap Subtype.val

/-- Two points of `S` are related exactly when one is a time translate of the other. -/
@[simp]
theorem orbitRelOn_apply (x y : ↥S) : orbitRelOn φ S x y ↔ ∃ t : ℝ, φ t y.val = x.val :=
  Iff.rfl

/-- The reversed flow has the same orbits, so the same orbit relation on `S`. -/
@[simp]
theorem orbitRelOn_reverse (φ : _root_.Flow ℝ E) (S : Set E) :
    orbitRelOn φ.reverse S = orbitRelOn φ S := by
  ext x y
  simp only [orbitRelOn_apply, ← Flow.mem_orbit_iff, orbit_reverse]

/-- Flowing a point of an invariant set `S` does not change its class modulo time translation. -/
@[simp]
theorem quotient_mk_restrict_apply (hS : IsInvariant φ S) (t : ℝ) (x : ↥S) :
    Quotient.mk (orbitRelOn φ S) (φ.restrict hS t x) = Quotient.mk _ x :=
  Quotient.eq.2 ((orbitRelOn_apply _ _).2 ⟨t, (coe_restrict_apply ..).symm⟩)

/-- **Convergence in the quotient by time translation.** If time translates `φ (τ i) (G i)` of
points `G i` of an invariant set `S` converge to a point `w` of `S`, then the classes of the `G i`
converge to the class of `w`. -/
theorem tendsto_quotient_mk_of_tendsto_apply (hS : IsInvariant φ S) {ι : Type*} {l : Filter ι}
    {G : ι → S} {τ : ι → ℝ} {w : S} (h : Tendsto (fun i ↦ φ (τ i) (G i).val) l (𝓝 w.val)) :
    Tendsto (fun i ↦ Quotient.mk (orbitRelOn φ S) (G i)) l (𝓝 (Quotient.mk _ w)) := by
  have hG : (fun i ↦ Quotient.mk (orbitRelOn φ S) (G i)) =
      fun i ↦ Quotient.mk _ (φ.restrict hS (τ i) (G i)) :=
    funext fun i ↦ (quotient_mk_restrict_apply hS _ _).symm
  rw [hG]
  exact (continuous_quotient_mk'.tendsto w).comp
    (tendsto_subtype_rng.2 (by simpa only [coe_restrict_apply] using h))

/-- **Compactness of the quotient by time translation.** If the quotient of an invariant set `S` by
time translation is pseudometrizable, and every sequence in `S` has a subsequence some time
translates of which converge to a point of `S`, then the quotient is compact. -/
theorem compactSpace_quotient_orbitRelOn
    [TopologicalSpace.PseudoMetrizableSpace (Quotient (orbitRelOn φ S))]
    (hS : IsInvariant φ S)
    (h : ∀ G : ℕ → S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (τ : ℕ → ℝ) (w : S),
      Tendsto (fun n ↦ φ (τ n) (G (ψ n)).val) atTop (𝓝 w.val)) :
    CompactSpace (Quotient (orbitRelOn φ S)) := by
  refine isCompact_univ_iff.1 (IsSeqCompact.isCompact fun q _ ↦ ?_)
  choose G hG using fun k ↦ Quotient.exists_rep (q k)
  obtain ⟨ψ, hψ, τ, w, hw⟩ := h G
  refine ⟨Quotient.mk _ w, mem_univ _, ψ, hψ, ?_⟩
  simpa only [Function.comp_def, hG] using tendsto_quotient_mk_of_tendsto_apply hS hw

/-- The projection from an invariant set `S` to its quotient by time translation is open. -/
theorem isOpenMap_quotient_mk_orbitRelOn (hS : IsInvariant φ S) :
    IsOpenMap (Quotient.mk (orbitRelOn φ S)) := by
  -- The relation is the orbit relation of the restricted flow, acting on `S` by homeomorphisms.
  let : AddAction ℝ ↥S := (φ.restrict hS).toAddAction
  have := (φ.restrict hS).continuousVAdd
  have h : orbitRelOn φ S = AddAction.orbitRel ℝ ↥S := by
    ext x y
    refine (orbitRelOn_apply x y).trans (exists_congr fun t ↦ ?_)
    rw [← coe_restrict_apply φ hS, Subtype.coe_inj]
    -- `t +ᵥ y` is `φ.restrict hS t y` by definition of `Flow.toAddAction`.
    rfl
  exact h ▸ isOpenMap_quotient_mk'_add

/-- **Lifting convergence from the quotient by time translation.** If the classes of points `G i`
of an invariant set `S` converge to the class of `w` along a nontrivial filter `l`, then the filter
on pairs `(i, t)` along which `i` follows `l` and the time translates `φ t (G i)` converge to `w` is
nontrivial. -/
theorem neBot_comap_fst_inf_comap_of_tendsto_quotient_mk (hS : IsInvariant φ S) {ι : Type*}
    {l : Filter ι} [l.NeBot] {G : ι → S} {w : S}
    (h : Tendsto (fun i ↦ Quotient.mk (orbitRelOn φ S) (G i)) l (𝓝 (Quotient.mk _ w))) :
    (comap Prod.fst l ⊓ comap (fun p : ι × ℝ ↦ φ p.2 (G p.1).val) (𝓝 w.val)).NeBot := by
  refine inf_neBot_iff.2 fun {s} hs {t} ht ↦ ?_
  obtain ⟨A, hA, hAs⟩ := mem_comap.1 hs
  obtain ⟨B, hB, hBt⟩ := mem_comap.1 ht
  -- The classes of the points of `S` near `w` form a neighbourhood of the class of `w`.
  have hB' := (isOpenMap_quotient_mk_orbitRelOn hS).image_mem_nhds
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds hB : Subtype.val ⁻¹' B ∈ 𝓝 w)
  obtain ⟨i, hiA, w', hw', hw'i⟩ := Filter.nonempty_of_mem (inter_mem hA (h hB'))
  obtain ⟨c, hc⟩ := (orbitRelOn_apply _ _).1 (Quotient.eq.1 hw'i)
  exact ⟨(i, c), hAs hiA, hBt (by rw [mem_preimage, hc]; exact hw')⟩

/-- Time translation on connecting points: the orbit relation on `Wᵘ(p) ∩ Wˢ(q)`. Its quotient
represents unparametrized orbits from `p` to `q`, with the quotient of the connecting set's subspace
topology. -/
abbrev connectingOrbitSetoid (φ : _root_.Flow ℝ E) (p q : E) :
    Setoid ↥(unstableSet φ p ∩ stableSet φ q) :=
  orbitRelOn φ (unstableSet φ p ∩ stableSet φ q)

end OrbitRelation

variable {α : Type*} [TopologicalSpace α] [T1Space α]
  {φ : _root_.Flow ℝ α} {p q x : α}

/-- An orbit connecting distinct backward and forward limits has a free time parameter. -/
theorem orbit_injective_of_ne_of_mem_unstableSet_inter_stableSet
    (hpq : p ≠ q) (hx : x ∈ unstableSet φ p ∩ stableSet φ q) :
    Function.Injective (fun t : ℝ => φ t x) := by
  by_cases hxq : x = q
  · apply orbit_injective_of_mem_unstableSet_of_ne hx.1
    intro hxp
    exact hpq (hxp.symm.trans hxq)
  · exact orbit_injective_of_mem_stableSet_of_ne hx.2 hxq

section ConnectingPath

variable {α : Type*} [TopologicalSpace α] {φ : _root_.Flow ℝ α} {p q y : α}

/-- **The path traced by a connecting trajectory.** If the trajectory of `y` tends to `p` in
backward time and to `q` in forward time, then it traces a path from `p` to `q`: at `s ∈ (0, 1)` it
passes through `φ (log (s / (1 - s))) y` (`Flow.connectingPath_apply_of_mem_Ioo`), and its ends
are the two limits. -/
noncomputable def connectingPath (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) : Path p q :=
  Path.ofTendstoAtBotAtTop (φ.continuous continuous_id continuous_const) (mem_unstableSet.1 hp)
    (mem_stableSet.1 hq)

/-- On the interior of the unit interval, the path traced by a connecting trajectory is the
trajectory at time `log (s / (1 - s))`. -/
@[simp]
theorem connectingPath_apply_of_mem_Ioo (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q)
    {s : unitInterval} (hs : s ∈ Ioo (0 : unitInterval) 1) :
    connectingPath hp hq s = φ (Real.log (s / (1 - s))) y := by
  simp only [connectingPath, Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs, id_eq]

/-- The path traced by a connecting trajectory passes through `φ t y` at the sigmoid of `t`. -/
@[simp]
theorem connectingPath_apply_sigmoid (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) (t : ℝ) :
    connectingPath hp hq (unitInterval.sigmoid t) = φ t y :=
  Path.ofTendstoAtBotAtTop_apply_sigmoid _ _ _ t

/-- The path traced by a connecting trajectory passes through the point `y` defining it, at the
middle of the unit interval. -/
theorem connectingPath_apply_half (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) :
    connectingPath hp hq ⟨1 / 2, by norm_num, by norm_num⟩ = y := by
  rw [connectingPath_apply_of_mem_Ioo hp hq
    (by constructor <;> (rw [← Subtype.coe_lt_coe]; norm_num))]
  norm_num

/-- Before its end, the path traced by a connecting trajectory from `p` lies in the unstable set of
`p`, provided `p` itself does. -/
theorem connectingPath_mem_unstableSet (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q)
    (hpp : p ∈ unstableSet φ p) {s : unitInterval} (hs : (s : ℝ) < 1) :
    connectingPath hp hq s ∈ unstableSet φ p := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rwa [Path.source]
  · rw [connectingPath_apply_of_mem_Ioo hp hq ⟨unitInterval.pos_iff_ne_zero.2 hs0, hs⟩,
      apply_mem_unstableSet_iff]
    exact hp

/-- After its start, the path traced by a connecting trajectory to `q` lies in the stable set of
`q`, provided `q` itself does. -/
theorem connectingPath_mem_stableSet (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q)
    (hqq : q ∈ stableSet φ q) {s : unitInterval} (hs : 0 < (s : ℝ)) :
    connectingPath hp hq s ∈ stableSet φ q := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rwa [Path.target]
  · rw [connectingPath_apply_of_mem_Ioo hp hq ⟨hs, unitInterval.lt_one_iff_ne_one.2 hs1⟩,
      apply_mem_stableSet_iff]
    exact hq

/-- **Reversing the flow reverses the connecting path.** If `ψ` is the time reversal of `φ`, a
point `y` whose `φ`-trajectory runs from `p` to `q` has a `ψ`-trajectory running from `q` to `p`,
and the path it traces for `ψ` is the reverse of the path it traces for `φ`: the logit
reparametrization `s ↦ log (s / (1 - s))` changes sign under `s ↦ 1 - s`. -/
theorem connectingPath_eq_symm_of_eq_reverse {ψ : _root_.Flow ℝ α} (h : ψ = φ.reverse)
    (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) (hq' : y ∈ unstableSet ψ q)
    (hp' : y ∈ stableSet ψ p) :
    connectingPath hq' hp' = (connectingPath hp hq).symm := by
  subst h
  ext s
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp
  · simp
  have hs' : unitInterval.symm s ∈ Ioo (0 : unitInterval) 1 :=
    ⟨unitInterval.pos_iff_ne_zero.2 (mt unitInterval.symm_eq_zero.1 hs.2.ne),
      unitInterval.lt_one_iff_ne_one.2 (mt unitInterval.symm_eq_one.1 hs.1.ne')⟩
  rw [connectingPath_apply_of_mem_Ioo _ _ hs, Path.symm_apply, Function.comp_apply,
    connectingPath_apply_of_mem_Ioo _ _ hs', _root_.Flow.reverse_apply, unitInterval.coe_symm_eq,
    sub_sub_cancel, ← Real.log_inv, inv_div]

/-- **A semiconjugacy carries connecting paths to connecting paths.** If a continuous map `π`
intertwines `φ` with a flow `ψ`, so that `π (φ t x) = ψ t (π x)`, then the image under `π` of the
path traced by a connecting trajectory of `φ` through `y` is the path traced by the trajectory of
`ψ` through `π y`. -/
theorem connectingPath_map {β : Type*} [TopologicalSpace β] {ψ : _root_.Flow ℝ β} {π : α → β}
    (hπ : Continuous π) (hφψ : ∀ t x, π (φ t x) = ψ t (π x)) (hp : y ∈ unstableSet φ p)
    (hq : y ∈ stableSet φ q) (hp' : π y ∈ unstableSet ψ (π p))
    (hq' : π y ∈ stableSet ψ (π q)) :
    (connectingPath hp hq).map hπ = connectingPath hp' hq' := by
  ext s
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp
  · simp
  rw [Path.map_coe, Function.comp_apply, connectingPath_apply_of_mem_Ioo _ _ hs,
    connectingPath_apply_of_mem_Ioo _ _ hs, hφψ]

/-- **The path traced by a fixed point is constant.** If `y` is fixed by the flow, the path traced
by its trajectory, from `y` to `y`, is the constant path. -/
theorem connectingPath_eq_refl (hy : ∀ t, φ t y = y) (hp : y ∈ unstableSet φ y)
    (hq : y ∈ stableSet φ y) : connectingPath hp hq = Path.refl y :=
  Path.ofTendstoAtBotAtTop_eq_refl _ _ _ hy

/-- **The range of the path traced by a connecting trajectory** is the orbit of `y` together with
its two limits `p` and `q`. -/
theorem range_connectingPath (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) :
    range (connectingPath hp hq) = insert p (insert q (orbit φ y)) := by
  rw [connectingPath, Path.range_ofTendstoAtBotAtTop, orbit_eq_range]
  rfl

/-- **A connecting orbit closed up by its limits is closed.** If the trajectory of `y` converges
to `p` in backward time and to `q` in forward time, then the orbit of `y` together with `p` and `q`
is closed, being the range of the path `Flow.connectingPath` it traces. -/
theorem isClosed_insert_insert_orbit [T2Space α] (hp : y ∈ unstableSet φ p)
    (hq : y ∈ stableSet φ q) : IsClosed (insert p (insert q (orbit φ y))) :=
  range_connectingPath hp hq ▸ (isCompact_range (connectingPath hp hq).continuous).isClosed

/-- **The closure of a connecting orbit** consists of the orbit and its two limits. -/
theorem closure_orbit [T2Space α] (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) :
    closure (orbit φ y) = insert p (insert q (orbit φ y)) := by
  refine (closure_minimal ((subset_insert _ _).trans (subset_insert _ _))
    (isClosed_insert_insert_orbit hp hq)).antisymm
      (insert_subset ?_ (insert_subset ?_ subset_closure))
  · exact mem_closure_of_tendsto (mem_unstableSet.1 hp) (.of_forall fun t ↦ mem_orbit φ y t)
  · exact mem_closure_of_tendsto (mem_stableSet.1 hq) (.of_forall fun t ↦ mem_orbit φ y t)

/-- **Flowing a closed piece of a connecting orbit towards its forward limit.** If the trajectory of
`y` runs from `p` to `q`, then a closed set contained in the orbit of `y` together with `q`, which
does not contain `p`, is carried into any given neighbourhood of `q` by some time map of the
flow. -/
theorem exists_mapsTo_of_subset_insert_orbit [T2Space α] (hp : y ∈ unstableSet φ p)
    (hq : y ∈ stableSet φ q) {C O : Set α} (hC : IsClosed C)
    (hCy : C ⊆ insert q (orbit φ y)) (hpC : p ∉ C) (hO : O ∈ 𝓝 q) :
    ∃ t, MapsTo (φ t) C O := by
  obtain ⟨S, hS⟩ := eventually_atBot.1
    ((mem_unstableSet.1 hp).eventually (hC.isOpen_compl.mem_nhds hpC))
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((mem_stableSet.1 hq).eventually hO)
  refine ⟨T - S, fun z hz ↦ ?_⟩
  rcases hCy hz with rfl | ⟨s, rfl⟩
  · rw [fixed_of_mem_stableSet hq]
    exact mem_of_mem_nhds hO
  · have hSs : S < s := by
      by_contra! h
      exact hS s h hz
    have := hT (T - S + s) (by linarith)
    rwa [map_add] at this

/-- **Closed connecting orbits with disjoint pairs of limits are disjoint.** If the trajectory of
`y` runs from `p` to `q` and the trajectory of `y'` from `p'` to `q'`, and `{p, q}` and `{p', q'}`
are disjoint, then the two orbits completed by their limits are disjoint: every point of the first
has forward limit `p` or `q`, and every point of the second has forward limit `p'` or `q'`. -/
theorem disjoint_insert_insert_orbit [T2Space α] {p' q' y' : α} (hp : y ∈ unstableSet φ p)
    (hq : y ∈ stableSet φ q) (hp' : y' ∈ unstableSet φ p') (hq' : y' ∈ stableSet φ q')
    (h : Disjoint ({p, q} : Set α) {p', q'}) :
    Disjoint (insert p (insert q (orbit φ y))) (insert p' (insert q' (orbit φ y'))) := by
  have key {a b z x : α} (ha : z ∈ unstableSet φ a) (hb : z ∈ stableSet φ b)
      (hx : x ∈ insert a (insert b (orbit φ z))) : ∃ c ∈ ({a, b} : Set α), x ∈ stableSet φ c := by
    rcases hx with rfl | rfl | hx
    · exact ⟨x, mem_insert _ _, self_mem_stableSet_iff.2 (fixed_of_mem_unstableSet ha)⟩
    · exact ⟨x, mem_insert_of_mem _ rfl, self_mem_stableSet_iff.2 (fixed_of_mem_stableSet hb)⟩
    · obtain ⟨t, rfl⟩ := (mem_orbit_iff φ).1 hx
      exact ⟨b, mem_insert_of_mem _ rfl, (apply_mem_stableSet_iff φ t).2 hb⟩
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨c, hc, hxc⟩ := key hp hq hx
  obtain ⟨c', hc', hxc'⟩ := key hp' hq' hx'
  exact disjoint_left.1 h hc (eq_of_mem_stableSet_of_mem_stableSet hxc hxc' ▸ hc')

end ConnectingPath

end Flow

end
