/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Dynamics.Flow.TimeSlice
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Level slices of connecting orbits

Let `φ` be a real flow on a topological space `X`, `S` a set invariant under `φ` and `f : X → ℝ` a
function that is continuous on `S` and strictly decreasing along every orbit in `S`, as a Morse
function is along the trajectories of its negative gradient or of an adapted pseudo-gradient. The
main example is the connecting set `S = Wᵘ(p) ∩ Wˢ(q)`; unions of such sets, the trajectories
between two critical submanifolds of a Morse–Bott function, are another. If every orbit of `S`
meets the level `{f = c}`, it meets it exactly once, at the time `Flow.levelCrossingTime φ f c x`,
and this time depends continuously on the point of `S`. When `f` is continuous along the orbits and
at `p` and `q`, every level strictly between `f q` and `f p` is met by the orbits of
`Wᵘ(p) ∩ Wˢ(q)` (`Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet`).

The crossing time is a global time coordinate on `S`, so:

* `S` is the product of `ℝ` with the level slice `S ∩ {f = c}`, the flow acting by translation
  of the first factor (`Flow.homeomorphProdLevelSlice`);
* if `X` is Hausdorff, the action of time translation on `S` is proper
  (`Flow.isProperMap_restrict_pair`);
* the space of unparametrized orbits in `S`, the quotient of `S` by time translation
  (`Flow.orbitRelOn`), is homeomorphic to the level slice
  (`Flow.orbitQuotientHomeomorphLevelSlice`);
* the level slices at two such levels are homeomorphic by following the flow
  (`Flow.levelSliceHomeomorph`).

These are the topological statements behind the spaces of unparametrized Morse trajectories:
their quotient topology is the topology of any intermediate level slice, independently of the
level. They use neither smoothness nor transversality.

## Main definitions

* `Flow.levelCrossingTime`: the time at which an orbit meets a level.
* `Flow.homeomorphProdLevelSlice`: `S ≃ₜ ℝ × (S ∩ {f = c})`.
* `Flow.orbitQuotientHomeomorphLevelSlice`: the orbit quotient of `S` is homeomorphic to
  `S ∩ {f = c}`.
* `Flow.levelSliceHomeomorph`: `S ∩ {f = c} ≃ₜ S ∩ {f = c'}`.
* `Flow.connectingOrbitHomeomorphLevelSlice`: for a continuous strict Lyapunov function, the
  unparametrized orbits from `p` to `q ≠ p` are homeomorphic to their points on a level.

## Main results

* `Flow.continuousOn_levelCrossingTime`: the crossing time is continuous on `S`, and so, for a
  continuous `f`, on all points whose orbits cross the level with `f` strictly decreasing along
  them (`Flow.continuousOn_levelCrossingTime_of_continuous`).
* `Flow.exists_tendsto_flow_of_apply_eq_of_mem`: so the points on the level of convergent orbits
  converge to the point on the level of the limit orbit.
* `Flow.exists_tendsto_flow_of_apply_eq`: for a continuous strict Lyapunov function, the points on
  a level of orbits converging to a point that is not a rest point converge to the point on that
  level of its orbit.
* `Flow.exists_apply_flow_eq_of_mem_unstableSet`, `Flow.exists_apply_flow_eq_of_mem_stableSet`:
  an orbit leaving or arriving at a point meets the levels between its value and that point's.
* `Flow.lt_levelCrossingTime_iff`, `Flow.levelCrossingTime_lt_iff`: the orbit lies above the level
  exactly before the crossing time, and below it exactly after.
* `Flow.sign_apply_flow_sub_eq_sign_levelCrossingTime_sub`: the position of the orbit relative to
  the level has the sign of the time remaining until the crossing.
* `Flow.pos_mul_apply_flow_levelCrossingTime_sub_iff`: at the crossing time of one orbit, another
  orbit lies above the level exactly when it crosses later.
* `Flow.levelCrossingTime_flow`: flowing for time `t` subtracts `t` from the crossing time.
* `Flow.flow_levelCrossingTime_flow`: all points of one orbit cross the level at the same point.
* `Flow.isProperMap_restrict_pair`: time translation on `S` is a proper action, for Hausdorff `X`.
* `Flow.bijOn_flow_levelCrossingTime`: following the flow is a bijection between two level slices.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2 (connecting trajectories modulo time translation, represented on a level).
-/

public section

open Filter Set Topology

noncomputable section

namespace Flow

variable {X : Type*} [TopologicalSpace X] {φ : _root_.Flow ℝ X} {f : X → ℝ} {p q x : X}
  {c c' : ℝ}

/-- A connecting orbit along which `f` is continuous, with `f` continuous at the two ends, meets
every level strictly between `f q` and `f p`. -/
theorem exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf : Continuous fun t ↦ f (φ t x)) (hfp : ContinuousAt f p) (hfq : ContinuousAt f q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) (hc : f q < c ∧ c < f p) :
    ∃ t : ℝ, f (φ t x) = c :=
  mem_range_of_exists_le_of_exists_ge hf
    (((hfq.tendsto.comp (mem_stableSet.mp hx.2)).eventually
      (eventually_lt_nhds hc.1)).exists.imp fun _ h ↦ h.le)
    (((hfp.tendsto.comp (mem_unstableSet.mp hx.1)).eventually
      (eventually_gt_nhds hc.2)).exists.imp fun _ h ↦ h.le)

/-- **An orbit from `p` to `q` meets every level strictly between `f q` and `f p`**, for a
continuous `f`. -/
theorem exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet_of_continuous (hf : Continuous f)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) (hc : c ∈ Ioo (f q) (f p)) :
    ∃ t : ℝ, f (φ t x) = c :=
  exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.comp (φ.continuous continuous_id continuous_const)) hf.continuousAt hf.continuousAt hx hc

/-- A connecting orbit along which `f` is continuous and strictly decreasing, with `f` continuous
at the two ends, crosses every value strictly between `f q` and `f p` at exactly one time. -/
theorem existsUnique_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf : Continuous fun t ↦ f (φ t x)) (hfp : ContinuousAt f p) (hfq : ContinuousAt f q)
    (hanti : StrictAnti fun t ↦ f (φ t x)) (hx : x ∈ unstableSet φ p ∩ stableSet φ q)
    (hc : f q < c ∧ c < f p) :
    ∃! t : ℝ, f (φ t x) = c := by
  obtain ⟨t, ht⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet hf hfp hfq hx hc
  exact ⟨t, ht, fun s hs ↦ hanti.injective (hs.trans ht.symm)⟩

/-- An orbit leaving `p` along which `f` is continuous, with `f` continuous at `p`, meets every
level between its value at `x` and `f p`. -/
theorem exists_apply_flow_eq_of_mem_unstableSet (hf : Continuous fun t ↦ f (φ t x))
    (hfp : ContinuousAt f p) (hx : x ∈ unstableSet φ p) (hc : f x ≤ c ∧ c < f p) :
    ∃ t : ℝ, f (φ t x) = c :=
  mem_range_of_exists_le_of_exists_ge hf ⟨0, by simpa only [φ.map_zero_apply] using hc.1⟩
    (((hfp.tendsto.comp (mem_unstableSet.mp hx)).eventually
      (eventually_gt_nhds hc.2)).exists.imp fun _ h ↦ h.le)

/-- An orbit arriving at `q` along which `f` is continuous, with `f` continuous at `q`, meets every
level between `f q` and its value at `x`. -/
theorem exists_apply_flow_eq_of_mem_stableSet (hf : Continuous fun t ↦ f (φ t x))
    (hfq : ContinuousAt f q) (hx : x ∈ stableSet φ q) (hc : f q < c ∧ c ≤ f x) :
    ∃ t : ℝ, f (φ t x) = c :=
  mem_range_of_exists_le_of_exists_ge hf
    (((hfq.tendsto.comp (mem_stableSet.mp hx)).eventually
      (eventually_lt_nhds hc.1)).exists.imp fun _ h ↦ h.le)
    ⟨0, by simpa only [φ.map_zero_apply] using hc.2⟩

/-- The time at which the orbit of `x` meets the level `c` of `f`, or `0` if it never does. When
`f` is strictly decreasing along the orbit, this time is the unique one
(`Flow.eq_levelCrossingTime_iff`). -/
def levelCrossingTime (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ℝ) (x : X) : ℝ :=
  open Classical in if h : ∃ t, f (φ t x) = c then h.choose else 0

/-- At the crossing time the orbit lies on the level. -/
theorem apply_flow_levelCrossingTime (h : ∃ t, f (φ t x) = c) :
    f (φ (levelCrossingTime φ f c x) x) = c := by
  have ht : levelCrossingTime φ f c x = h.choose := by simp [levelCrossingTime, h]
  exact ht ▸ h.choose_spec

/-- If the orbit never meets the level, the crossing time is `0` by convention. -/
theorem levelCrossingTime_of_forall_ne (h : ∀ t, f (φ t x) ≠ c) : levelCrossingTime φ f c x = 0 :=
  by simp [levelCrossingTime, h]

/-- Along an orbit on which `f` is strictly decreasing, the crossing time is the only time at which
the orbit lies on the level. -/
theorem eq_levelCrossingTime_iff (hanti : StrictAnti fun t ↦ f (φ t x))
    (h : ∃ t, f (φ t x) = c) {t : ℝ} :
    t = levelCrossingTime φ f c x ↔ f (φ t x) = c := by
  refine ⟨?_, fun ht ↦ hanti.injective (ht.trans (apply_flow_levelCrossingTime h).symm)⟩
  rintro rfl
  exact apply_flow_levelCrossingTime h

/-- A point lies on the level exactly when its crossing time is zero. -/
@[simp]
theorem levelCrossingTime_eq_zero_iff (hanti : StrictAnti fun t ↦ f (φ t x))
    (h : ∃ t, f (φ t x) = c) :
    levelCrossingTime φ f c x = 0 ↔ f x = c := by
  rw [eq_comm, eq_levelCrossingTime_iff hanti h, φ.map_zero_apply]

/-- Along an orbit on which `f` is strictly decreasing, the times before the crossing time are those
at which the orbit lies above the level. -/
theorem lt_levelCrossingTime_iff (hanti : StrictAnti fun t ↦ f (φ t x))
    (h : ∃ t, f (φ t x) = c) {t : ℝ} :
    t < levelCrossingTime φ f c x ↔ c < f (φ t x) := by
  conv_rhs => rw [← apply_flow_levelCrossingTime h]
  exact hanti.lt_iff_gt.symm

/-- Along an orbit on which `f` is strictly decreasing, the times after the crossing time are those
at which the orbit lies below the level. -/
theorem levelCrossingTime_lt_iff (hanti : StrictAnti fun t ↦ f (φ t x))
    (h : ∃ t, f (φ t x) = c) {t : ℝ} :
    levelCrossingTime φ f c x < t ↔ f (φ t x) < c := by
  conv_rhs => rw [← apply_flow_levelCrossingTime h]
  exact hanti.lt_iff_gt.symm

/-- Along an orbit on which `f` is strictly decreasing, the orbit lies above, on or below the level
at a time `t` according as `t` is before, at or after the crossing time: `f (φ t x) - c` and
`levelCrossingTime φ f c x - t` have the same sign. -/
theorem sign_apply_flow_sub_eq_sign_levelCrossingTime_sub (hanti : StrictAnti fun t ↦ f (φ t x))
    (h : ∃ t, f (φ t x) = c) (t : ℝ) :
    SignType.sign (f (φ t x) - c) = SignType.sign (levelCrossingTime φ f c x - t) := by
  conv_lhs => rw [← apply_flow_levelCrossingTime h]
  rcases lt_trichotomy t (levelCrossingTime φ f c x) with ht | ht | ht
  · rw [sign_pos (sub_pos.2 (hanti ht)), sign_pos (sub_pos.2 ht)]
  · rw [ht, sub_self, sub_self]
  · rw [sign_neg (sub_neg.2 (hanti ht)), sign_neg (sub_neg.2 ht)]

/-- **From the order of the levels to the order of the crossing times.** Let the orbit of `w` meet
the level `c`, and let `f` strictly decrease along the orbit of `x`, which meets the level too. At
the crossing time `τ w` of `w`, the orbit of `x` lies above the level exactly when `τ w` is before
the crossing time `τ x` of `x`: so `ε (f (φ_{τ w} x) - f (φ_{τ w} w))` is positive exactly when
`ε (τ x - τ w)` is. -/
theorem pos_mul_apply_flow_levelCrossingTime_sub_iff {w : X} (hw : ∃ t, f (φ t w) = c)
    (hanti : StrictAnti fun t ↦ f (φ t x)) (h : ∃ t, f (φ t x) = c) (ε : ℝ) :
    0 < ε * (f (φ (levelCrossingTime φ f c w) x) - f (φ (levelCrossingTime φ f c w) w)) ↔
      0 < ε * (levelCrossingTime φ f c x - levelCrossingTime φ f c w) := by
  rw [apply_flow_levelCrossingTime hw, ← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul,
    sign_apply_flow_sub_eq_sign_levelCrossingTime_sub hanti h]

/-- Flowing a point for time `t` subtracts `t` from its crossing time. -/
@[simp]
theorem levelCrossingTime_flow (hanti : StrictAnti fun t ↦ f (φ t x))
    (h : ∃ t, f (φ t x) = c) (t : ℝ) :
    levelCrossingTime φ f c (φ t x) = levelCrossingTime φ f c x - t := by
  obtain ⟨s, hs⟩ := h
  have h' : ∃ s, f (φ s (φ t x)) = c := ⟨s - t, by rwa [← φ.map_add, sub_add_cancel]⟩
  have hanti' : StrictAnti fun s ↦ f (φ s (φ t x)) := fun a b hab ↦ by
    simpa only [← φ.map_add] using hanti (add_lt_add_left hab t)
  refine ((eq_levelCrossingTime_iff hanti' h').2 ?_).symm
  rw [← φ.map_add, sub_add_cancel]
  exact apply_flow_levelCrossingTime ⟨s, hs⟩

/-- Along an orbit on which `f` strictly decreases, the orbit through any of its points crosses the
level `f (φ s x)` at `φ s x`. -/
theorem flow_levelCrossingTime_flow {s : ℝ} (hanti : StrictAnti fun t ↦ f (φ t x))
    (hs : f (φ s x) = c) (t : ℝ) :
    φ (levelCrossingTime φ f c (φ t x)) (φ t x) = φ s x := by
  rw [levelCrossingTime_flow hanti ⟨s, hs⟩, ← (eq_levelCrossingTime_iff hanti ⟨s, hs⟩).2 hs,
    ← φ.map_add, sub_add_cancel]

section InvariantSet

variable {S : Set X} (hS : IsInvariant φ S) (hf : ContinuousOn f S)
  (hanti : ∀ x ∈ S, StrictAnti fun t ↦ f (φ t x)) (hex : ∀ x ∈ S, ∃ t, f (φ t x) = c)

include hS hf hanti hex in
/-- **The crossing time is continuous** on an invariant set along whose orbits `f` is continuous and
strictly decreasing, and each of whose orbits meets the level. -/
theorem continuousOn_levelCrossingTime : ContinuousOn (levelCrossingTime φ f c) S := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x
  have hvalue (u : ℝ) : Continuous fun y : ↥S ↦ f (φ u y.val) :=
    hf.comp_continuous (φ.continuous continuous_const continuous_subtypeVal)
      fun y ↦ hS u y.property
  have ht (y : ↥S) : f (φ (levelCrossingTime φ f c y) y.val) = c :=
    apply_flow_levelCrossingTime (hex y y.property)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- Before the crossing time of `x` the orbit is above the level, and so are nearby orbits.
    have hval : c < f (φ a x.val) := ht x ▸ hanti x x.property ha
    filter_upwards [(hvalue a).continuousAt.eventually (eventually_gt_nhds hval)] with y hy
    by_contra hle
    exact (hanti y y.property).antitone (not_lt.1 hle) |>.trans_eq (ht y) |>.not_gt hy
  · have hval : f (φ b x.val) < c := ht x ▸ hanti x x.property hb
    filter_upwards [(hvalue b).continuousAt.eventually (eventually_lt_nhds hval)] with y hy
    by_contra hle
    exact (ht y).symm.trans_le ((hanti y y.property).antitone (not_lt.1 hle)) |>.not_gt hy

include hS hf hanti hex in
/-- **Points on a level of convergent orbits converge.** Let the points `v a`, eventually in `S`,
tend to a point `x` of `S`, and let `w a` be a point of the orbit of `v a` on the level `c`. Then
the `w a` tend to the point of the orbit of `x` on this level. -/
theorem exists_tendsto_flow_of_apply_eq_of_mem {α : Type*} {l : Filter α} {v w : α → X}
    (hx : x ∈ S) (hv : ∀ᶠ a in l, v a ∈ S) (hlim : Tendsto v l (𝓝 x))
    (hw : ∀ a, f (w a) = c ∧ ∃ t, φ t (v a) = w a) :
    ∃ t, f (φ t x) = c ∧ Tendsto w l (𝓝 (φ t x)) := by
  -- The orbits cross the level at times that depend continuously on the point.
  have hτ : Tendsto (fun a ↦ levelCrossingTime φ f c (v a)) l (𝓝 (levelCrossingTime φ f c x)) :=
    (continuousOn_levelCrossingTime hS hf hanti hex x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, hv⟩)
  refine ⟨_, apply_flow_levelCrossingTime (hex x hx),
    (((φ.continuous continuous_fst continuous_snd).tendsto (_, x)).comp
      (hτ.prodMk_nhds hlim)).congr' (hv.mono fun a ha ↦ ?_)⟩
  obtain ⟨hwc, t, ht⟩ := hw a
  have ht' := (eq_levelCrossingTime_iff (hanti _ ha) (hex _ ha)).2 ((congrArg f ht).trans hwc)
  simp only [Function.comp_apply, ← ht', ht]

/-- The negative crossing time, a time coordinate on the invariant set `S`. -/
private def levelTimeCoord (φ : _root_.Flow ℝ X) (f : X → ℝ) (S : Set X) (c : ℝ) (x : ↥S) : ℝ :=
  -levelCrossingTime φ f c x

/- Not a `rfl` lemma, so that `simp` does not unfold `levelTimeCoord` inside the dependent
arguments of `Flow.timeSliceHomeomorph`, which would block its projection lemmas. -/
private theorem levelTimeCoord_apply (x : ↥S) :
    levelTimeCoord φ f S c x = -levelCrossingTime φ f c x := by
  rw [levelTimeCoord]

include hS hf hanti hex in
private theorem continuous_levelTimeCoord : Continuous (levelTimeCoord φ f S c) :=
  (continuousOn_iff_continuous_domRestrict.1 (continuousOn_levelCrossingTime hS hf hanti hex)).neg

include hS hanti hex in
private theorem levelTimeCoord_flow (t : ℝ) (x : ↥S) :
    levelTimeCoord φ f S c ((φ.restrict hS) t x) = t + levelTimeCoord φ f S c x := by
  simp only [levelTimeCoord, coe_restrict_apply,
    levelCrossingTime_flow (hanti _ x.property) (hex _ x.property)]
  ring

/-- Identify the zero fibre of the negative crossing time with the level slice. -/
private def zeroCrossingTimeHomeomorphLevelSlice :
    {x : ↥S | levelTimeCoord φ f S c x = 0} ≃ₜ ↥(S ∩ {x | f x = c}) where
  toFun x := ⟨x.val.val, x.val.property,
    (levelCrossingTime_eq_zero_iff (hanti _ x.val.property) (hex _ x.val.property)).1
        (neg_eq_zero.1 x.property)⟩
  invFun x := ⟨⟨x.val, x.property.1⟩,
    neg_eq_zero.2 ((levelCrossingTime_eq_zero_iff (hanti _ x.property.1)
        (hex _ x.property.1)).2 x.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private theorem coe_zeroCrossingTimeHomeomorphLevelSlice
    (x : {x : ↥S | levelTimeCoord φ f S c x = 0}) :
    (zeroCrossingTimeHomeomorphLevelSlice hanti hex x : X) = x.val.val :=
  rfl

/-- **An invariant set is the product of time with a level slice.** The first coordinate is the
negative crossing time, and the inverse flows a point of the slice for the given time. -/
def homeomorphProdLevelSlice : ↥S ≃ₜ ℝ × ↥(S ∩ {x | f x = c}) :=
  ((φ.restrict hS).timeSliceHomeomorph
    (levelTimeCoord φ f S c) (continuous_levelTimeCoord hS hf hanti hex)
    (levelTimeCoord_flow hS hanti hex)).trans
    ((Homeomorph.refl ℝ).prodCongr (zeroCrossingTimeHomeomorphLevelSlice hanti hex))

@[simp]
theorem homeomorphProdLevelSlice_fst (x : ↥S) :
    (homeomorphProdLevelSlice hS hf hanti hex x).1 = -levelCrossingTime φ f c x := by
  simp [homeomorphProdLevelSlice, Homeomorph.trans_apply, Homeomorph.coe_prodCongr,
    levelTimeCoord_apply]

@[simp]
theorem homeomorphProdLevelSlice_snd_coe (x : ↥S) :
    ((homeomorphProdLevelSlice hS hf hanti hex x).2 : X) =
      φ (levelCrossingTime φ f c x) x := by
  simp [homeomorphProdLevelSlice, Homeomorph.trans_apply, Homeomorph.coe_prodCongr,
    coe_zeroCrossingTimeHomeomorphLevelSlice, levelTimeCoord_apply]

@[simp]
theorem homeomorphProdLevelSlice_symm_apply (tx : ℝ × ↥(S ∩ {x | f x = c})) :
    ((homeomorphProdLevelSlice hS hf hanti hex).symm tx : X) = φ tx.1 tx.2.val := by
  simp [homeomorphProdLevelSlice, zeroCrossingTimeHomeomorphLevelSlice]

/-- In product coordinates time translation changes only the real coordinate. -/
@[simp]
theorem homeomorphProdLevelSlice_flow (t : ℝ) (x : ↥S) :
    homeomorphProdLevelSlice hS hf hanti hex ((φ.restrict hS) t x) =
      (t + (homeomorphProdLevelSlice hS hf hanti hex x).1,
        (homeomorphProdLevelSlice hS hf hanti hex x).2) := by
  have h := levelCrossingTime_flow (hanti _ x.property) (hex _ x.property) t
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp only [homeomorphProdLevelSlice_fst, coe_restrict_apply, h]
    ring
  · simp only [homeomorphProdLevelSlice_snd_coe, coe_restrict_apply, h, ← φ.map_add,
      sub_add_cancel]

include hS hf hanti hex in
/-- **Time translation on the invariant set is proper**, for a Hausdorff space `X`. This is
properness of the action map `(t, x) ↦ (φ t x, x)` for the subspace topology of `S`, such as the
connecting set `Wᵘ(p) ∩ Wˢ(q)`, not properness of an individual trajectory in `X`. -/
theorem isProperMap_restrict_pair [T2Space X] :
    IsProperMap fun tx : ℝ × ↥S ↦ ((φ.restrict hS) tx.1 tx.2, tx.2) :=
  isProperMap_flow_pair_of_timeCoordinate _ _ (continuous_levelTimeCoord hS hf hanti hex)
    (levelTimeCoord_flow hS hanti hex)

include hS hf hanti hex in
private theorem exists_homeomorph_levelSlice :
    ∃ e : Quotient (orbitRelOn φ S) ≃ₜ ↥(S ∩ {x | f x = c}),
      ∀ x, e.symm x = Quotient.mk _ ⟨x.val, x.property.1⟩ := by
  let i : C(↥(S ∩ {x | f x = c}), ↥S) :=
    ⟨fun x ↦ ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
  -- The retraction onto the slice is the second coordinate of the product homeomorphism.
  let s : C(↥S, ↥(S ∩ {x | f x = c})) :=
    ⟨fun x ↦ (homeomorphProdLevelSlice hS hf hanti hex x).2,
      continuous_snd.comp (homeomorphProdLevelSlice hS hf hanti hex).continuous⟩
  have hs (x : ↥S) : (s x : X) = φ (levelCrossingTime φ f c x) x :=
    homeomorphProdLevelSlice_snd_coe hS hf hanti hex x
  have hzero (x : ↥(S ∩ {x | f x = c})) : levelCrossingTime φ f c (i x) = 0 :=
    (levelCrossingTime_eq_zero_iff (hanti _ x.property.1) (hex _ x.property.1)).2 x.property.2
  have hright : Function.RightInverse i s := fun x ↦ Subtype.ext <| by
    rw [hs, hzero, φ.map_zero_apply]
    rfl
  have hrel (x y : ↥S) : orbitRelOn φ S x y ↔ Setoid.ker s x y := by
    rw [Setoid.ker_def, orbitRelOn_apply, ← Subtype.coe_inj, hs, hs]
    constructor
    · rintro ⟨t, ht⟩
      have hxy : x = (φ.restrict hS) t y := Subtype.ext ht.symm
      rw [hxy, coe_restrict_apply, levelCrossingTime_flow (hanti _ y.property) (hex _ y.property),
        ← φ.map_add, sub_add_cancel]
    · intro h
      refine ⟨levelCrossingTime φ f c y - levelCrossingTime φ f c x, ?_⟩
      rw [sub_eq_neg_add, φ.map_add, ← h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  refine ⟨(Homeomorph.Quotient.congrRight hrel).trans hright.homeomorph, fun x ↦ ?_⟩
  -- The inverse of `Function.RightInverse.homeomorph` is `Quotient.mk` composed with `i`, and the
  -- inverse of `Homeomorph.Quotient.congrRight` preserves representatives.
  rfl

/-- **Unparametrized orbits are a level slice.** The quotient of the invariant set `S` by time
translation is homeomorphic to its level slice; the inverse sends a point of the slice to its orbit
class. For the connecting set `S = Wᵘ(p) ∩ Wˢ(q)` the quotient is the space of unparametrized
orbits from `p` to `q`. -/
def orbitQuotientHomeomorphLevelSlice : Quotient (orbitRelOn φ S) ≃ₜ ↥(S ∩ {x | f x = c}) :=
  Classical.choose (exists_homeomorph_levelSlice hS hf hanti hex)

/-- The inverse sends a point of the slice to its orbit class. -/
@[simp]
theorem orbitQuotientHomeomorphLevelSlice_symm_apply (x : ↥(S ∩ {x | f x = c})) :
    (orbitQuotientHomeomorphLevelSlice hS hf hanti hex).symm x =
      Quotient.mk _ ⟨x.val, x.property.1⟩ :=
  Classical.choose_spec (exists_homeomorph_levelSlice hS hf hanti hex) x

/-- The image of an orbit class is the point of that orbit on the slice. -/
theorem orbitQuotientHomeomorphLevelSlice_mk_eq_iff (x : ↥S) (y : ↥(S ∩ {x | f x = c})) :
    orbitQuotientHomeomorphLevelSlice hS hf hanti hex (Quotient.mk _ x) = y ↔
      ∃ t : ℝ, φ t y.val = x.val := by
  rw [← Homeomorph.eq_symm_apply, orbitQuotientHomeomorphLevelSlice_symm_apply, Quotient.eq]
  exact orbitRelOn_apply _ _

/-- The image of an orbit class is the point of the orbit at its crossing time. -/
@[simp]
theorem coe_orbitQuotientHomeomorphLevelSlice_mk (x : ↥S) :
    (orbitQuotientHomeomorphLevelSlice hS hf hanti hex (Quotient.mk _ x) : X) =
      φ (levelCrossingTime φ f c x) x := by
  have hy : φ (levelCrossingTime φ f c x) x.val ∈ S ∩ {x | f x = c} :=
    ⟨hS _ x.property, apply_flow_levelCrossingTime (hex x x.property)⟩
  rw [(orbitQuotientHomeomorphLevelSlice_mk_eq_iff hS hf hanti hex x ⟨_, hy⟩).2
    ⟨-levelCrossingTime φ f c x, by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]⟩]

/-- **Level slices do not depend on the level.** Two level slices of the invariant set `S`, each met
by every orbit in `S`, are homeomorphic by following the flow: a point of the first slice is sent to
the point of its orbit on the second. -/
def levelSliceHomeomorph (hex' : ∀ x ∈ S, ∃ t, f (φ t x) = c') :
    ↥(S ∩ {x | f x = c}) ≃ₜ ↥(S ∩ {x | f x = c'}) :=
  (orbitQuotientHomeomorphLevelSlice hS hf hanti hex).symm.trans
    (orbitQuotientHomeomorphLevelSlice hS hf hanti hex')

@[simp]
theorem coe_levelSliceHomeomorph (hex' : ∀ x ∈ S, ∃ t, f (φ t x) = c')
    (x : ↥(S ∩ {x | f x = c})) :
    (levelSliceHomeomorph hS hf hanti hex hex' x : X) = φ (levelCrossingTime φ f c' x) x := by
  simp [levelSliceHomeomorph]

/-- Following the flow back from the second slice to the first inverts `Flow.levelSliceHomeomorph`.
-/
@[simp]
theorem levelSliceHomeomorph_symm (hex' : ∀ x ∈ S, ∃ t, f (φ t x) = c') :
    (levelSliceHomeomorph hS hf hanti hex hex').symm =
      levelSliceHomeomorph hS hf hanti hex' hex := by
  ext x
  simp only [levelSliceHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.trans_apply]

include hS hanti hex in
/-- **Following the flow is a bijection between level slices.** Sending a point of the slice
`S ∩ {f = c}` to the point of its orbit on the level `c'` is a bijection onto `S ∩ {f = c'}`;
no continuity of `f` is needed. -/
theorem bijOn_flow_levelCrossingTime (hex' : ∀ x ∈ S, ∃ t, f (φ t x) = c') :
    BijOn (fun x ↦ φ (levelCrossingTime φ f c' x) x) (S ∩ {x | f x = c}) (S ∩ {x | f x = c'}) := by
  refine ⟨fun x hx ↦ ⟨hS _ hx.1, apply_flow_levelCrossingTime (hex' x hx.1)⟩,
    fun x hx x' hx' h ↦ ?_, fun y hy ↦ ?_⟩
  · have h' := congrArg (φ (-levelCrossingTime φ f c' x')) h
    simp only [← φ.map_add, neg_add_cancel, φ.map_zero_apply] at h'
    have hs : -levelCrossingTime φ f c' x' + levelCrossingTime φ f c' x = 0 :=
      (hanti x hx.1).injective (by rw [h', φ.map_zero_apply]; exact hx'.2.trans hx.2.symm)
    rw [hs, φ.map_zero_apply] at h'
    exact h'
  · obtain ⟨t, ht⟩ := hex y hy.1
    refine ⟨φ t y, ⟨hS _ hy.1, ht⟩, ?_⟩
    exact (flow_levelCrossingTime_flow (hanti y hy.1) (s := 0)
      (by rw [φ.map_zero_apply]; exact hy.2) t).trans (φ.map_zero_apply y)

end InvariantSet

/-- The points whose orbits cross the level `c`, with `f` strictly decreasing along them, form an
invariant set: flowing shifts the parametrization of the orbit. -/
theorem isInvariant_setOf_strictAnti_and_exists_apply_eq (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ℝ) :
    IsInvariant φ {x | (StrictAnti fun t ↦ f (φ t x)) ∧ ∃ t, f (φ t x) = c} := by
  refine fun t x hx ↦ ⟨fun a b hab ↦ ?_, ?_⟩
  · simpa only [← φ.map_add] using hx.1 (add_lt_add_left hab t)
  · obtain ⟨s, hs⟩ := hx.2
    exact ⟨s - t, by rwa [← φ.map_add, sub_add_cancel]⟩

/-- For a continuous `f`, the crossing time of a level `c` is continuous on the points whose orbits
cross `c` with `f` strictly decreasing along them. -/
theorem continuousOn_levelCrossingTime_of_continuous (hf : Continuous f) :
    ContinuousOn (levelCrossingTime φ f c)
      {x | (StrictAnti fun t ↦ f (φ t x)) ∧ ∃ t, f (φ t x) = c} :=
  continuousOn_levelCrossingTime (isInvariant_setOf_strictAnti_and_exists_apply_eq φ f c)
    hf.continuousOn (fun _ hx ↦ hx.1) fun _ hx ↦ hx.2

/-! ### Strict Lyapunov functions -/

section Lyapunov

variable (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)

include hlt hf

/-- **Points on a level of convergent orbits converge.** Let `f` be a continuous strict Lyapunov
function, and let the points `v a` tend to a point `x` that is not a rest point and whose orbit
meets the level `b`. If `w a` is a point of the orbit of `v a` on this level, then the `w a` tend to
the point of the orbit of `x` on this level. The orbits of the `v a` and of `x` may have different
ends, as they do when the `v a` converge to a component of a broken orbit. -/
theorem exists_tendsto_flow_of_apply_eq {α : Type*} {l : Filter α} {v w : α → X} {b : ℝ}
    (hx : ¬ ∀ t, φ t x = x) (hxb : ∃ t, f (φ t x) = b) (hlim : Tendsto v l (𝓝 x))
    (hw : ∀ a, f (w a) = b ∧ ∃ t, φ t (v a) = w a) :
    ∃ t, f (φ t x) = b ∧ Tendsto w l (𝓝 (φ t x)) := by
  refine exists_tendsto_flow_of_apply_eq_of_mem
    (isInvariant_setOf_strictAnti_and_exists_apply_eq φ f b) hf.continuousOn (fun _ h ↦ h.1)
    (fun _ h ↦ h.2) ⟨strictAnti_apply_of_not_forall_eq hlt hx, hxb⟩ ?_ hlim hw
  -- As `f` drops from `x` to `φ 1 x`, it eventually drops from `v a` to `φ 1 (v a)`, so the `v a`
  -- are eventually not rest points.
  have h₁ : Tendsto (fun a ↦ f (φ 1 (v a))) l (𝓝 (f (φ 1 x))) :=
    ((hf.comp (φ.continuous continuous_const continuous_id)).tendsto x).comp hlim
  filter_upwards [h₁.eventually_lt ((hf.tendsto x).comp hlim)
    (apply_lt_of_not_forall_eq hlt hx one_pos)] with a ha
  obtain ⟨hwb, t, ht⟩ := hw a
  exact ⟨strictAnti_apply_of_not_forall_eq hlt fun h ↦ ha.ne (by rw [h, Function.comp_apply]), t,
    by rw [ht, hwb]⟩

end Lyapunov

section Connecting

variable [T1Space X]

/-- **The unparametrized orbits from `p` to `q ≠ p` are a level slice.** For a continuous strict
Lyapunov function `f` and a level `b` strictly between `f q` and `f p`, the space of orbits from `p`
to `q` modulo translation of time is homeomorphic to the points of these orbits on the level `b`. -/
def connectingOrbitHomeomorphLevelSlice (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x)
    (hf : Continuous f) (hpq : p ≠ q) {b : ℝ} (hb : b ∈ Ioo (f q) (f p)) :
    Quotient (φ.connectingOrbitSetoid p q) ≃ₜ
      ↥(unstableSet φ p ∩ stableSet φ q ∩ {x | f x = b}) :=
  orbitQuotientHomeomorphLevelSlice (isInvariant_unstableSet_inter_stableSet φ p q) hf.continuousOn
    (fun _ hx ↦ strictAnti_apply_of_mem_unstableSet_inter_stableSet hlt hpq hx)
    fun _ hx ↦ exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet_of_continuous hf hx hb

variable (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f) (hpq : p ≠ q)
  {b : ℝ} (hb : b ∈ Ioo (f q) (f p))

/-- A point on the level represents the class of its orbit. -/
@[simp]
theorem connectingOrbitHomeomorphLevelSlice_symm_apply
    (x : ↥(unstableSet φ p ∩ stableSet φ q ∩ {x | f x = b})) :
    (connectingOrbitHomeomorphLevelSlice hlt hf hpq hb).symm x =
      Quotient.mk _ ⟨x.val, x.property.1⟩ := by
  rw [connectingOrbitHomeomorphLevelSlice, orbitQuotientHomeomorphLevelSlice_symm_apply]

/-- The class of the orbit of `x` is represented by its point at the crossing time of the level. -/
@[simp]
theorem coe_connectingOrbitHomeomorphLevelSlice_mk (x : ↥(unstableSet φ p ∩ stableSet φ q)) :
    (connectingOrbitHomeomorphLevelSlice hlt hf hpq hb (Quotient.mk _ x) : X) =
      φ (levelCrossingTime φ f b x) x := by
  rw [connectingOrbitHomeomorphLevelSlice, coe_orbitQuotientHomeomorphLevelSlice_mk]

end Connecting

end Flow
