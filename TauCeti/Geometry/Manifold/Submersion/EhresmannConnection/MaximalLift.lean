/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.PathLift
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Topology.Algebra.Order.Group
import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.Order.Interval.Basic

/-!
# Maximal horizontal lifts and compact extension

Let `D` be a `C¹` Ehresmann connection on a map `f : P → B` which is `C²`, with `P` a Hausdorff
manifold without boundary modelled on a complete space, and let `γ` be a `C¹` path in `B` on an
open set `T` of times. Horizontal lifts of `γ` exist locally and are locally unique
(`TauCeti.IsEhresmannConnection.exists_isHorizontalLiftOn`,
`TauCeti.IsEhresmannConnection.eqOn_of_isHorizontalLiftOn`). This file glues the local lifts into
the **maximal horizontal lift** of `γ` through `x₀` at time `t₀`, and proves that it can only
stop at a finite time of `T` by escaping every compact subset of `P`.

The **maximal interval** `TauCeti.maximalHorizontalLiftInterval f D γ T t₀ x₀` is the set of times
lying in some open interval around `t₀`, contained in `T`, which carries a horizontal lift of `γ`
through `x₀` at time `t₀`. It is open and order-connected, contained in `T`, and contains `t₀`
exactly when `t₀ ∈ T` and `f x₀ = γ t₀`. The **maximal horizontal lift**
`TauCeti.maximalHorizontalLift f D γ T t₀ x₀` takes at each of these times the value of one such
lift. By uniqueness it extends every horizontal lift of `γ` through `x₀` at time `t₀` on an open
interval of `T` (`TauCeti.eqOn_maximalHorizontalLift`) and is itself a horizontal lift of `γ` on
the maximal interval (`TauCeti.isHorizontalLiftOn_maximalHorizontalLift`). It restricts to the
maximal lift on a smaller set of times, reversing it gives the maximal lift of the reversed
path `t ↦ γ (-t)`, and restarting it from its own value at another time of the maximal interval
gives the same maximal lift.

**Compact extension.** Let a horizontal lift `c` of `γ` on `Ioo a b`, with `b ∈ T`, accumulate at
a point `x` as `t → b⁻`. Then `x` lies over `γ b` since `B` is Hausdorff, and horizontal lifts
through all points near `x` at all times near `b` exist on one common interval around `b`
(`TauCeti.IsEhresmannConnection.exists_forall_exists_isHorizontalLiftOn`). The lift through
`c t₁`, for a time `t₁ < b` close to `b` at which `c t₁` is close to `x`, agrees with `c` by
uniqueness and lives past `b`, so `c` extends to a horizontal lift on a longer interval
(`TauCeti.exists_gt_isHorizontalLiftOn_of_mapClusterPt`). This applies in particular when `c`
returns to a fixed compact subset of `P` at times arbitrarily close to `b`. Consequently the
maximal horizontal lift has no cluster point at a finite endpoint `b ∈ T` of its maximal interval,
and eventually leaves every compact subset of `P` there; if it stays in one compact set on
`[t₀, b)`, with `[t₀, b] ⊆ T`, then it is defined at `b`.

Only continuity of the velocity of `γ` enters, so a `C¹` path whose velocity is not itself `C¹`
is allowed.

The definitions, the order of the results and their proofs mirror those for maximal solutions of
ODEs in `TauCeti.Analysis.ODE.Maximal` (`TauCeti.odeMaximalInterval`,
`TauCeti.odeMaximalSolution`), with horizontal lifts in place of solutions.

## Main definitions

* `TauCeti.maximalHorizontalLiftInterval`: the maximal interval of horizontal lifts of `γ`
  through `x₀` at time `t₀`.
* `TauCeti.maximalHorizontalLift`: the maximal horizontal lift.

## Main results

* `TauCeti.self_mem_maximalHorizontalLiftInterval_iff`: the maximal interval contains `t₀`
  exactly when `t₀ ∈ T` and `x₀` lies over `γ t₀`.
* `TauCeti.eqOn_maximalHorizontalLift`: the maximal horizontal lift extends every horizontal lift
  through `x₀` at time `t₀` on an open interval of `T`.
* `TauCeti.isHorizontalLiftOn_maximalHorizontalLift`: it is a horizontal lift on the maximal
  interval.
* `TauCeti.eqOn_maximalHorizontalLift_of_subset` and `TauCeti.maximalHorizontalLift_neg`:
  restriction to a smaller set of times, and reversal.
* `TauCeti.eqOn_maximalHorizontalLift_maximalHorizontalLift` and
  `TauCeti.maximalHorizontalLiftInterval_maximalHorizontalLift`: restarting the maximal lift from
  its own value at another time of the maximal interval changes neither the lift nor the interval.
* `TauCeti.exists_gt_isHorizontalLiftOn_of_mapClusterPt`,
  `TauCeti.exists_lt_isHorizontalLiftOn_of_mapClusterPt` and their compact versions
  `TauCeti.exists_gt_isHorizontalLiftOn_of_frequently_mem`,
  `TauCeti.exists_lt_isHorizontalLiftOn_of_frequently_mem`: a horizontal lift accumulating at a
  point, or returning to a compact set, near a finite endpoint of its interval of definition
  lying in `T` extends past it.
* `TauCeti.eventually_notMem_nhdsLT_maximalHorizontalLift` and
  `TauCeti.eventually_notMem_nhdsGT_maximalHorizontalLift`: the escape lemma at a finite endpoint
  of the maximal interval lying in `T`.
* `TauCeti.mem_maximalHorizontalLiftInterval_of_isCompact_of_mapsTo_Ico` and
  `TauCeti.mem_maximalHorizontalLiftInterval_of_isCompact_of_mapsTo_Ioc`: compact containment
  forces existence at a finite time.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), Theorem 9.8 (horizontal lifts of curves along a connection).
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.6, Theorem 2.13 and Corollary 2.15
  (maximal solutions and the escape from compact sets), whose argument is followed here.
* [michaellee94, mathlib4#26413: _Existence of maximal solutions for ODEs meeting
  Picard--Lindelöf conditions_](https://github.com/leanprover-community/mathlib4/pull/26413),
  for the maximal-solution and maximal-domain API direction.
-/

public section

open Set Filter Function
open scoped Manifold Topology ContDiff Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {B : Type*}
  {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)} {γ : ℝ → B} {T T' : Set ℝ}
  {t₀ t a b : ℝ} {x₀ : P} {c : ℝ → P}

/-! ### The maximal interval -/

/-- **The maximal interval of horizontal lifts** of a path `γ` on a set `T` of times through `x₀`
at time `t₀`: the set of times lying in some open interval around `t₀`, contained in `T`, which
carries a horizontal lift of `γ` with value `x₀` at `t₀`.

It is open and order-connected (`TauCeti.isOpen_maximalHorizontalLiftInterval`,
`TauCeti.ordConnected_maximalHorizontalLiftInterval`), and under the hypotheses of
`TauCeti.self_mem_maximalHorizontalLiftInterval_iff` it contains `t₀` exactly when `t₀ ∈ T` and
`f x₀ = γ t₀`. -/
def maximalHorizontalLiftInterval (f : P → B) (D : Π x : P, Submodule ℝ (TangentSpace I x))
    (γ : ℝ → B) (T : Set ℝ) (t₀ : ℝ) (x₀ : P) : Set ℝ :=
  {t | ∃ c : ℝ → P, ∃ a b : ℝ, Ioo a b ⊆ T ∧ IsHorizontalLiftOn f D γ c (Ioo a b) ∧ c t₀ = x₀ ∧
    t₀ ∈ Ioo a b ∧ t ∈ Ioo a b}

/-- A time lies in the maximal interval exactly when it lies in an open interval around `t₀`,
contained in `T`, carrying a horizontal lift of `γ` through `x₀` at time `t₀`. -/
theorem mem_maximalHorizontalLiftInterval :
    t ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀ ↔ ∃ c : ℝ → P, ∃ a b : ℝ, Ioo a b ⊆ T ∧
      IsHorizontalLiftOn f D γ c (Ioo a b) ∧ c t₀ = x₀ ∧ t₀ ∈ Ioo a b ∧ t ∈ Ioo a b :=
  Iff.rfl

/-- The domain of a horizontal lift through `x₀` at time `t₀` on an open interval of `T` is
contained in the maximal interval. -/
theorem Ioo_subset_maximalHorizontalLiftInterval (hT : Ioo a b ⊆ T)
    (hc : IsHorizontalLiftOn f D γ c (Ioo a b)) (h₀ : t₀ ∈ Ioo a b) (hx : c t₀ = x₀) :
    Ioo a b ⊆ maximalHorizontalLiftInterval f D γ T t₀ x₀ :=
  fun _ ht ↦ ⟨c, a, b, hT, hc, hx, h₀, ht⟩

/-- The maximal interval is contained in the set of times on which the path is given. -/
theorem maximalHorizontalLiftInterval_subset : maximalHorizontalLiftInterval f D γ T t₀ x₀ ⊆ T :=
  fun _ ⟨_, _, _, hT, _, _, _, ht⟩ ↦ hT ht

/-- The maximal interval grows with the set of times on which the path is given. -/
theorem maximalHorizontalLiftInterval_mono (hT : T' ⊆ T) :
    maximalHorizontalLiftInterval f D γ T' t₀ x₀ ⊆ maximalHorizontalLiftInterval f D γ T t₀ x₀ :=
  fun _ ⟨c, a, b, hT', hc, hx, h₀, ht⟩ ↦ ⟨c, a, b, hT'.trans hT, hc, hx, h₀, ht⟩

/-- The maximal interval is open. -/
theorem isOpen_maximalHorizontalLiftInterval :
    IsOpen (maximalHorizontalLiftInterval f D γ T t₀ x₀) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨c, a, b, hT, hc, hx, h₀, ht⟩
  exact ⟨Ioo a b, Ioo_subset_maximalHorizontalLiftInterval hT hc h₀ hx, isOpen_Ioo, ht⟩

/-- The maximal interval is order-connected. -/
theorem ordConnected_maximalHorizontalLiftInterval :
    (maximalHorizontalLiftInterval f D γ T t₀ x₀).OrdConnected := by
  refine ⟨fun p hp q hq u hu ↦ ?_⟩
  rcases le_or_gt t₀ u with h | h
  · obtain ⟨c, a, b, hT, hc, hx, h₀, hq'⟩ := hq
    exact Ioo_subset_maximalHorizontalLiftInterval hT hc h₀ hx
      ⟨h₀.1.trans_le h, hu.2.trans_lt hq'.2⟩
  · obtain ⟨c, a, b, hT, hc, hx, h₀, hp'⟩ := hp
    exact Ioo_subset_maximalHorizontalLiftInterval hT hc h₀ hx ⟨hp'.1.trans_le hu.1, h.trans h₀.2⟩

/-- The maximal interval contains `t₀` as soon as it is nonempty. -/
theorem self_mem_maximalHorizontalLiftInterval_of_nonempty
    (h : (maximalHorizontalLiftInterval f D γ T t₀ x₀).Nonempty) :
    t₀ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀ := by
  obtain ⟨_, c, a, b, hT, hc, hx, h₀, -⟩ := h
  exact ⟨c, a, b, hT, hc, hx, h₀, h₀⟩

/-- Reversing in time a horizontal lift which witnesses
`-t ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀` gives one which witnesses
`t ∈ maximalHorizontalLiftInterval f D (fun u ↦ γ (-u)) (-T) (-t₀) x₀`. -/
private theorem maximalHorizontalLiftInterval_neg_witness (hT : Ioo a b ⊆ T)
    (hc : IsHorizontalLiftOn f D γ c (Ioo a b)) (hx : c t₀ = x₀) (h₀ : t₀ ∈ Ioo a b)
    (ht : -t ∈ Ioo a b) :
    Ioo (-b) (-a) ⊆ -T ∧
      IsHorizontalLiftOn f D (fun u ↦ γ (-u)) (fun u ↦ c (-u)) (Ioo (-b) (-a)) ∧
      c (-(-t₀)) = x₀ ∧ -t₀ ∈ Ioo (-b) (-a) ∧ t ∈ Ioo (-b) (-a) :=
  ⟨by simpa only [neg_Ioo] using neg_subset_neg.2 hT, hc.comp_neg_Ioo, by rwa [neg_neg],
    ⟨neg_lt_neg h₀.2, neg_lt_neg h₀.1⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

private theorem neg_maximalHorizontalLiftInterval_subset :
    -maximalHorizontalLiftInterval f D γ T t₀ x₀ ⊆
      maximalHorizontalLiftInterval f D (fun t ↦ γ (-t)) (-T) (-t₀) x₀ := fun _ ht ↦
  let ⟨c, a, b, hT, hc, hx, h₀, ht⟩ := Set.mem_neg.1 ht
  ⟨fun u ↦ c (-u), -b, -a, maximalHorizontalLiftInterval_neg_witness hT hc hx h₀ ht⟩

/-- **Time reversal of the maximal interval.** The maximal interval of the reversed path
`t ↦ γ (-t)` on `-T` through `x₀` at time `-t₀` is the negation of that of `γ` on `T` through `x₀`
at time `t₀`. -/
theorem neg_maximalHorizontalLiftInterval :
    -maximalHorizontalLiftInterval f D γ T t₀ x₀ =
      maximalHorizontalLiftInterval f D (fun t ↦ γ (-t)) (-T) (-t₀) x₀ := by
  refine neg_maximalHorizontalLiftInterval_subset.antisymm (Set.neg_subset.1 ?_)
  simpa using neg_maximalHorizontalLiftInterval_subset (f := f) (D := D) (γ := fun t ↦ γ (-t))
    (T := -T) (t₀ := -t₀) (x₀ := x₀)

/-- The maximal interval contains an open interval around `t₀` with the same right endpoint. -/
theorem exists_Ioo_subset_maximalHorizontalLiftInterval_of_isLUB
    (hb : IsLUB (maximalHorizontalLiftInterval f D γ T t₀ x₀) b) :
    ∃ a < t₀, t₀ < b ∧ Ioo a b ⊆ maximalHorizontalLiftInterval f D γ T t₀ x₀ :=
  isOpen_maximalHorizontalLiftInterval.exists_Ioo_subset_of_isLUB
    ordConnected_maximalHorizontalLiftInterval
    (self_mem_maximalHorizontalLiftInterval_of_nonempty hb.nonempty) hb

/-- The maximal interval contains an open interval around `t₀` with the same left endpoint. -/
theorem exists_Ioo_subset_maximalHorizontalLiftInterval_of_isGLB
    (ha : IsGLB (maximalHorizontalLiftInterval f D γ T t₀ x₀) a) :
    ∃ b > t₀, a < t₀ ∧ Ioo a b ⊆ maximalHorizontalLiftInterval f D γ T t₀ x₀ :=
  isOpen_maximalHorizontalLiftInterval.exists_Ioo_subset_of_isGLB
    ordConnected_maximalHorizontalLiftInterval
    (self_mem_maximalHorizontalLiftInterval_of_nonempty ha.nonempty) ha

/-! ### The maximal horizontal lift -/

/-- **The maximal horizontal lift** of a path `γ` on a set `T` of times through `x₀` at time `t₀`:
at a time of `TauCeti.maximalHorizontalLiftInterval f D γ T t₀ x₀` it is the value there of one
horizontal lift witnessing that membership, chosen arbitrarily, and outside that set it is
junk-valued at `x₀`.

For a `C¹` connection on a `C²` map from a Hausdorff manifold without boundary and a `C¹` path,
uniqueness of horizontal lifts makes the value independent of the witness
(`TauCeti.eqOn_maximalHorizontalLift`); that theorem, rather than this definition, is what the
results below use. -/
noncomputable def maximalHorizontalLift (f : P → B) (D : Π x : P, Submodule ℝ (TangentSpace I x))
    (γ : ℝ → B) (T : Set ℝ) (t₀ : ℝ) (x₀ : P) (t : ℝ) : P :=
  letI := Classical.dec (t ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀)
  if h : t ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀ then h.choose t else x₀

/-- Outside the maximal interval, the junk value of the maximal horizontal lift is its initial
value. -/
@[simp]
theorem maximalHorizontalLift_of_notMem (h : t ∉ maximalHorizontalLiftInterval f D γ T t₀ x₀) :
    maximalHorizontalLift f D γ T t₀ x₀ t = x₀ := by
  simp [maximalHorizontalLift, h]

/-- At a time of the maximal interval, the maximal horizontal lift takes the value of some
horizontal lift through `x₀` at time `t₀` on an open interval of `T`. -/
theorem exists_maximalHorizontalLift_eq (h : t ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀) :
    ∃ c : ℝ → P, ∃ a b : ℝ, Ioo a b ⊆ T ∧ IsHorizontalLiftOn f D γ c (Ioo a b) ∧ c t₀ = x₀ ∧
      t₀ ∈ Ioo a b ∧ t ∈ Ioo a b ∧ maximalHorizontalLift f D γ T t₀ x₀ t = c t := by
  obtain ⟨a, b, hc⟩ := h.choose_spec
  refine ⟨h.choose, a, b, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_⟩
  rw [maximalHorizontalLift, dite_eq_left h]

/-- At the initial time, the maximal horizontal lift takes its prescribed initial value. -/
@[simp]
theorem maximalHorizontalLift_self : maximalHorizontalLift f D γ T t₀ x₀ t₀ = x₀ := by
  by_cases h : t₀ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀
  · obtain ⟨c, _, _, _, _, hx, _, _, heq⟩ := exists_maximalHorizontalLift_eq h
    rw [heq, hx]
  · exact maximalHorizontalLift_of_notMem h

variable [TopologicalSpace B] [ChartedSpace G B] [IsManifold I 2 P] [IsManifold J 2 B]
  [T2Space P] [BoundarylessManifold I P] (hD : IsEhresmannConnection I J 1 f D)
  (hf : ContMDiff I J 2 f) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ T)
include hD hf hγ

/-- **The maximal horizontal lift extends every horizontal lift through `(t₀, x₀)`.** For a `C¹`
Ehresmann connection on a `C²` map from a Hausdorff manifold without boundary, and a `C¹` path on
`T`, a horizontal lift with value `x₀` at `t₀` on an open interval around `t₀` contained in `T` is
the restriction of `TauCeti.maximalHorizontalLift f D γ T t₀ x₀` to that interval. -/
theorem eqOn_maximalHorizontalLift (hT : Ioo a b ⊆ T) (hc : IsHorizontalLiftOn f D γ c (Ioo a b))
    (h₀ : t₀ ∈ Ioo a b) (hx : c t₀ = x₀) :
    EqOn (maximalHorizontalLift f D γ T t₀ x₀) c (Ioo a b) := by
  intro t ht
  obtain ⟨c', a', b', -, hc', hx', h₀', ht', heq⟩ :=
    exists_maximalHorizontalLift_eq (Ioo_subset_maximalHorizontalLiftInterval hT hc h₀ hx ht)
  -- Both lifts are horizontal on the common interval `K`, which contains `t₀` and `t`.
  set K := Ioo (max a a') (min b b')
  have hK' : K ⊆ Ioo a' b' := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hK : K ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  rw [heq]
  exact hD.eqOn_of_isHorizontalLiftOn (fun _ _ ↦ hf.contMDiffAt)
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (hγ.mono (hK.trans hT)) isOpen_Ioo
    isPreconnected_Ioo (hc'.mono hK') (hc.mono hK) ⟨max_lt h₀.1 h₀'.1, lt_min h₀.2 h₀'.2⟩
    (hx'.trans hx.symm) ⟨max_lt ht.1 ht'.1, lt_min ht.2 ht'.2⟩

/-- **The maximal horizontal lift is a horizontal lift** of `γ` on the maximal interval. -/
theorem isHorizontalLiftOn_maximalHorizontalLift :
    IsHorizontalLiftOn f D γ (maximalHorizontalLift f D γ T t₀ x₀)
      (maximalHorizontalLiftInterval f D γ T t₀ x₀) := by
  rw [isHorizontalLiftOn_iff_forall_singleton]
  rintro t ⟨c, a, b, hT, hc, hx, h₀, ht⟩
  have heq := eqOn_maximalHorizontalLift hD hf hγ hT hc h₀ hx
  refine (hc.mono (singleton_subset_iff.2 ht)).congr_of_eventuallyEq fun _ hu ↦ ?_
  rw [mem_singleton_iff.1 hu]
  exact heq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)

omit [T2Space P] in
/-- **Local existence.** For a `C¹` Ehresmann connection on a `C²` map from a manifold without
boundary modelled on a complete space, and a `C¹` path on an open set `T`, the maximal
interval through `x₀` at time `t₀` contains `t₀` exactly when `t₀ ∈ T` and `x₀` lies over
`γ t₀`. -/
theorem self_mem_maximalHorizontalLiftInterval_iff [CompleteSpace E] (hT : IsOpen T) :
    t₀ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀ ↔ t₀ ∈ T ∧ f x₀ = γ t₀ := by
  refine ⟨fun h ↦ ⟨maximalHorizontalLiftInterval_subset h, ?_⟩, fun ⟨ht₀, hx₀⟩ ↦ ?_⟩
  · obtain ⟨c, _, _, _, hc, hx, h₀, -⟩ := h
    exact hx ▸ hc.apply_eq h₀
  obtain ⟨τ, hτ, hτT, N, hN, h⟩ := hD.exists_forall_exists_isHorizontalLiftOn hf.contMDiffAt
    BoundarylessManifold.isInteriorPoint hγ hT ht₀ hx₀
  have h₀ : t₀ ∈ Ioo (t₀ - τ) (t₀ + τ) := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc₀, hc⟩ := h t₀ h₀ x₀ (mem_of_mem_nhds hN) hx₀
  exact Ioo_subset_maximalHorizontalLiftInterval hτT hc h₀ hc₀ h₀

/-- **Restriction.** If `T' ⊆ T`, the maximal horizontal lift of `γ` on `T'` is the restriction of
the maximal horizontal lift of `γ` on `T` to the maximal interval on `T'`, which is contained in
the maximal interval on `T` (`TauCeti.maximalHorizontalLiftInterval_mono`). -/
theorem eqOn_maximalHorizontalLift_of_subset (hT : T' ⊆ T) :
    EqOn (maximalHorizontalLift f D γ T' t₀ x₀) (maximalHorizontalLift f D γ T t₀ x₀)
      (maximalHorizontalLiftInterval f D γ T' t₀ x₀) := fun _ ht ↦ by
  obtain ⟨c, a, b, hT', hc, hx, h₀, ht', heq⟩ := exists_maximalHorizontalLift_eq ht
  rw [heq, eqOn_maximalHorizontalLift hD hf hγ (hT'.trans hT) hc h₀ hx ht']

/-- **Time reversal of the maximal horizontal lift.** `t ↦ maximalHorizontalLift f D γ T t₀ x₀ (-t)`
is the maximal horizontal lift of the reversed path `t ↦ γ (-t)` on `-T` through `x₀` at time
`-t₀`. -/
theorem maximalHorizontalLift_neg (t : ℝ) :
    maximalHorizontalLift f D γ T t₀ x₀ (-t) =
      maximalHorizontalLift f D (fun u ↦ γ (-u)) (-T) (-t₀) x₀ t := by
  by_cases h : -t ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀
  · obtain ⟨c, a, b, hT, hc, hx, h₀, ht, heq⟩ := exists_maximalHorizontalLift_eq h
    obtain ⟨hT', hc', hx', h₀', ht'⟩ := maximalHorizontalLiftInterval_neg_witness hT hc hx h₀ ht
    rw [heq]
    exact (eqOn_maximalHorizontalLift hD hf hγ.comp_neg hT' hc' h₀' hx' ht').symm
  · have h' : t ∉ maximalHorizontalLiftInterval f D (fun u ↦ γ (-u)) (-T) (-t₀) x₀ := by
      rwa [← neg_maximalHorizontalLiftInterval, Set.mem_neg]
    rw [maximalHorizontalLift_of_notMem h, maximalHorizontalLift_of_notMem h']

/-- Any two times of the maximal interval lie in an open interval inside it, on which the maximal
horizontal lift is a horizontal lift. -/
private theorem exists_Ioo_isHorizontalLiftOn_maximalHorizontalLift {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀)
    (h₂ : t₂ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀) :
    ∃ a b : ℝ, t₁ ∈ Ioo a b ∧ t₂ ∈ Ioo a b ∧ Ioo a b ⊆ T ∧
      IsHorizontalLiftOn f D γ (maximalHorizontalLift f D γ T t₀ x₀) (Ioo a b) := by
  obtain ⟨a, b, hab, hsub⟩ := isOpen_maximalHorizontalLiftInterval.exists_Ioo_subset_of_uIcc_subset
    (ordConnected_maximalHorizontalLiftInterval.uIcc_subset h₁ h₂)
  exact ⟨a, b, hab left_mem_uIcc, hab right_mem_uIcc,
    hsub.trans maximalHorizontalLiftInterval_subset,
    (isHorizontalLiftOn_maximalHorizontalLift hD hf hγ).mono hsub⟩

private theorem maximalHorizontalLiftInterval_subset_maximalHorizontalLift {t₁ : ℝ}
    (h₁ : t₁ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀) :
    maximalHorizontalLiftInterval f D γ T t₀ x₀ ⊆
      maximalHorizontalLiftInterval f D γ T t₁ (maximalHorizontalLift f D γ T t₀ x₀ t₁) :=
  fun _ ht ↦ by
    obtain ⟨a, b, h₁', ht', hT, hc⟩ :=
      exists_Ioo_isHorizontalLiftOn_maximalHorizontalLift hD hf hγ h₁ ht
    exact Ioo_subset_maximalHorizontalLiftInterval hT hc h₁' rfl ht'

/-- **Restarting the maximal horizontal lift.** The maximal horizontal lift through its own value
at a time `t₁` of its maximal interval agrees with it on that interval. -/
theorem eqOn_maximalHorizontalLift_maximalHorizontalLift {t₁ : ℝ}
    (h₁ : t₁ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀) :
    EqOn (maximalHorizontalLift f D γ T t₁ (maximalHorizontalLift f D γ T t₀ x₀ t₁))
      (maximalHorizontalLift f D γ T t₀ x₀) (maximalHorizontalLiftInterval f D γ T t₀ x₀) :=
  fun _ ht ↦ by
    obtain ⟨a, b, h₁', ht', hT, hc⟩ :=
      exists_Ioo_isHorizontalLiftOn_maximalHorizontalLift hD hf hγ h₁ ht
    exact eqOn_maximalHorizontalLift hD hf hγ hT hc h₁' rfl ht'

/-- **Restarting the maximal interval.** The maximal interval through the value of the maximal
horizontal lift at a time `t₁` of its maximal interval is that same interval: the maximal lift
through that value at time `t₁` is the maximal lift through `x₀` at time `t₀`
(`TauCeti.eqOn_maximalHorizontalLift_maximalHorizontalLift`). -/
theorem maximalHorizontalLiftInterval_maximalHorizontalLift {t₁ : ℝ}
    (h₁ : t₁ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀) :
    maximalHorizontalLiftInterval f D γ T t₁ (maximalHorizontalLift f D γ T t₀ x₀ t₁) =
      maximalHorizontalLiftInterval f D γ T t₀ x₀ := by
  have hsub := maximalHorizontalLiftInterval_subset_maximalHorizontalLift hD hf hγ h₁
  refine hsub.antisymm' ?_
  have h₀ := self_mem_maximalHorizontalLiftInterval_of_nonempty ⟨t₁, h₁⟩
  have hx := eqOn_maximalHorizontalLift_maximalHorizontalLift hD hf hγ h₁ h₀
  rw [maximalHorizontalLift_self] at hx
  simpa only [hx] using
    maximalHorizontalLiftInterval_subset_maximalHorizontalLift hD hf hγ (hsub h₀)

/-! ### Compact extension -/

variable [CompleteSpace E] [T2Space B] (hT : IsOpen T)
include hT

/-- **A horizontal lift extends past a finite endpoint at which it accumulates.** For a `C¹`
Ehresmann connection on a `C²` map from a Hausdorff manifold without boundary modelled on a
complete space, to a Hausdorff manifold, let `c` be a horizontal lift of a `C¹` path `γ` on
`Ioo a b`, with `a < b` and `b` in the open set `T` on which `γ` is given. If `c` accumulates at a
point `x` as `t → b⁻`, then `c` extends to a horizontal lift of `γ` on a strictly longer interval
`Ioo a b'`. -/
theorem exists_gt_isHorizontalLiftOn_of_mapClusterPt (hc : IsHorizontalLiftOn f D γ c (Ioo a b))
    (hab : a < b) (hb : b ∈ T) {x : P} (hx : MapClusterPt x (𝓝[<] b) c) :
    ∃ b' > b, ∃ c' : ℝ → P, IsHorizontalLiftOn f D γ c' (Ioo a b') ∧ EqOn c' c (Ioo a b) := by
  have hmem : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  -- The cluster point lies over `γ b`: `f ∘ c = γ` on `Ioo a b`, and `γ` is continuous at `b`.
  have hfx : f x = γ b := by
    have hcl : MapClusterPt (f x) (𝓝[<] b) γ :=
      MapClusterPt.congrFun (eventually_of_mem hmem fun _ ht ↦ hc.apply_eq ht)
        (hx.continuousAt_comp (hD.mdifferentiable x).continuousAt)
    have hγb : Tendsto γ (𝓝[<] b) (𝓝 (γ b)) :=
      ((hγ.continuousOn.continuousAt (hT.mem_nhds hb))).tendsto.mono_left nhdsWithin_le_nhds
    exact hγb.mapClusterPt_iff_eq.1 hcl
  -- Lifts through all points near `x` at all times near `b` live on `Ioo (b - τ) (b + τ)`.
  obtain ⟨τ, hτ, hτT, N, hN, hloc⟩ := hD.exists_forall_exists_isHorizontalLiftOn hf.contMDiffAt
    BoundarylessManifold.isInteriorPoint hγ hT hb hfx
  -- A time `t₁ ∈ (b - τ, b)` after `a` at which `c` is in `N`.
  obtain ⟨t₁, ht₁N, ht₁⟩ := ((mapClusterPt_iff_frequently.1 hx N hN).and_eventually
    (Ioo_mem_nhdsLT (max_lt hab (by linarith : b - τ < b)))).exists
  have ht₁τ : t₁ ∈ Ioo (b - τ) (b + τ) :=
    ⟨(le_max_right _ _).trans_lt ht₁.1, by linarith [ht₁.2]⟩
  have ht₁ab : t₁ ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt ht₁.1, ht₁.2⟩
  obtain ⟨c₂, hc₂₁, hc₂⟩ := hloc t₁ ht₁τ (c t₁) ht₁N (hc.apply_eq ht₁ab)
  -- The two lifts agree on the overlap `Ioo a b ∩ Ioo (b - τ) (b + τ)`, an interval.
  have hinter : Ioo a b ∩ Ioo (b - τ) (b + τ) = Ioo (max a (b - τ)) b := by
    rw [Ioo_inter_Ioo, min_eq_left (by linarith)]
  have heq : EqOn c c₂ (Ioo a b ∩ Ioo (b - τ) (b + τ)) := by
    rw [hinter]
    exact hD.eqOn_of_isHorizontalLiftOn (fun _ _ ↦ hf.contMDiffAt)
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (hγ.mono ((Ioo_subset_Ioo (le_max_right _ _) (by linarith)).trans hτT)) isOpen_Ioo
      isPreconnected_Ioo (hc.mono (Ioo_subset_Ioo (le_max_left _ _) le_rfl))
      (hc₂.mono (Ioo_subset_Ioo (le_max_right _ _) (by linarith))) ht₁ hc₂₁.symm
  classical
  exact ⟨b + τ, by linarith, (Ioo a b).piecewise c c₂,
    (hc.piecewise hc₂ isOpen_Ioo isOpen_Ioo heq).mono
      (Ioo_subset_Ioo_union_Ioo le_rfl (by linarith) le_rfl),
    fun t ht ↦ piecewise_eq_of_mem _ _ _ ht⟩

/-- **A horizontal lift extends past a finite starting time at which it accumulates.** Under the
hypotheses of `TauCeti.exists_gt_isHorizontalLiftOn_of_mapClusterPt`, if a horizontal lift `c` of
`γ` on `Ioo a b`, with `a < b` and `a ∈ T`, accumulates at a point `x` as `t → a⁺`, then `c`
extends to a horizontal lift of `γ` on a strictly longer interval `Ioo a' b`. -/
theorem exists_lt_isHorizontalLiftOn_of_mapClusterPt (hc : IsHorizontalLiftOn f D γ c (Ioo a b))
    (hab : a < b) (ha : a ∈ T) {x : P} (hx : MapClusterPt x (𝓝[>] a) c) :
    ∃ a' < a, ∃ c' : ℝ → P, IsHorizontalLiftOn f D γ c' (Ioo a' b) ∧ EqOn c' c (Ioo a b) := by
  -- Reverse time and extend past the finite right endpoint `-a`.
  obtain ⟨b', hb', c', hc', heq⟩ := exists_gt_isHorizontalLiftOn_of_mapClusterPt hD hf
    hγ.comp_neg hT.neg hc.comp_neg_Ioo (neg_lt_neg hab) (by simpa using ha) hx.comp_neg_nhdsGT
  refine ⟨-b', by linarith, fun t ↦ c' (-t), ?_, fun t ht ↦ ?_⟩
  · simpa only [neg_neg, neg_Ioo] using hc'.comp_neg
  · simpa using heq (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Compact containment forces extension at a finite right endpoint.** Under the hypotheses of
`TauCeti.exists_gt_isHorizontalLiftOn_of_mapClusterPt`, a horizontal lift of `γ` on `Ioo a b`
which returns to a compact subset `K` of `P` at times arbitrarily close to `b` extends to a
horizontal lift of `γ` on a strictly longer interval `Ioo a b'`. -/
theorem exists_gt_isHorizontalLiftOn_of_frequently_mem (hc : IsHorizontalLiftOn f D γ c (Ioo a b))
    (hab : a < b) (hb : b ∈ T) {K : Set P} (hK : IsCompact K) (hcK : ∃ᶠ t in 𝓝[<] b, c t ∈ K) :
    ∃ b' > b, ∃ c' : ℝ → P, IsHorizontalLiftOn f D γ c' (Ioo a b') ∧ EqOn c' c (Ioo a b) :=
  let ⟨_, _, hx⟩ := hK.exists_mapClusterPt_of_frequently hcK
  exists_gt_isHorizontalLiftOn_of_mapClusterPt hD hf hγ hT hc hab hb hx

/-- **Compact containment forces extension at a finite left endpoint.** Under the hypotheses of
`TauCeti.exists_gt_isHorizontalLiftOn_of_mapClusterPt`, a horizontal lift of `γ` on `Ioo a b`,
with `a ∈ T`, which returns to a compact subset `K` of `P` at times arbitrarily close to `a`
extends to a horizontal lift of `γ` on a strictly longer interval `Ioo a' b`. -/
theorem exists_lt_isHorizontalLiftOn_of_frequently_mem (hc : IsHorizontalLiftOn f D γ c (Ioo a b))
    (hab : a < b) (ha : a ∈ T) {K : Set P} (hK : IsCompact K) (hcK : ∃ᶠ t in 𝓝[>] a, c t ∈ K) :
    ∃ a' < a, ∃ c' : ℝ → P, IsHorizontalLiftOn f D γ c' (Ioo a' b) ∧ EqOn c' c (Ioo a b) :=
  let ⟨_, _, hx⟩ := hK.exists_mapClusterPt_of_frequently hcK
  exists_lt_isHorizontalLiftOn_of_mapClusterPt hD hf hγ hT hc hab ha hx

/-- **The maximal horizontal lift has no cluster point at a finite right endpoint in `T`.** If the
maximal interval has least upper bound `b ∈ T`, then as `t → b⁻` the maximal horizontal lift does
not accumulate at any point of `P`. -/
theorem not_mapClusterPt_nhdsLT_maximalHorizontalLift
    (hb : IsLUB (maximalHorizontalLiftInterval f D γ T t₀ x₀) b) (hbT : b ∈ T) (x : P) :
    ¬ MapClusterPt x (𝓝[<] b) (maximalHorizontalLift f D γ T t₀ x₀) := by
  intro hcl
  obtain ⟨a, ha, hb₀, hsub⟩ := exists_Ioo_subset_maximalHorizontalLiftInterval_of_isLUB hb
  obtain ⟨b', hbb', c', hc', heq⟩ := exists_gt_isHorizontalLiftOn_of_mapClusterPt hD hf hγ hT
    ((isHorizontalLiftOn_maximalHorizontalLift hD hf hγ).mono hsub) (ha.trans hb₀) hbT hcl
  -- Shrink the extension so that its interval stays in `T`.
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hT b hbT
  rw [Real.ball_eq_Ioo] at hball
  set b'' := min b' (b + δ)
  have hbb'' : b < b'' := lt_min hbb' (by linarith)
  have hT'' : Ioo a b'' ⊆ T :=
    (Ioo_subset_Ioo_union_Ioo le_rfl (by linarith) (min_le_right _ _)).trans
      (union_subset (hsub.trans maximalHorizontalLiftInterval_subset) hball)
  have hx : c' t₀ = x₀ := by
    rw [heq ⟨ha, hb₀⟩, maximalHorizontalLift_self]
  have hmid : (b + b'') / 2 ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀ :=
    Ioo_subset_maximalHorizontalLiftInterval hT''
      (hc'.mono (Ioo_subset_Ioo le_rfl (min_le_left _ _))) ⟨ha, hb₀.trans hbb''⟩ hx
      ⟨by linarith, by linarith⟩
  linarith [hb.1 hmid]

/-- **The escape lemma at a finite right endpoint.** If the maximal interval has least upper
bound `b ∈ T`, the maximal horizontal lift eventually leaves every compact subset of `P` as
`t → b⁻`. -/
theorem eventually_notMem_nhdsLT_maximalHorizontalLift
    (hb : IsLUB (maximalHorizontalLiftInterval f D γ T t₀ x₀) b) (hbT : b ∈ T) {K : Set P}
    (hK : IsCompact K) : ∀ᶠ t in 𝓝[<] b, maximalHorizontalLift f D γ T t₀ x₀ t ∉ K := by
  refine not_frequently.1 fun h ↦ ?_
  obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt_of_frequently h
  exact not_mapClusterPt_nhdsLT_maximalHorizontalLift hD hf hγ hT hb hbT x hx

/-- **The maximal horizontal lift has no cluster point at a finite left endpoint in `T`.** If the
maximal interval has greatest lower bound `a ∈ T`, then as `t → a⁺` the maximal horizontal lift
does not accumulate at any point of `P`. -/
theorem not_mapClusterPt_nhdsGT_maximalHorizontalLift
    (ha : IsGLB (maximalHorizontalLiftInterval f D γ T t₀ x₀) a) (haT : a ∈ T) (x : P) :
    ¬ MapClusterPt x (𝓝[>] a) (maximalHorizontalLift f D γ T t₀ x₀) := by
  -- Reverse time and apply the result at the finite right endpoint `-a`.
  intro hcl
  rw [← isLUB_neg', neg_maximalHorizontalLiftInterval] at ha
  refine not_mapClusterPt_nhdsLT_maximalHorizontalLift hD hf hγ.comp_neg hT.neg ha
    (by simpa using haT) x ?_
  simpa only [maximalHorizontalLift_neg hD hf hγ] using hcl.comp_neg_nhdsGT

/-- **The escape lemma at a finite left endpoint.** If the maximal interval has greatest lower
bound `a ∈ T`, the maximal horizontal lift eventually leaves every compact subset of `P` as
`t → a⁺`. -/
theorem eventually_notMem_nhdsGT_maximalHorizontalLift
    (ha : IsGLB (maximalHorizontalLiftInterval f D γ T t₀ x₀) a) (haT : a ∈ T) {K : Set P}
    (hK : IsCompact K) : ∀ᶠ t in 𝓝[>] a, maximalHorizontalLift f D γ T t₀ x₀ t ∉ K := by
  refine not_frequently.1 fun h ↦ ?_
  obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt_of_frequently h
  exact not_mapClusterPt_nhdsGT_maximalHorizontalLift hD hf hγ hT ha haT x hx

/-- **Compact containment forces existence at a finite time.** Let `t₀` lie in the maximal
interval, and let `t₀ ≤ b` with `[t₀, b] ⊆ T`. If, at the times of `[t₀, b)` where it is defined,
the maximal horizontal lift lies in one compact subset `K` of `P`, then it is defined at `b`. -/
theorem mem_maximalHorizontalLiftInterval_of_isCompact_of_mapsTo_Ico
    (h₀ : t₀ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀) (hb : t₀ ≤ b) (hbT : Icc t₀ b ⊆ T)
    {K : Set P} (hK : IsCompact K)
    (hmaps : MapsTo (maximalHorizontalLift f D γ T t₀ x₀)
      (maximalHorizontalLiftInterval f D γ T t₀ x₀ ∩ Ico t₀ b) K) :
    b ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀ := by
  by_contra hbJ
  -- The maximal interval lies below `b`, so it has a least upper bound `b' ≤ b`, lying in `T`.
  have hub : b ∈ upperBounds (maximalHorizontalLiftInterval f D γ T t₀ x₀) :=
    fun u hu ↦ le_of_not_ge fun hbu ↦
      hbJ (ordConnected_maximalHorizontalLiftInterval.out h₀ hu ⟨hb, hbu⟩)
  have hlub := isLUB_csSup ⟨t₀, h₀⟩ ⟨b, hub⟩
  have hb' : sSup (maximalHorizontalLiftInterval f D γ T t₀ x₀) ≤ b := csSup_le ⟨t₀, h₀⟩ hub
  obtain ⟨_, ha', ht₀b', hsub⟩ := exists_Ioo_subset_maximalHorizontalLiftInterval_of_isLUB hlub
  -- Before `b'` the maximal lift stays in `K`, which it must eventually leave.
  have hin : ∀ᶠ t in 𝓝[<] sSup (maximalHorizontalLiftInterval f D γ T t₀ x₀),
      maximalHorizontalLift f D γ T t₀ x₀ t ∈ K := by
    filter_upwards [Ioo_mem_nhdsLT ht₀b'] with t ht
    exact hmaps ⟨hsub ⟨ha'.trans ht.1, ht.2⟩, ht.1.le, ht.2.trans_le hb'⟩
  exact (hin.and (eventually_notMem_nhdsLT_maximalHorizontalLift hD hf hγ hT hlub
    (hbT ⟨ht₀b'.le, hb'⟩) hK)).exists.elim fun _ h ↦ h.2 h.1

/-- **Compact containment forces existence at a finite time in the past.** Let `t₀` lie in the
maximal interval, and let `a ≤ t₀` with `[a, t₀] ⊆ T`. If, at the times of `(a, t₀]` where it is
defined, the maximal horizontal lift lies in one compact subset `K` of `P`, then it is defined at
`a`. -/
theorem mem_maximalHorizontalLiftInterval_of_isCompact_of_mapsTo_Ioc
    (h₀ : t₀ ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀) (ha : a ≤ t₀) (haT : Icc a t₀ ⊆ T)
    {K : Set P} (hK : IsCompact K)
    (hmaps : MapsTo (maximalHorizontalLift f D γ T t₀ x₀)
      (maximalHorizontalLiftInterval f D γ T t₀ x₀ ∩ Ioc a t₀) K) :
    a ∈ maximalHorizontalLiftInterval f D γ T t₀ x₀ := by
  -- Reverse time: on `[-t₀, -a)` the reversed maximal lift lies in `K`.
  rw [← Set.neg_mem_neg, neg_maximalHorizontalLiftInterval]
  refine mem_maximalHorizontalLiftInterval_of_isCompact_of_mapsTo_Ico hD hf hγ.comp_neg hT.neg
    (by rwa [← neg_maximalHorizontalLiftInterval, Set.neg_mem_neg]) (neg_le_neg ha)
    (fun t ht ↦ haT ⟨by linarith [ht.2], by linarith [ht.1]⟩) hK fun t ⟨ht, ht'⟩ ↦ ?_
  rw [← neg_maximalHorizontalLiftInterval, Set.mem_neg] at ht
  rw [← maximalHorizontalLift_neg hD hf hγ]
  exact hmaps ⟨ht, by linarith [ht'.2], by linarith [ht'.1]⟩

end TauCeti
