/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Dynamics.Ergodic.NaturalExtension.Histories

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Dynamics.PeriodicPts.Preperiodic
import TauCeti.Topology.MetricSpace.Infsep

/-!
# Global stable and unstable sets of a map

For a self-map `T` of a pseudometric space, the *stable set* `W^s(x)` of a point `x` consists of the
points `y` with `dist (T^[n] y) (T^[n] x) → 0`. For a real `c`, the set `W^s_{<c}(x)` consists of
the points `y` with `limsup (1/n) log (dist (T^[n] y) (T^[n] x)) < c`, where `log 0 = -∞`. For
`c ≤ 0` it is contained in `W^s(x)`, and `W^s_{<0}(x)` is the *exponential stable set*. The stable
set of a set `Λ` consists of the points `y` with `Metric.infDist (T^[n] y) Λ → 0`. No hyperbolicity
is assumed, and `T` need not be invertible.

The unstable set of a map that is not invertible depends on a choice of a past. A *backward orbit*
of `x` is a sequence `p` with `p 0 = x` and `T (p (n + 1)) = p n`; the unstable set of `p` consists
of the points having a backward orbit asymptotic to `p`. For a homeomorphism `f`, every point has
one backward orbit, and the unstable set `f.unstableSet x` is the stable set of `x` for `f⁻¹`.

## Main definitions

* `TauCeti.stableSet T x`: the stable set of `x`.
* `TauCeti.stableSetRateLT T c x`: the points whose distance to the orbit of `x` has an exponential
  growth rate below `c`.
* `TauCeti.stableSetOfSet T Λ`: the stable set of a set `Λ`.
* `TauCeti.unstableSetOfBackwardOrbit T p`, `TauCeti.localUnstableSetOfBackwardOrbit T p ε`: the
  points having a backward orbit asymptotic to `p`, respectively `ε`-close to `p`.
* `Homeomorph.unstableSet f x`: the unstable set of `x` for a homeomorphism `f`.

## Main results

* `TauCeti.mem_stableSetRateLT_iff_exists`: `y ∈ W^s_{<c}(x)` exactly when
  `dist (T^[n] y) (T^[n] x) ≤ C * ρ ^ n` for some `C > 0` and `0 < ρ < exp c`.
* `TauCeti.equivalence_mem_stableSet`, `TauCeti.equivalence_mem_stableSetRateLT`: lying in the same
  stable set is an equivalence relation, so two stable sets are equal or disjoint.
* `TauCeti.preimage_stableSet`, `TauCeti.preimage_stableSetRateLT`: `T⁻¹(W^s(T x)) = W^s(x)`;
  `TauCeti.image_stableSet` is the image form for a surjective map. Similarly
  `TauCeti.preimage_stableSetOfSet`: `T⁻¹(W^s(Λ)) = W^s(Λ)`.
* `TauCeti.stableSetOfSet_eq_biUnion`: the stable set of a nonempty finite set `Λ` with
  `T '' Λ ⊆ Λ`, such as a periodic orbit, with `T` continuous at the points of `Λ`, is the union of
  the stable sets of the points of `Λ`. They are pairwise disjoint if `T` is
  injective on the set (`TauCeti.pairwiseDisjoint_stableSet`).
* `Homeomorph.unstableSetOfBackwardOrbit_eq`: for a homeomorphism, the unstable set of the backward
  orbit of `x` is `f.unstableSet x`.
-/

public section

open Asymptotics Filter Function Set ExpGrowth
open scoped Topology ENNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- The (global) stable set `W^s(x)` of a map `T`: the points `y` whose forward orbit is asymptotic
to that of `x`, `dist (T^[n] y) (T^[n] x) → 0`. -/
def stableSet (T : X → X) (x : X) : Set X :=
  {y | Tendsto (fun n : ℕ ↦ dist (T^[n] y) (T^[n] x)) atTop (𝓝 0)}

/-- The set `W^s_{<c}(x)` of the points `y` for which the distance of the forward orbits of `y` and
`x` has an exponential growth rate below `c`:
`limsup (1/n) log (dist (T^[n] y) (T^[n] x)) < c`, where `log 0 = -∞`. For `c = 0` it is the
exponential stable set of `x`. -/
def stableSetRateLT (T : X → X) (c : ℝ) (x : X) : Set X :=
  {y | expGrowthSup (fun n : ℕ ↦ edist (T^[n] y) (T^[n] x)) < c}

/-- The stable set `W^s(Λ)` of a set `Λ`: the points `y` whose forward orbit converges to `Λ`,
`Metric.infDist (T^[n] y) Λ → 0`. It is meant for a nonempty `Λ` with `T '' Λ ⊆ Λ`. -/
def stableSetOfSet (T : X → X) (Λ : Set X) : Set X :=
  {y | Tendsto (fun n : ℕ ↦ Metric.infDist (T^[n] y) Λ) atTop (𝓝 0)}

variable {T : X → X} {x y z : X} {c c' : ℝ} {Λ : Set X}

theorem mem_stableSet_iff :
    y ∈ stableSet T x ↔ Tendsto (fun n : ℕ ↦ dist (T^[n] y) (T^[n] x)) atTop (𝓝 0) := Iff.rfl

theorem mem_stableSetRateLT_iff :
    y ∈ stableSetRateLT T c x ↔
      expGrowthSup (fun n : ℕ ↦ edist (T^[n] y) (T^[n] x)) < c := Iff.rfl

theorem mem_stableSetOfSet_iff :
    y ∈ stableSetOfSet T Λ ↔ Tendsto (fun n : ℕ ↦ Metric.infDist (T^[n] y) Λ) atTop (𝓝 0) :=
  Iff.rfl

/-- A bound `C * ρ ^ n` on the distance of two orbits for all large `n` holds for all `n` after
enlarging `C`. -/
private theorem exists_forall_dist_iterate_le {ρ C : ℝ} (hρ : 0 < ρ)
    (h : ∀ᶠ n in atTop, dist (T^[n] y) (T^[n] x) ≤ C * ρ ^ n) :
    ∃ C' > 0, ∀ n, dist (T^[n] y) (T^[n] x) ≤ C' * ρ ^ n := by
  obtain ⟨C', hC', h'⟩ := bound_of_isBigO_nat_atTop (g'' := fun n ↦ ρ ^ n)
    (f := fun n ↦ dist (T^[n] y) (T^[n] x)) (.of_bound C (h.mono fun n hn ↦ by
      rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (by positivity)]))
  refine ⟨C', hC', fun n ↦ ?_⟩
  have := h' (pow_ne_zero n hρ.ne')
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (by positivity)] at this

/-- A point lies in `W^s_{<c}(x)` exactly when the distance of its iterates to those of `x` is at
most `C * ρ ^ n` for some `C > 0` and some `ρ` with `0 < ρ < exp c`. -/
theorem mem_stableSetRateLT_iff_exists :
    y ∈ stableSetRateLT T c x ↔
      ∃ ρ ∈ Ioo 0 (Real.exp c), ∃ C > 0, ∀ n : ℕ, dist (T^[n] y) (T^[n] x) ≤ C * ρ ^ n := by
  rw [mem_stableSetRateLT_iff]
  constructor
  · intro h
    obtain ⟨a, hua, hac⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨Real.exp a, ⟨Real.exp_pos a, Real.exp_lt_exp.2 (EReal.coe_lt_coe_iff.1 hac)⟩, ?_⟩
    refine exists_forall_dist_iterate_le (C := 1) (Real.exp_pos a) ?_
    filter_upwards [eventually_le_exp hua] with n hn
    have hexp : EReal.exp ((a : EReal) * n) = ENNReal.ofReal (Real.exp a ^ n) := by
      rw [← Real.exp_natCast_mul, mul_comm (n : ℝ) a]
      exact_mod_cast EReal.exp_coe (a * n)
    rw [hexp, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
    rwa [one_mul]
  · rintro ⟨ρ, ⟨hρ₀, hρ⟩, C, hC, h⟩
    calc expGrowthSup (fun n : ℕ ↦ edist (T^[n] y) (T^[n] x))
        ≤ expGrowthSup fun n : ℕ ↦ ENNReal.ofReal ρ ^ n := by
          refine expGrowthSup_le_of_eventually_le (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top
            (.of_forall fun n ↦ ?_)
          rw [edist_dist, ← ENNReal.ofReal_pow hρ₀.le, ← ENNReal.ofReal_mul hC.le]
          exact ENNReal.ofReal_le_ofReal (h n)
      _ = Real.log ρ := by rw [expGrowthSup_pow, ENNReal.log_ofReal_of_pos hρ₀]
      _ < c := EReal.coe_lt_coe_iff.2 ((Real.log_lt_iff_lt_exp hρ₀).2 hρ)

/-- The sets `W^s_{<c}(x)` increase with the rate `c`. -/
theorem stableSetRateLT_mono (h : c ≤ c') : stableSetRateLT T c x ⊆ stableSetRateLT T c' x :=
  fun _ hy ↦ lt_of_lt_of_le hy (EReal.coe_le_coe_iff.2 h)

/-- For `c ≤ 0` the points of `W^s_{<c}(x)` lie in the stable set of `x`. -/
theorem stableSetRateLT_subset_stableSet (hc : c ≤ 0) : stableSetRateLT T c x ⊆ stableSet T x := by
  intro y hy
  obtain ⟨ρ, ⟨hρ₀, hρ⟩, C, -, h⟩ := mem_stableSetRateLT_iff_exists.1 hy
  refine squeeze_zero (fun _ ↦ dist_nonneg) h ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le
    (hρ.trans_le (Real.exp_le_one_iff.2 hc))).const_mul C

/-! ### Stable sets are the classes of an equivalence relation -/

@[simp]
theorem mem_stableSet_self : x ∈ stableSet T x := by
  simp [mem_stableSet_iff]

theorem mem_stableSet_comm : y ∈ stableSet T x ↔ x ∈ stableSet T y := by
  simp only [mem_stableSet_iff, dist_comm]

/-- Lying in the stable set of a point is a transitive relation. -/
theorem mem_stableSet_trans (hzy : z ∈ stableSet T y) (hyx : y ∈ stableSet T x) :
    z ∈ stableSet T x :=
  squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ dist_triangle _ _ _)
    (by simpa using Tendsto.add hzy hyx)

/-- The relation `y ∈ W^s(x)` is an equivalence relation. -/
theorem equivalence_mem_stableSet (T : X → X) : Equivalence fun y x ↦ y ∈ stableSet T x where
  refl _ := mem_stableSet_self
  symm := mem_stableSet_comm.1
  trans := mem_stableSet_trans

/-- The stable set of a point of `W^s(x)` is `W^s(x)`. -/
theorem stableSet_eq_of_mem (h : y ∈ stableSet T x) : stableSet T y = stableSet T x :=
  Subset.antisymm (fun _ hz ↦ mem_stableSet_trans hz h)
    fun _ hz ↦ mem_stableSet_trans hz (mem_stableSet_comm.1 h)

/-- Two stable sets are equal or disjoint. -/
theorem stableSet_eq_or_disjoint (T : X → X) (x y : X) :
    stableSet T x = stableSet T y ∨ Disjoint (stableSet T x) (stableSet T y) :=
  or_iff_not_imp_right.2 fun h ↦ by
    obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
    exact (stableSet_eq_of_mem hzx).symm.trans (stableSet_eq_of_mem hzy)

@[simp]
theorem mem_stableSetRateLT_self : x ∈ stableSetRateLT T c x := by
  simp only [mem_stableSetRateLT_iff, edist_self, ← Pi.zero_def, expGrowthSup_zero]
  exact EReal.bot_lt_coe c

theorem mem_stableSetRateLT_comm : y ∈ stableSetRateLT T c x ↔ x ∈ stableSetRateLT T c y := by
  simp only [mem_stableSetRateLT_iff, edist_comm]

/-- Lying in the set `W^s_{<c}` of a point is a transitive relation. -/
theorem mem_stableSetRateLT_trans (hzy : z ∈ stableSetRateLT T c y)
    (hyx : y ∈ stableSetRateLT T c x) : z ∈ stableSetRateLT T c x := by
  refine lt_of_le_of_lt (expGrowthSup_monotone fun n ↦ edist_triangle _ (T^[n] y) _) ?_
  exact (expGrowthSup_add (u := fun n : ℕ ↦ edist (T^[n] z) (T^[n] y))).trans_lt (max_lt hzy hyx)

/-- The relation `y ∈ W^s_{<c}(x)` is an equivalence relation. -/
theorem equivalence_mem_stableSetRateLT (T : X → X) (c : ℝ) :
    Equivalence fun y x ↦ y ∈ stableSetRateLT T c x where
  refl _ := mem_stableSetRateLT_self
  symm := mem_stableSetRateLT_comm.1
  trans := mem_stableSetRateLT_trans

/-- The set `W^s_{<c}` of a point of `W^s_{<c}(x)` is `W^s_{<c}(x)`. -/
theorem stableSetRateLT_eq_of_mem (h : y ∈ stableSetRateLT T c x) :
    stableSetRateLT T c y = stableSetRateLT T c x :=
  Subset.antisymm (fun _ hz ↦ mem_stableSetRateLT_trans hz h)
    fun _ hz ↦ mem_stableSetRateLT_trans hz (mem_stableSetRateLT_comm.1 h)

/-- For a given rate `c`, two sets `W^s_{<c}` are equal or disjoint. -/
theorem stableSetRateLT_eq_or_disjoint (T : X → X) (c : ℝ) (x y : X) :
    stableSetRateLT T c x = stableSetRateLT T c y ∨
      Disjoint (stableSetRateLT T c x) (stableSetRateLT T c y) :=
  or_iff_not_imp_right.2 fun h ↦ by
    obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
    exact (stableSetRateLT_eq_of_mem hzx).symm.trans (stableSetRateLT_eq_of_mem hzy)

/-! ### Invariance -/

/-- The point `T y` lies in the stable set of `T x` exactly when `y` lies in that of `x`. -/
@[simp]
theorem apply_mem_stableSet_iff : T y ∈ stableSet T (T x) ↔ y ∈ stableSet T x := by
  simp only [mem_stableSet_iff, ← iterate_succ_apply]
  exact tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ dist (T^[n] y) (T^[n] x)) 1

/-- The point `T y` lies in `W^s_{<c}(T x)` exactly when `y` lies in `W^s_{<c}(x)`. -/
@[simp]
theorem apply_mem_stableSetRateLT_iff :
    T y ∈ stableSetRateLT T c (T x) ↔ y ∈ stableSetRateLT T c x := by
  simp only [mem_stableSetRateLT_iff_exists, ← iterate_succ_apply]
  refine exists_congr fun ρ ↦ and_congr_right fun hρ ↦ ⟨fun ⟨C, hC, h⟩ ↦ ?_, fun ⟨C, hC, h⟩ ↦ ?_⟩
  · refine exists_forall_dist_iterate_le (C := C / ρ) hρ.1 (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine (h n).trans_eq ?_
    have := hρ.1.ne'
    rw [pow_succ]
    field_simp
  · refine ⟨C * ρ, mul_pos hC hρ.1, fun n ↦ (h (n + 1)).trans_eq ?_⟩
    ring

/-- The preimage of the stable set of `T x` is the stable set of `x`. -/
@[simp]
theorem preimage_stableSet : T ⁻¹' stableSet T (T x) = stableSet T x :=
  ext fun _ ↦ apply_mem_stableSet_iff

/-- The map carries the stable set of `x` into the stable set of `T x`. -/
theorem mapsTo_stableSet : MapsTo T (stableSet T x) (stableSet T (T x)) :=
  fun _ ↦ apply_mem_stableSet_iff.2

/-- The preimage of `W^s_{<c}(T x)` is `W^s_{<c}(x)`. -/
@[simp]
theorem preimage_stableSetRateLT : T ⁻¹' stableSetRateLT T c (T x) = stableSetRateLT T c x :=
  ext fun _ ↦ apply_mem_stableSetRateLT_iff

/-- The map carries `W^s_{<c}(x)` into `W^s_{<c}(T x)`. -/
theorem mapsTo_stableSetRateLT : MapsTo T (stableSetRateLT T c x) (stableSetRateLT T c (T x)) :=
  fun _ ↦ apply_mem_stableSetRateLT_iff.2

/-- After any number of steps: `T^[n] y ∈ W^s(T^[n] x)` exactly when `y ∈ W^s(x)`. -/
@[simp]
theorem iterate_mem_stableSet_iff (n : ℕ) :
    T^[n] y ∈ stableSet T (T^[n] x) ↔ y ∈ stableSet T x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', apply_mem_stableSet_iff, ih]

/-- After any number of steps: `T^[n] y ∈ W^s_{<c}(T^[n] x)` exactly when `y ∈ W^s_{<c}(x)`. -/
@[simp]
theorem iterate_mem_stableSetRateLT_iff (n : ℕ) :
    T^[n] y ∈ stableSetRateLT T c (T^[n] x) ↔ y ∈ stableSetRateLT T c x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', apply_mem_stableSetRateLT_iff, ih]

/-- A surjective map carries the stable set of `x` onto the stable set of `T x`. -/
theorem image_stableSet (hT : Surjective T) : T '' stableSet T x = stableSet T (T x) := by
  rw [← preimage_stableSet, image_preimage_eq _ hT]

/-- A surjective map carries `W^s_{<c}(x)` onto `W^s_{<c}(T x)`. -/
theorem image_stableSetRateLT (hT : Surjective T) :
    T '' stableSetRateLT T c x = stableSetRateLT T c (T x) := by
  rw [← preimage_stableSetRateLT, image_preimage_eq _ hT]

/-! ### The stable set of an invariant set -/

/-- The stable set of a point of an invariant set `Λ` lies in the stable set of `Λ`. -/
theorem stableSet_subset_stableSetOfSet (hΛ : MapsTo T Λ Λ) (hx : x ∈ Λ) :
    stableSet T x ⊆ stableSetOfSet T Λ := fun _ hy ↦
  squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun n ↦ Metric.infDist_le_dist_of_mem (hΛ.iterate n hx)) hy

/-- The point `T y` lies in the stable set of `Λ` exactly when `y` does. -/
@[simp]
theorem apply_mem_stableSetOfSet_iff : T y ∈ stableSetOfSet T Λ ↔ y ∈ stableSetOfSet T Λ := by
  simp only [mem_stableSetOfSet_iff, ← iterate_succ_apply]
  exact tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ Metric.infDist (T^[n] y) Λ) 1

/-- After any number of steps: `T^[n] y ∈ W^s(Λ)` exactly when `y ∈ W^s(Λ)`. -/
@[simp]
theorem iterate_mem_stableSetOfSet_iff (n : ℕ) :
    T^[n] y ∈ stableSetOfSet T Λ ↔ y ∈ stableSetOfSet T Λ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', apply_mem_stableSetOfSet_iff, ih]

/-- The preimage of the stable set of `Λ` is the stable set of `Λ`. -/
@[simp]
theorem preimage_stableSetOfSet : T ⁻¹' stableSetOfSet T Λ = stableSetOfSet T Λ :=
  ext fun _ ↦ by rw [mem_preimage, apply_mem_stableSetOfSet_iff]

/-- The map carries the stable set of `Λ` into itself. -/
theorem mapsTo_stableSetOfSet : MapsTo T (stableSetOfSet T Λ) (stableSetOfSet T Λ) :=
  fun _ ↦ apply_mem_stableSetOfSet_iff.2

/-! ### Unstable sets of backward orbits -/

/-- The unstable set of a backward orbit `p` of a map `T`: the points `y` having a backward orbit
`q` with `dist (q n) (p n) → 0`. -/
def unstableSetOfBackwardOrbit (T : X → X) (p : ℕ → X) : Set X :=
  {y | ∃ q ∈ naturalExtensionHistories T, q 0 = y ∧ Tendsto (fun n ↦ dist (q n) (p n)) atTop (𝓝 0)}

/-- The local unstable set of radius `ε` of a backward orbit `p` of a map `T`: the points `y` having
a backward orbit `q` with `dist (q n) (p n) ≤ ε` for every `n`. -/
def localUnstableSetOfBackwardOrbit (T : X → X) (p : ℕ → X) (ε : ℝ) : Set X :=
  {y | ∃ q ∈ naturalExtensionHistories T, q 0 = y ∧ ∀ n, dist (q n) (p n) ≤ ε}

theorem mem_unstableSetOfBackwardOrbit_iff {p : ℕ → X} :
    y ∈ unstableSetOfBackwardOrbit T p ↔
      ∃ q ∈ naturalExtensionHistories T, q 0 = y ∧ Tendsto (fun n ↦ dist (q n) (p n)) atTop (𝓝 0) :=
  Iff.rfl

theorem mem_localUnstableSetOfBackwardOrbit_iff {p : ℕ → X} {ε : ℝ} :
    y ∈ localUnstableSetOfBackwardOrbit T p ε ↔
      ∃ q ∈ naturalExtensionHistories T, q 0 = y ∧ ∀ n, dist (q n) (p n) ≤ ε :=
  Iff.rfl

/-- The starting point of a backward orbit lies in its unstable set. -/
theorem mem_unstableSetOfBackwardOrbit_self {p : ℕ → X} (hp : p ∈ naturalExtensionHistories T) :
    p 0 ∈ unstableSetOfBackwardOrbit T p :=
  ⟨p, hp, rfl, by simp⟩

/-- For `0 ≤ ε`, the starting point of a backward orbit lies in its local unstable set of radius
`ε`. -/
theorem mem_localUnstableSetOfBackwardOrbit_self {p : ℕ → X} {ε : ℝ}
    (hp : p ∈ naturalExtensionHistories T) (hε : 0 ≤ ε) :
    p 0 ∈ localUnstableSetOfBackwardOrbit T p ε :=
  ⟨p, hp, rfl, fun n ↦ by simpa using hε⟩

/-- The local unstable sets of a backward orbit increase with the radius. -/
theorem localUnstableSetOfBackwardOrbit_mono {p : ℕ → X} {ε ε' : ℝ} (h : ε ≤ ε') :
    localUnstableSetOfBackwardOrbit T p ε ⊆ localUnstableSetOfBackwardOrbit T p ε' :=
  fun _ ⟨q, hq, hq0, hqp⟩ ↦ ⟨q, hq, hq0, fun n ↦ (hqp n).trans h⟩

end TauCeti

namespace TauCeti

variable {X : Type*} [MetricSpace X] {T : X → X} {Λ : Set X}

/-- Distinct points of a finite set `Λ` with `T '' Λ ⊆ Λ` on which `T` is injective, such as a
periodic orbit, have disjoint stable sets. -/
theorem pairwiseDisjoint_stableSet (hfin : Λ.Finite) (hΛ : MapsTo T Λ Λ) (hinj : InjOn T Λ) :
    Λ.PairwiseDisjoint (stableSet T) := by
  intro p hp q hq hpq
  refine disjoint_left.2 fun y hyp hyq ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ dist (T^[n] p) (T^[n] q)) atTop (𝓝 0) :=
    mem_stableSet_trans (mem_stableSet_comm.1 hyp) hyq
  obtain ⟨m, hm, hsep⟩ := hfin.exists_pos_forall_eq_of_dist_lt (injOn_id Λ)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hm).exists
  exact (hinj.iterate hΛ n).ne hp hq hpq (hsep _ (hΛ.iterate n hp) _ (hΛ.iterate n hq) hn)

/-- **The stable set of a finite invariant set.** If `Λ` is a nonempty finite set with
`T '' Λ ⊆ Λ`, such as a periodic orbit, and `T` is continuous at the points of `Λ`, then every
orbit converging to `Λ` is asymptotic to the orbit of a point of `Λ`: the stable set of `Λ` is the
union of the stable sets of its points. The union is disjoint if `T` is injective on `Λ`, by
`TauCeti.pairwiseDisjoint_stableSet`. -/
theorem stableSetOfSet_eq_biUnion (hfin : Λ.Finite) (hne : Λ.Nonempty) (hΛ : MapsTo T Λ Λ)
    (hT : ∀ q ∈ Λ, ContinuousAt T q) : stableSetOfSet T Λ = ⋃ p ∈ Λ, stableSet T p := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (iUnion₂_subset fun p hp ↦ stableSet_subset_stableSetOfSet hΛ hp)
  -- `m` separates the points of `Λ`, and `T` moves points `δ`-close to `Λ` by less than `m / 3`
  obtain ⟨m, hm, hsep⟩ := hfin.exists_pos_forall_eq_of_dist_lt (injOn_id Λ)
  have hδ : ∃ δ > 0, ∀ q ∈ Λ, ∀ z, dist z q < δ → dist (T z) (T q) < m / 3 := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Λ, ∀ z, dist z q < δ → dist (T z) (T q) < m / 3 := by
      refine (eventually_all_finite hfin).2 fun q hq ↦ ?_
      obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hT q hq) (m / 3) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ] with η hη z hz using h (hz.trans hη.2)
    exact (h.and self_mem_nhdsWithin).exists.imp fun δ hδ ↦ ⟨hδ.2, hδ.1⟩
  obtain ⟨δ, hδ, hTδ⟩ := hδ
  -- the point `q n` of `Λ` nearest to `T^[n] y`; for large `n`, `T (q n) = q (n + 1)`
  choose q hq hqd using fun n : ℕ ↦ hfin.isCompact.exists_infDist_eq_dist hne (T^[n] y)
  have hlim : Tendsto (fun n : ℕ ↦ dist (T^[n] y) (q n)) atTop (𝓝 0) := by
    simpa only [← hqd] using mem_stableSetOfSet_iff.1 hy
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (lt_min hδ (show 0 < m / 3 by positivity)))
  have hstep (n : ℕ) (hn : N ≤ n) : T (q n) = q (n + 1) := by
    refine hsep _ (hΛ (hq n)) _ (hq (n + 1)) ?_
    have h₁ := hTδ _ (hq n) _ ((hN n hn).trans_le (min_le_left _ _))
    have h₂ := (hN (n + 1) (hn.trans n.le_succ)).trans_le (min_le_right _ _)
    rw [iterate_succ_apply'] at h₂
    rw [id_eq, id_eq]
    linarith [dist_triangle_left (T (q n)) (q (n + 1)) (T (T^[n] y))]
  have hiter (k : ℕ) : T^[k] (q N) = q (N + k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, hstep _ (Nat.le_add_right N k), add_assoc]
  -- `T^[a] (q N)` has a period `P + 1`, so from some time on the orbit of the point
  -- `T^[N * P] (q N)` of `Λ` is `q`
  obtain ⟨a, P, hP, hper⟩ := (isPreperiodicPt_iff_finite_forwardOrbit.2
    (hfin.subset (hΛ.forwardOrbit_subset_iff.2 (hq N)))).exists_iterate_add_eq
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hP.ne'
  rw [add_comm, iterate_add_apply] at hper
  refine mem_iUnion₂.2 ⟨T^[N * P] (q N), hΛ.iterate _ (hq N),
    hlim.congr' (eventually_atTop.2 ⟨N + a, fun n hn ↦ ?_⟩)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : T^[k + (N + a)] (T^[N * P] (q N)) = q (k + (N + a)) := by
    rw [← iterate_add_apply, show k + (N + a) + N * P = k + (P + 1) * N + a by ring,
      iterate_add_apply, iterate_add_apply, iterate_mul, iterate_fixed hper, ← iterate_add_apply,
      hiter]
    congr 1
    omega
  simp only [this]

end TauCeti

namespace Homeomorph

open TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- The (global) unstable set `W^u(x)` of a homeomorphism `f`: the points `y` whose backward orbit
is asymptotic to that of `x`; it is the stable set of `x` for `f.symm`. -/
def unstableSet (f : X ≃ₜ X) (x : X) : Set X :=
  stableSet f.symm x

variable {f : X ≃ₜ X} {x y : X} {c : ℝ}

theorem mem_unstableSet_iff :
    y ∈ f.unstableSet x ↔
      Tendsto (fun n : ℕ ↦ dist (f.symm^[n] y) (f.symm^[n] x)) atTop (𝓝 0) := Iff.rfl

@[simp]
theorem stableSet_symm : stableSet f.symm x = f.unstableSet x := by
  rw [unstableSet]

@[simp]
theorem unstableSet_symm : f.symm.unstableSet x = stableSet f x := by
  rw [unstableSet, symm_symm]

@[simp]
theorem mem_unstableSet_self : x ∈ f.unstableSet x :=
  mem_stableSet_self

theorem mem_unstableSet_comm : y ∈ f.unstableSet x ↔ x ∈ f.unstableSet y :=
  mem_stableSet_comm

/-- The unstable set of a point of `W^u(x)` is `W^u(x)`. -/
theorem unstableSet_eq_of_mem (h : y ∈ f.unstableSet x) : f.unstableSet y = f.unstableSet x :=
  stableSet_eq_of_mem h

/-- Two unstable sets of a homeomorphism are equal or disjoint. -/
theorem unstableSet_eq_or_disjoint (f : X ≃ₜ X) (x y : X) :
    f.unstableSet x = f.unstableSet y ∨ Disjoint (f.unstableSet x) (f.unstableSet y) :=
  stableSet_eq_or_disjoint f.symm x y

/-- The point `f.symm y` lies in the stable set of `f.symm x` exactly when `y` lies in that of
`x`. -/
@[simp]
theorem symm_apply_mem_stableSet_iff : f.symm y ∈ stableSet f (f.symm x) ↔ y ∈ stableSet f x := by
  rw [← apply_mem_stableSet_iff, apply_symm_apply, apply_symm_apply]

/-- The point `f.symm y` lies in the unstable set of `f.symm x` exactly when `y` lies in that of
`x`. -/
@[simp]
theorem symm_apply_mem_unstableSet_iff :
    f.symm y ∈ f.unstableSet (f.symm x) ↔ y ∈ f.unstableSet x :=
  apply_mem_stableSet_iff

/-- The point `f y` lies in the unstable set of `f x` exactly when `y` lies in that of `x`. -/
@[simp]
theorem apply_mem_unstableSet_iff : f y ∈ f.unstableSet (f x) ↔ y ∈ f.unstableSet x := by
  rw [← symm_apply_mem_unstableSet_iff, symm_apply_apply, symm_apply_apply]

/-- After any number of steps: `f^[n] y ∈ W^u(f^[n] x)` exactly when `y ∈ W^u(x)`. -/
@[simp]
theorem iterate_mem_unstableSet_iff (n : ℕ) :
    f^[n] y ∈ f.unstableSet (f^[n] x) ↔ y ∈ f.unstableSet x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', apply_mem_unstableSet_iff, ih]

/-- After any number of steps back: `f.symm^[n] y ∈ W^u(f.symm^[n] x)` exactly when
`y ∈ W^u(x)`. -/
@[simp]
theorem symm_iterate_mem_unstableSet_iff (n : ℕ) :
    f.symm^[n] y ∈ f.unstableSet (f.symm^[n] x) ↔ y ∈ f.unstableSet x :=
  iterate_mem_stableSet_iff n

/-- After any number of steps back: `f.symm^[n] y ∈ W^s(f.symm^[n] x)` exactly when
`y ∈ W^s(x)`. -/
@[simp]
theorem symm_iterate_mem_stableSet_iff (n : ℕ) :
    f.symm^[n] y ∈ stableSet f (f.symm^[n] x) ↔ y ∈ stableSet f x := by
  simpa using iterate_mem_unstableSet_iff (f := f.symm) n

/-- The preimage of the unstable set of `f x` is the unstable set of `x`. -/
@[simp]
theorem preimage_unstableSet : f ⁻¹' f.unstableSet (f x) = f.unstableSet x :=
  Set.ext fun _ ↦ apply_mem_unstableSet_iff

/-- A homeomorphism carries the unstable set of `x` onto the unstable set of `f x`. -/
theorem image_unstableSet_self : f '' f.unstableSet x = f.unstableSet (f x) := by
  rw [← preimage_unstableSet, image_preimage_eq _ f.surjective]

/-- For a homeomorphism, the unstable set of the backward orbit of `x` is the unstable set of
`x`. -/
theorem unstableSetOfBackwardOrbit_eq :
    unstableSetOfBackwardOrbit f (fun n ↦ f.symm^[n] x) = f.unstableSet x := by
  ext y
  rw [mem_unstableSetOfBackwardOrbit_iff, mem_unstableSet_iff]
  exact exists_mem_naturalExtensionHistories_iff f.symm_apply_apply f.apply_symm_apply

end Homeomorph
