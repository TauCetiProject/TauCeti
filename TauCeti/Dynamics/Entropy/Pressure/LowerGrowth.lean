/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Cover
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Data.EReal.Quantale
import TauCeti.Dynamics.TopologicalEntropy.DynamicalEntourage

/-!
# Lower exponential growth of topological pressure sums

Weight each member of a finite cover by the supremum of the orbit weights in that member.
Covers whose members have small dynamical diameter can be joined by intersecting their members
with preimages of the members of the next cover. The infimal total weights are submultiplicative,
so their logarithms have a growth limit. Comparing these sums with the separated and spanning
sums transfers the limit after taking the supremum over entourages.
-/

public section

namespace TauCeti

open Dynamics ENNReal ExpGrowth Filter Set Topology
open scoped ENNReal SetRel Uniformity

variable {X : Type*} {T : X → X} {φ : X → ℝ} {U V : SetRel X X} {m n : ℕ}

/-- A finite cover of the space whose members have diameter controlled by the dynamical
entourage. -/
structure IsPressureMeshCover (T : X → X) (U : SetRel X X) (n : ℕ)
    (s : Finset (Set X)) : Prop where
  covers : ∀ x : X, ∃ A ∈ s, x ∈ A
  related : ∀ A ∈ s, ∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ dynEntourage T U n

/-- The supremum orbit weight on a member of a dynamical cover. -/
noncomputable def pressureMeshWeight (T : X → X) (φ : X → ℝ) (n : ℕ) (A : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ A, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))

/-- The infimum of the total weights over covers by sets of controlled dynamical diameter. -/
noncomputable def pressureMeshSum (T : X → X) (φ : X → ℝ) (U : SetRel X X) (n : ℕ) : ℝ≥0∞ :=
  ⨅ s : {s : Finset (Set X) // IsPressureMeshCover T U n s},
    ∑ A ∈ s.val, pressureMeshWeight T φ n A

/-- The mesh weight is the supremum of the orbit weights in the set. -/
theorem pressureMeshWeight_def (T : X → X) (φ : X → ℝ) (n : ℕ) (A : Set X) :
    pressureMeshWeight T φ n A =
      ⨆ x ∈ A, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) :=
  (rfl)

/-- Each point of the set contributes a lower bound on its mesh weight. -/
theorem ofReal_exp_birkhoffSum_le_pressureMeshWeight {A : Set X} {x : X} (hx : x ∈ A) :
    ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) ≤ pressureMeshWeight T φ n A :=
  le_iSup₂_of_le x hx le_rfl

/-- An upper bound on the mesh weight is equivalent to a bound at every point of the set. -/
theorem pressureMeshWeight_le_iff {A : Set X} {c : ℝ≥0∞} :
    pressureMeshWeight T φ n A ≤ c ↔
      ∀ x ∈ A, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) ≤ c :=
  iSup₂_le_iff

/-- The mesh sum is the infimum of the weight sums of eligible covers. -/
theorem pressureMeshSum_def (T : X → X) (φ : X → ℝ) (U : SetRel X X) (n : ℕ) :
    pressureMeshSum T φ U n =
      ⨅ s : {s : Finset (Set X) // IsPressureMeshCover T U n s},
        ∑ A ∈ s.val, pressureMeshWeight T φ n A :=
  (rfl)

/-- The weight sum of any mesh cover bounds the mesh sum from above. -/
theorem IsPressureMeshCover.pressureMeshSum_le {s : Finset (Set X)}
    (hs : IsPressureMeshCover T U n s) :
    pressureMeshSum T φ U n ≤ ∑ A ∈ s, pressureMeshWeight T φ n A :=
  iInf_le_of_le ⟨s, hs⟩ le_rfl

/-- To bound the mesh sum below, it suffices to bound the weight sum of every mesh cover. -/
theorem le_pressureMeshSum_iff {c : ℝ≥0∞} :
    c ≤ pressureMeshSum T φ U n ↔
      ∀ s : Finset (Set X), IsPressureMeshCover T U n s →
        c ≤ ∑ A ∈ s, pressureMeshWeight T φ n A := by
  refine ⟨fun h s hs ↦ h.trans hs.pressureMeshSum_le, fun h ↦ ?_⟩
  exact le_iInf fun s ↦ h s.val s.property

private theorem pressureMeshWeight_inter_preimage_le (A B : Set X) :
    pressureMeshWeight T φ (m + n) (A ∩ T^[m] ⁻¹' B) ≤
      pressureMeshWeight T φ m A * pressureMeshWeight T φ n B := by
  refine pressureMeshWeight_le_iff.2 fun x hx ↦ ?_
  rw [birkhoffSum_add_right_apply, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul'
    (ofReal_exp_birkhoffSum_le_pressureMeshWeight hx.1)
    (ofReal_exp_birkhoffSum_le_pressureMeshWeight hx.2)

/-- Mesh covers join by intersecting a member of the first with a preimage of a member of the
second. -/
theorem IsPressureMeshCover.join {s t : Finset (Set X)}
    (hs : IsPressureMeshCover T U m s) (ht : IsPressureMeshCover T U n t) :
    IsPressureMeshCover T U (m + n)
      ((s ×ˢ t).image fun p ↦ p.1 ∩ T^[m] ⁻¹' p.2) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨A, hAs, hxA⟩ := hs.covers x
    obtain ⟨B, hBt, hxB⟩ := ht.covers (T^[m] x)
    exact ⟨A ∩ T^[m] ⁻¹' B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hAs, hBt⟩, rfl⟩,
      ⟨hxA, hxB⟩⟩
  · intro C hC x hx y hy
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨hAs, hBt⟩ := Finset.mem_product.1 hAB
    exact dynEntourage_add_of_mem (hs.related A hAs x hx.1 y hy.1)
      (ht.related B hBt _ hx.2 _ hy.2)

/-- A lower bound on the potential bounds the mesh sum from below on a nonempty space. -/
theorem ofReal_exp_le_pressureMeshSum [Nonempty X] {c : ℝ} (hc : ∀ x, c ≤ φ x) :
    ENNReal.ofReal (Real.exp (n * c)) ≤ pressureMeshSum T φ U n := by
  classical
  refine le_iInf fun s ↦ ?_
  let x : X := Classical.arbitrary X
  obtain ⟨A, hs, hx⟩ := s.property.covers x
  have hsum : (n : ℝ) * c ≤ birkhoffSum T φ n x := by
    simpa only [birkhoffSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) fun k _ ↦ hc (T^[k] x))
  have hxA : ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) ≤ pressureMeshWeight T φ n A :=
    le_iSup₂_of_le x hx le_rfl
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum)).trans
    (hxA.trans (Finset.single_le_sum (fun _ _ ↦ zero_le) hs))

private theorem pressureMeshWeight_ne_top {C : ℝ} (hφ : ∀ x, φ x ≤ C) (A : Set X) :
    pressureMeshWeight T φ n A ≠ ∞ := by
  have hweight : pressureMeshWeight T φ n A ≤ ENNReal.ofReal (Real.exp (n * C)) := by
    refine iSup₂_le fun x _ ↦ ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simpa only [birkhoffSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) fun k _ ↦ hφ (T^[k] x))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hweight

/-- The mesh sums are submultiplicative when finite covers exist and the potential is bounded
above. -/
theorem pressureMeshSum_add_le_mul {C : ℝ} (hφ : ∀ x, φ x ≤ C)
    (hcover : ∀ n : ℕ, ∃ s, IsPressureMeshCover T U n s) :
    pressureMeshSum T φ U (m + n) ≤ pressureMeshSum T φ U m * pressureMeshSum T φ U n := by
  classical
  have hfinite (k : ℕ) :
      ∃ s : {s : Finset (Set X) // IsPressureMeshCover T U k s},
        ∑ A ∈ s.val, pressureMeshWeight T φ k A ≠ ∞ := by
    obtain ⟨s, hs⟩ := hcover k
    exact ⟨⟨s, hs⟩, ENNReal.sum_ne_top.2 fun A _ ↦ pressureMeshWeight_ne_top hφ A⟩
  refine ENNReal.le_iInf_mul_iInf (hfinite m) (hfinite n) fun s t ↦ ?_
  refine (s.property.join t.property).pressureMeshSum_le.trans ?_
  refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le).trans ?_
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun B _ ↦ pressureMeshWeight_inter_preimage_le A B

/-- The mesh sum at time `n * k` is at most the `k`-th power of the mesh sum at time `n`, for
`k ≠ 0`, when finite covers exist and the potential is bounded above. -/
theorem pressureMeshSum_mul_le_pow {C : ℝ} (hφ : ∀ x, φ x ≤ C)
    (hcover : ∀ n : ℕ, ∃ s, IsPressureMeshCover T U n s) (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    pressureMeshSum T φ U (n * k) ≤ pressureMeshSum T φ U n ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (pressureMeshSum_add_le_mul hφ hcover).trans (mul_le_mul_left (ih k.succ_ne_zero) _)

private theorem pressureMeshSum_ne_top {C : ℝ} (hφ : ∀ x, φ x ≤ C)
    (hcover : ∃ s, IsPressureMeshCover T U n s) :
    pressureMeshSum T φ U n ≠ ∞ := by
  obtain ⟨s, hs⟩ := hcover
  exact ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.2 fun A _ ↦ pressureMeshWeight_ne_top hφ A)
    (iInf_le_of_le ⟨s, hs⟩ le_rfl)

/-- The upper and lower growth rates of mesh sums agree for a bounded potential on a nonempty
space admitting finite mesh covers. -/
private theorem expGrowthSup_pressureMeshSum_eq_expGrowthInf_of_nonempty [Nonempty X] {c C : ℝ}
    (hc : ∀ x, c ≤ φ x) (hC : ∀ x, φ x ≤ C)
    (hcover : ∀ n : ℕ, ∃ s, IsPressureMeshCover T U n s) :
    expGrowthSup (pressureMeshSum T φ U) = expGrowthInf (pressureMeshSum T φ U) := by
  let u (k : ℕ) : ℝ := (log (pressureMeshSum T φ U k)).toReal
  have hlog (k : ℕ) : (u k : EReal) = log (pressureMeshSum T φ U k) := by
    apply EReal.coe_toReal
    · exact fun h ↦ pressureMeshSum_ne_top hC (hcover k) (log_eq_top_iff.1 h)
    · have hpos : 0 < pressureMeshSum T φ U k :=
        (ofReal_pos.2 (Real.exp_pos _)).trans_le (ofReal_exp_le_pressureMeshSum hc)
      exact fun h ↦ hpos.ne' (log_eq_bot_iff.1 h)
  have hadd : Subadditive u := by
    intro i j
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, hlog, hlog, hlog, ← log_mul_add]
    exact log_monotone (pressureMeshSum_add_le_mul hC hcover)
  have hlow : BddBelow (range fun k : ℕ ↦ u k / k) := by
    refine ⟨min c 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simpa only [Nat.cast_zero, _root_.div_zero] using min_le_right c 0
    refine (min_le_left c 0).trans ((le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))).2 ?_)
    have h := log_monotone (ofReal_exp_le_pressureMeshSum (T := T) (U := U) (n := k) hc)
    rw [log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← hlog, EReal.coe_le_coe_iff] at h
    simpa only [mul_comm] using h
  have htendsto : Tendsto (fun k : ℕ ↦ log (pressureMeshSum T φ U k) / (k : EReal))
      atTop (𝓝 (hadd.lim : EReal)) := by
    refine (EReal.tendsto_coe.2 (hadd.tendsto_lim hlow)).congr fun k ↦ ?_
    rw [EReal.coe_div, hlog, EReal.coe_coe_eq_natCast]
  exact htendsto.limsup_eq.trans htendsto.liminf_eq.symm

/-- Each member of a mesh cover contains at most one point of a separated net at the same
entourage. -/
theorem pressureNetSum_le_pressureMeshSum :
    pressureNetSum T φ U n ≤ pressureMeshSum T φ U n := by
  classical
  refine pressureNetSum_le_iff.2 fun s hs ↦ le_iInf fun t ↦ ?_
  choose A hAt hxA using t.property.covers
  have hinj : Set.InjOn A s := by
    intro x hx y hy hxy
    by_contra hne
    have hrel := t.property.related (A x) (hAt x) x (hxA x) y (hxy ▸ hxA y)
    have hrefl : y ∈ (dynEntourage T U n).inv.ball y := by
      rw [SetRel.mem_ball, SetRel.mem_inv]
      exact t.property.related (A y) (hAt y) y (hxA y) y (hxA y)
    exact Set.disjoint_left.1 (hs.2 hx hy hne) hrel hrefl
  exact Finset.sum_le_sum_of_injOn A hinj (Finset.image_subset_iff.2 fun x _ ↦ hAt x)
    (fun x _ ↦ le_iSup₂_of_le x (hxA x) le_rfl) fun _ _ _ ↦ zero_le

/-- **The mesh sums dominate the exponential of the pressure at every time.** For a bounded
potential on a nonempty space admitting finite mesh covers, `exp (n p) ≤ pressureMeshSum T φ U n` at
every time `n`, with no constant, where `p` is the growth rate of the net sums at the entourage
`U`. -/
theorem exp_mul_netPressureEntourage_le_pressureMeshSum [Nonempty X] {c C : ℝ}
    (hc : ∀ x, c ≤ φ x) (hC : ∀ x, φ x ≤ C)
    (hcover : ∀ n : ℕ, ∃ s, IsPressureMeshCover T U n s) (n : ℕ) :
    EReal.exp (n * netPressureEntourage T φ U) ≤ pressureMeshSum T φ U n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using ofReal_exp_le_pressureMeshSum (T := T) (U := U) (n := 0) hc
  rw [← ENNReal.exp_log (pressureMeshSum T φ U n)]
  refine EReal.exp_monotone ?_
  rw [netPressureEntourage_def, ← expGrowthSup_comp_mul_of_monotone_exp_mul (c := -c) hn,
    ← expGrowthSup_pow]
  · exact expGrowthSup_eventually_monotone <| (eventually_ne_atTop 0).mono fun k hk ↦
      pressureNetSum_le_pressureMeshSum.trans (pressureMeshSum_mul_le_pow hC hcover n hk)
  · rw [← funext (pressureNetSum_add_const_eq_exp_mul T φ (-c) U)]
    exact pressureNetSum_monotone_time (φ := fun x ↦ φ x + -c)
      (fun x ↦ by simpa using hc x) T U

/-- The dynamical balls around the points of a `(V, n)`-spanning set of the space form a mesh cover
at any entourage `U` containing `V ○ V`. -/
theorem IsPressureMeshCover.of_isDynCoverOf [V.IsSymm] (hVU : V ○ V ⊆ U)
    {s : Finset X} (hs : IsDynCoverOf T univ V n s) :
    IsPressureMeshCover T U n (s.image fun x ↦ (dynEntourage T V n).ball x) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := hs (mem_univ x)
    exact ⟨_, Finset.mem_image_of_mem _ hy, hxy⟩
  · intro A hA x hx y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hA
    have hxz : (x, z) ∈ dynEntourage T V n := hx
    have hyz : (y, z) ∈ dynEntourage T V n := hy
    exact dynEntourage_monotone T n hVU (dynEntourage_comp_subset T V V n
      (SetRel.mem_comp.2 ⟨z, hxz, SetRel.symm (dynEntourage T V n) hyz⟩))

/-- If the orbit weight of `x` is at most `w y` whenever the orbits of `x` and `y` are `V`-close up
to time `n`, then the mesh sum at the squared entourage is at most the sum of `w` over any
`(V, n)`-spanning set. -/
private theorem pressureMeshSum_le_sum_of_isDynCoverOf [V.IsSymm] (hVU : V ○ V ⊆ U) {w : X → ℝ≥0∞}
    (hw : ∀ x y, (x, y) ∈ dynEntourage T V n →
      ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) ≤ w y)
    {s : Finset X} (hs : IsDynCoverOf T univ V n s) :
    pressureMeshSum T φ U n ≤ ∑ y ∈ s, w y := by
  classical
  refine (IsPressureMeshCover.of_isDynCoverOf hVU hs).pressureMeshSum_le.trans ?_
  exact (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le).trans
    (Finset.sum_le_sum fun y _ ↦ pressureMeshWeight_le_iff.2 fun x hx ↦ hw x y hx)

/-- A centered spanning cover gives a mesh cover at the squared entourage, with an error bounded
by the oscillation of the potential at the original scale. -/
theorem pressureMeshSum_le_pressureCoverSum_add_const [V.IsSymm] (hVU : V ○ V ⊆ U) {δ : ℝ}
    (hφ : ∀ x y, (x, y) ∈ V → φ x ≤ φ y + δ) :
    pressureMeshSum T φ U n ≤ pressureCoverSum T (fun x ↦ φ x + δ) V n := by
  refine le_pressureCoverSum_iff.2 fun s hs ↦ pressureMeshSum_le_sum_of_isDynCoverOf hVU
    (fun x y hxy ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hs
  simp only [birkhoffSum]
  exact Finset.sum_le_sum fun k hk ↦ hφ _ _ (mem_dynEntourage.1 hxy k (Finset.mem_range.1 hk))

/-- A centered spanning cover gives a mesh cover at the squared entourage, with an error `exp K`
where `K` bounds the distortion of the Birkhoff sums along orbit segments of length `n` that are
close at the original scale. -/
theorem pressureMeshSum_le_mul_pressureCoverSum [V.IsSymm] (hVU : V ○ V ⊆ U) {K : ℝ}
    (hK : ∀ x y, (x, y) ∈ dynEntourage T V n → birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K) :
    pressureMeshSum T φ U n ≤ ENNReal.ofReal (Real.exp K) * pressureCoverSum T φ V n := by
  have hK₀ : ENNReal.ofReal (Real.exp K) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos K)).ne'
  rw [← ENNReal.inv_mul_le_iff hK₀ ENNReal.ofReal_ne_top, le_pressureCoverSum_iff]
  intro s hs
  rw [ENNReal.inv_mul_le_iff hK₀ ENNReal.ofReal_ne_top, Finset.mul_sum]
  refine pressureMeshSum_le_sum_of_isDynCoverOf hVU (fun x y hxy ↦ ?_) hs
  rw [← ENNReal.ofReal_mul (Real.exp_pos K).le, ← Real.exp_add, add_comm]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hK x y hxy))

/-- The pressure mesh sum vanishes on the empty space. -/
@[simp]
theorem pressureMeshSum_eq_zero_of_isEmpty [IsEmpty X] :
    pressureMeshSum T φ U n = 0 := by
  refine le_antisymm ?_ zero_le
  have h : IsPressureMeshCover T U n ∅ :=
    ⟨fun x ↦ isEmptyElim x, fun A hA ↦ (Finset.notMem_empty A hA).elim⟩
  exact iInf_le_of_le ⟨∅, h⟩ (by simp)

/-- The upper and lower growth rates of mesh sums agree for every bounded potential on a
space admitting finite mesh covers. -/
theorem expGrowthSup_pressureMeshSum_eq_expGrowthInf {c C : ℝ}
    (hc : ∀ x, c ≤ φ x) (hC : ∀ x, φ x ≤ C)
    (hcover : ∀ n : ℕ, ∃ s, IsPressureMeshCover T U n s) :
    expGrowthSup (pressureMeshSum T φ U) = expGrowthInf (pressureMeshSum T φ U) := by
  rcases isEmpty_or_nonempty X with hempty | hnonempty
  · have hzero : pressureMeshSum T φ U = 0 := funext fun _ ↦ pressureMeshSum_eq_zero_of_isEmpty
    rw [hzero, expGrowthSup_zero, expGrowthInf_zero]
  · exact expGrowthSup_pressureMeshSum_eq_expGrowthInf_of_nonempty hc hC hcover

/-- A uniformly continuous map of a compact space has a mesh cover at every entourage and time. -/
theorem exists_isPressureMeshCover [UniformSpace X] [CompactSpace X]
    (hT : UniformContinuous T) (hU : U ∈ 𝓤 X) (n : ℕ) :
    ∃ s, IsPressureMeshCover T U n s := by
  obtain ⟨V, hV, hsymm, hVU⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨s, hs, _⟩ := (coverMincard_finite_iff T univ V n).1
    (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ hT hV n)
  exact ⟨_, IsPressureMeshCover.of_isDynCoverOf hVU hs⟩

/-- The liminf spanning form of pressure agrees with the usual topological pressure. -/
theorem topologicalPressure_eq_iSup_expGrowthInf_pressureCoverSum
    [UniformSpace X] [CompactSpace X] (hT : UniformContinuous T) (φ : C(X, ℝ)) :
    topologicalPressure T φ = ⨆ U ∈ 𝓤 X, expGrowthInf (pressureCoverSum T φ U) := by
  have hφuc := CompactSpace.uniformContinuous_of_continuous φ.continuous
  refine le_antisymm ?_ ?_
  · refine EReal.le_of_forall_pos_le_add fun δ hδ ↦ topologicalPressure_le_iff.2 fun U hU ↦ ?_
    let W : SetRel X X := {p | dist (φ p.1) (φ p.2) < δ}
    have hW : W ∈ 𝓤 X :=
      hφuc (Metric.dist_mem_uniformity hδ)
    obtain ⟨V, hV, hsymm, hVU⟩ := comp_symm_mem_uniformity_sets (inter_mem hU hW)
    have hVW : V ⊆ W := fun p hp ↦
      (hVU (SetRel.mem_comp.2 ⟨p.2, hp, refl_mem_uniformity hV⟩)).2
    have hφ : ∀ x y, (x, y) ∈ V → φ x ≤ φ y + δ := by
      intro x y hxy
      have hd : dist (φ x) (φ y) < δ := hVW hxy
      rw [Real.dist_eq] at hd
      linarith [le_abs_self (φ x - φ y)]
    have hlower (x : X) : -‖φ‖ ≤ φ x :=
      neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm x)
    have hupper (x : X) : φ x ≤ ‖φ‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm x)
    rw [netPressureEntourage_def]
    calc expGrowthSup (pressureNetSum T φ U)
        ≤ expGrowthSup (pressureMeshSum T φ U) :=
          expGrowthSup_monotone fun _ ↦ pressureNetSum_le_pressureMeshSum
      _ = expGrowthInf (pressureMeshSum T φ U) :=
          expGrowthSup_pressureMeshSum_eq_expGrowthInf hlower hupper
            (exists_isPressureMeshCover hT hU)
      _ ≤ expGrowthInf (pressureCoverSum T (fun x ↦ φ x + δ) V) :=
          expGrowthInf_monotone fun _ ↦
            pressureMeshSum_le_pressureCoverSum_add_const (hVU.trans inter_subset_left) hφ
      _ = expGrowthInf (pressureCoverSum T φ V) + δ := by
          rw [funext (pressureCoverSum_add_const_eq_exp_mul T φ δ V),
            expGrowthInf_exp_mul, add_comm]
      _ ≤ _ := add_le_add (le_iSup₂_of_le V hV le_rfl) le_rfl
  · rw [← coverPressure_eq_topologicalPressure hT hφuc, coverPressure_def]
    simp only [coverPressureEntourage_def]
    exact iSup₂_mono fun _ _ ↦ expGrowthInf_le_expGrowthSup

/-- The liminf separated form of pressure agrees with the usual topological pressure. -/
theorem topologicalPressure_eq_iSup_expGrowthInf_pressureNetSum
    [UniformSpace X] [CompactSpace X] (hT : UniformContinuous T) (φ : C(X, ℝ)) :
    topologicalPressure T φ = ⨆ U ∈ 𝓤 X, expGrowthInf (pressureNetSum T φ U) := by
  have hle : (⨆ U ∈ 𝓤 X, expGrowthInf (pressureNetSum T φ U)) ≤ topologicalPressure T φ := by
    rw [topologicalPressure_def]
    simp only [netPressureEntourage_def]
    exact iSup₂_mono fun _ _ ↦ expGrowthInf_le_expGrowthSup
  refine le_antisymm ?_ hle
  rw [topologicalPressure_eq_iSup_expGrowthInf_pressureCoverSum hT φ]
  refine iSup₂_le fun W hW ↦ ?_
  obtain ⟨U, hU, hsymm, hUW⟩ := comp_symm_mem_uniformity_sets hW
  let _ := isRefl_of_mem_uniformity hU
  refine le_iSup₂_of_le U hU (expGrowthInf_monotone fun n ↦ ?_)
  refine (pressureCoverSum_antitone T φ n hUW).trans
    (pressureCoverSum_comp_le_pressureNetSum ?_)
  exact (netMaxcard_le_coverMincard T univ n).trans_lt
    (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ hT hU n)

/-- Enlarging the entourage cannot increase the lower growth rate of the net sums. -/
theorem expGrowthInf_pressureNetSum_antitone (T : X → X) (φ : X → ℝ) :
    Antitone fun U ↦ expGrowthInf (pressureNetSum T φ U) :=
  fun _ _ hUV ↦ expGrowthInf_monotone fun n ↦ pressureNetSum_antitone T φ n hUV

/-- The lower growth rates of separated pressure sums over a basis compute topological
pressure. -/
theorem topologicalPressure_eq_iSup_basis_expGrowthInf_pressureNetSum
    [UniformSpace X] [CompactSpace X] (hT : UniformContinuous T) (φ : C(X, ℝ))
    {ι : Sort*} {p : ι → Prop} {U : ι → SetRel X X} (h : (𝓤 X).HasBasis p U) :
    topologicalPressure T φ = ⨆ (i : ι) (_ : p i), expGrowthInf (pressureNetSum T φ (U i)) := by
  rw [topologicalPressure_eq_iSup_expGrowthInf_pressureNetSum hT φ]
  refine le_antisymm (iSup₂_le fun V hV ↦ ?_)
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (U i) (h.mem_of_mem hi) le_rfl)
  obtain ⟨i, hi, hUV⟩ := h.mem_iff.1 hV
  exact le_iSup₂_of_le i hi (expGrowthInf_pressureNetSum_antitone T φ hUV)

end TauCeti
