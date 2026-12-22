/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LocalProduct
public import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Topology.ContinuousOn.ClosedGraph

/-!
# The bracket of a flow with hyperbolic local product structure

For a flow `g` with hyperbolic local product structure, close points `x` and `z` have a unique
time shift `v ∈ [-δ, δ]` and a unique point `w = [x, z]`, their *bracket*, in the local strong
stable set of `g v x` and the local strong unstable set of `z`, both of radius `δ`
(`TauCeti.HasFlowHyperbolicLocalProductStructure.existsUnique_phase_point`). This file names the
relation (`Flow.IsBracket`), the time shift (`Flow.bracketPhase`) and the point (`Flow.bracket`),
and proves their basic properties at all small scales `δ`.

## Main definitions

* `Flow.IsBracket g δ x z v w`: `v` and `w` are a time shift and a bracket of `x` and `z` at
  scale `δ`.
* `Flow.bracketPhase g δ x z`, `Flow.bracket g δ x z`: the time shift and the bracket.
* `Flow.localWeakStableSet g x δ`: the local weak stable set, the union of the images
  `g v '' W^s_δ(x)` over `|v| ≤ δ`.

## Main results

* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_isBracket_iff`: at a small scale, for
  close points, `IsBracket` holds exactly for `bracketPhase` and `bracket`.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_continuousOn_bracket`: on a compact
  space the time shift and the bracket are continuous near the diagonal.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_bracket_apply`: on a compact space the
  bracket is equivariant and the time shift invariant along the flow, as long as the two orbits
  stay close at all the intermediate times.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_bracket_mem_localWeakStableSet`: the
  bracket of two close points lies in the local weak stable set of the first.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*,
  Invent. Math. 29 (1975), 181–202: the local strong stable and unstable sets.
* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*,
  Trans. Amer. Math. Soc. 154 (1971), 377–397: the axioms for homeomorphisms.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X} {x y z w : X} {v δ ε : ℝ}

/-- `g.IsBracket δ x z v w` says that `v ∈ [-δ, δ]` is a time shift and `w` a point that lies in
the local strong stable set of `g v x` and in the local strong unstable set of `z`, both of
radius `δ`. -/
structure IsBracket (g : Flow ℝ X) (δ : ℝ) (x z : X) (v : ℝ) (w : X) : Prop where
  phase_mem : v ∈ Icc (-δ) δ
  mem_stable : w ∈ g.localStrongStableSet (g v x) δ
  mem_unstable : w ∈ g.localStrongUnstableSet z δ

theorem isBracket_iff : g.IsBracket δ x z v w ↔ v ∈ Icc (-δ) δ ∧
    w ∈ g.localStrongStableSet (g v x) δ ∩ g.localStrongUnstableSet z δ :=
  ⟨fun h ↦ ⟨h.phase_mem, h.mem_stable, h.mem_unstable⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

theorem IsBracket.mono (h : g.IsBracket δ x z v w) (hδ : δ ≤ ε) : g.IsBracket ε x z v w :=
  ⟨Icc_subset_Icc (neg_le_neg hδ) hδ h.phase_mem, localStrongStableSet_mono hδ h.mem_stable,
    localStrongUnstableSet_mono hδ h.mem_unstable⟩

/-- A point is a bracket of itself with itself, with time shift `0`. -/
theorem isBracket_self (hδ : 0 ≤ δ) (x : X) : g.IsBracket δ x x 0 x :=
  ⟨⟨neg_nonpos.2 hδ, hδ⟩, by rw [g.map_zero_apply]; exact mem_localStrongStableSet_self hδ,
    mem_localStrongUnstableSet_self hδ⟩

/-- Moving a bracket along the flow for a time `s` gives a bracket with the same time shift, at a
scale enlarged by twice the displacement of the flow over times up to `|s|`. -/
theorem IsBracket.apply {s η : ℝ} (h : g.IsBracket δ x z v w)
    (hη : ∀ u : ℝ, |u| ≤ |s| → ∀ a, dist (g u a) a ≤ η) :
    g.IsBracket (δ + 2 * η) (g s x) (g s z) v (g s w) where
  phase_mem := by
    have hη₀ : 0 ≤ η := dist_nonneg.trans (hη 0 (by simp) x)
    exact Icc_subset_Icc (by linarith) (by linarith) h.phase_mem
  mem_stable := by
    rw [g.apply_comm v s x]
    exact apply_mem_localStrongStableSet_of_dist_le hη h.mem_stable
  mem_unstable := apply_mem_localStrongUnstableSet_of_dist_le hη h.mem_unstable

/-- The time shift of the bracket of `x` and `z` at scale `δ`: some `v` with a point `w` such that
`g.IsBracket δ x z v w`, and `0` if there is none. -/
noncomputable def bracketPhase (g : Flow ℝ X) (δ : ℝ) (x z : X) : ℝ :=
  open Classical in
  if h : ∃ vw : ℝ × X, g.IsBracket δ x z vw.1 vw.2 then h.choose.1 else 0

/-- The bracket `[x, z]` of `x` and `z` at scale `δ`: a point `w` with
`g.IsBracket δ x z (g.bracketPhase δ x z) w`, and `z` if there is none. -/
noncomputable def bracket (g : Flow ℝ X) (δ : ℝ) (x z : X) : X :=
  open Classical in
  if h : ∃ vw : ℝ × X, g.IsBracket δ x z vw.1 vw.2 then h.choose.2 else z

/-- If `x` and `z` have a bracket at scale `δ`, then `bracketPhase` and `bracket` form one. -/
theorem IsBracket.isBracket_bracket (h : g.IsBracket δ x z v w) :
    g.IsBracket δ x z (g.bracketPhase δ x z) (g.bracket δ x z) := by
  have h' : ∃ vw : ℝ × X, g.IsBracket δ x z vw.1 vw.2 := ⟨(v, w), h⟩
  rw [bracketPhase, bracket, dite_eq_left h', dite_eq_left h']
  exact h'.choose_spec

/-- The local weak stable set `W^cs_δ(x)`: the union over `|v| ≤ δ` of the images under the
time-`v` map of the local strong stable set of `x` of radius `δ`. -/
def localWeakStableSet (g : Flow ℝ X) (x : X) (δ : ℝ) : Set X :=
  ⋃ v ∈ Icc (-δ) δ, g v '' g.localStrongStableSet x δ

@[simp]
theorem mem_localWeakStableSet_iff :
    y ∈ g.localWeakStableSet x δ ↔
      ∃ v ∈ Icc (-δ) δ, g (-v) y ∈ g.localStrongStableSet x δ := by
  simp only [localWeakStableSet, mem_iUnion₂, exists_prop]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨_, h, g.map_apply_map_neg v y⟩⟩
  rintro ⟨a, ha, rfl⟩
  rwa [g.map_neg_apply_map]

theorem localStrongStableSet_subset_localWeakStableSet (hδ : 0 ≤ δ) :
    g.localStrongStableSet x δ ⊆ g.localWeakStableSet x δ := fun y hy ↦
  mem_localWeakStableSet_iff.2 ⟨0, ⟨neg_nonpos.2 hδ, hδ⟩, by rwa [neg_zero, g.map_zero_apply]⟩

theorem localWeakStableSet_mono (h : δ ≤ ε) :
    g.localWeakStableSet x δ ⊆ g.localWeakStableSet x ε := fun y hy ↦ by
  obtain ⟨v, hv, hvy⟩ := mem_localWeakStableSet_iff.1 hy
  exact mem_localWeakStableSet_iff.2
    ⟨v, Icc_subset_Icc (neg_le_neg h) h hv, localStrongStableSet_mono h hvy⟩

end PseudoMetricSpace

end Flow

namespace TauCeti.HasFlowHyperbolicLocalProductStructure

open Flow

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- The relation `g.IsBracket δ x z v w` is closed at every small scale. -/
theorem exists_isClosed_setOf_isBracket (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ≤ δ₀,
      IsClosed {p : (X × X) × ℝ × X | g.IsBracket δ p.1.1 p.1.2 p.2.1 p.2.2} := by
  obtain ⟨δ₀, hδ₀, κ, hκ, c, -, hs, hu⟩ := h.contraction
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  have hS := isClosed_setOf_mem_localStrongStableSet (g := g) (δ := δ) hκ
    fun x y hy ↦ hs (localStrongStableSet_mono hδ hy)
  have hU := isClosed_setOf_mem_localStrongStableSet (g := g.reverse) (δ := δ) hκ
    fun x y hy t ht ↦ by
      rw [localStrongStableSet_reverse] at hy
      simpa only [reverse_apply] using hu (localStrongUnstableSet_mono hδ hy) t ht
  simp only [isBracket_iff, ofPred_and, mem_inter_iff]
  refine (isClosed_Icc.preimage (continuous_fst.comp continuous_snd)).inter (IsClosed.inter ?_ ?_)
  · exact hS.preimage (f := fun p : (X × X) × ℝ × X ↦ (g p.2.1 p.1.1, p.2.2)) (by fun_prop)
  · simp only [localStrongStableSet_reverse] at hU
    exact hU.preimage (f := fun p : (X × X) × ℝ × X ↦ (p.1.2, p.2.2)) (by fun_prop)

end PseudoMetricSpace

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X}

/-- At every small scale `δ`, for close points `x` and `z` the relation `g.IsBracket δ x z v w`
holds for exactly one pair `(v, w)`, namely the time shift and the bracket of `x` and `z`. -/
theorem exists_isBracket_iff (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ), ∀ ⦃x z : X⦄, dist x z < e →
      ∀ v w, g.IsBracket δ x z v w ↔ v = g.bracketPhase δ x z ∧ w = g.bracket δ x z := by
  obtain ⟨δ₀, hδ₀, hbr⟩ := h.existsUnique_phase_point
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨e, he, hprod⟩ := hbr δ hδ
  refine ⟨e, he, fun x z hxz v w ↦ ?_⟩
  obtain ⟨vw, hvw, huniq⟩ := hprod hxz
  have hvw' := (isBracket_iff.2 hvw).isBracket_bracket
  refine ⟨fun hb ↦ ?_, ?_⟩
  · have := (huniq (v, w) (isBracket_iff.1 hb)).trans (huniq (_, _) (isBracket_iff.1 hvw')).symm
    exact Prod.ext_iff.1 this
  · rintro ⟨rfl, rfl⟩
    exact hvw'

/-- At every small scale, the bracket of a point with itself is that point, with time shift
`0`. -/
theorem exists_bracket_self (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ x,
      g.bracketPhase δ x x = 0 ∧ g.bracket δ x x = x := by
  obtain ⟨δ₀, hδ₀, hbr⟩ := h.exists_isBracket_iff
  refine ⟨δ₀, hδ₀, fun δ hδ x ↦ ?_⟩
  obtain ⟨e, he, hiff⟩ := hbr δ hδ
  have := (hiff (by rwa [dist_self]) 0 x).1 (isBracket_self hδ.1.le x)
  exact ⟨this.1.symm, this.2.symm⟩

/-- On a compact space, at every small scale the time shift and the bracket are continuous on a
neighbourhood `{(x, z) | dist x z < e}` of the diagonal. -/
theorem exists_continuousOn_bracket [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ),
      ContinuousOn (fun p : X × X ↦ g.bracketPhase δ p.1 p.2) {p | dist p.1 p.2 < e} ∧
        ContinuousOn (fun p : X × X ↦ g.bracket δ p.1 p.2) {p | dist p.1 p.2 < e} := by
  obtain ⟨δ₁, hδ₁, hbr⟩ := h.exists_isBracket_iff
  obtain ⟨δ₂, hδ₂, hcl⟩ := h.exists_isClosed_setOf_isBracket
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ ↦ ?_⟩
  obtain ⟨e, he, hiff⟩ := hbr δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  refine ⟨e, he, ?_⟩
  -- the pair of maps has closed graph and takes values in the compact set `[-δ, δ] × X`
  have hsub : {p : X × X | dist p.1 p.2 < e}.graphOn
      (fun p ↦ (g.bracketPhase δ p.1 p.2, g.bracket δ p.1 p.2)) ⊆
        {q : (X × X) × ℝ × X | g.IsBracket δ q.1.1 q.1.2 q.2.1 q.2.2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hiff hp _ _).2 ⟨rfl, rfl⟩
  have hcont : ContinuousOn (fun p : X × X ↦ (g.bracketPhase δ p.1 p.2, g.bracket δ p.1 p.2))
      {p | dist p.1 p.2 < e} := by
    refine continuousOn_of_closure_graphOn_inter_subset (K := Icc (-δ) δ ×ˢ univ) ?_
      (isCompact_Icc.prod isCompact_univ)
      fun p hp ↦ ⟨(hsub (mem_image_of_mem _ hp)).phase_mem, mem_univ _⟩
    rintro ⟨p, v, w⟩ ⟨hq, hp, -⟩
    obtain ⟨hv, hw⟩ := (hiff hp v w).1
      (closure_minimal hsub (hcl δ (hδ.2.trans (min_le_right _ _))) hq)
    exact ⟨p, hp, Prod.ext rfl (Prod.ext hv.symm hw.symm)⟩
  exact ⟨hcont.fst, hcont.snd⟩

/-- Equivariance of the bracket over short times: at a small scale `δ`, for times `s` below a bound
that depends only on `δ`. Both `g s [a, b]` and `[g s a, g s b]` are brackets of `g s a` and
`g s b` at scale `2 δ`. -/
private theorem exists_bracket_apply_of_abs_le [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ (a b : X) (s : ℝ),
      |s| ≤ τ → dist a b < e → dist (g s a) (g s b) < e →
        g.bracketPhase δ (g s a) (g s b) = g.bracketPhase δ a b ∧
          g.bracket δ (g s a) (g s b) = g s (g.bracket δ a b) := by
  obtain ⟨δ₀, hδ₀, hbr⟩ := h.exists_isBracket_iff
  refine ⟨δ₀ / 2, half_pos hδ₀, fun δ ⟨hδ, hδ₂⟩ ↦ ?_⟩
  obtain ⟨e₁, he₁, hiff₁⟩ := hbr δ ⟨hδ, by linarith⟩
  obtain ⟨e₂, he₂, hiff₂⟩ := hbr (2 * δ) ⟨by positivity, by linarith⟩
  obtain ⟨τ, hτ, hdisp⟩ := g.exists_pos_forall_abs_le_dist_apply_le (half_pos hδ)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, τ, hτ, fun a b s hs hab hsab ↦ ?_⟩
  rw [lt_min_iff] at hab hsab
  have h₁ := ((hiff₁ hab.1 _ _).2 ⟨rfl, rfl⟩).apply (s := s) fun u hu ↦ hdisp u (hu.trans hs)
  rw [show δ + 2 * (δ / 2) = 2 * δ by ring] at h₁
  have h₂ := ((hiff₁ hsab.1 _ _).2 ⟨rfl, rfl⟩).mono (show δ ≤ 2 * δ by linarith)
  obtain ⟨hv₁, hw₁⟩ := (hiff₂ hsab.2 _ _).1 h₁
  obtain ⟨hv₂, hw₂⟩ := (hiff₂ hsab.2 _ _).1 h₂
  exact ⟨hv₂.trans hv₁.symm, hw₂.trans hw₁.symm⟩

/-- **Equivariance of the bracket.** On a compact space, at every small scale the time shift is
invariant and the bracket equivariant, `g t [x, z] = [g t x, g t z]`, as long as the orbits of
`x` and `z` stay close at all times between `0` and `t`. -/
theorem exists_bracket_apply [CompactSpace X] (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ), ∀ (x z : X) (t : ℝ),
      (∀ s ∈ uIcc 0 t, dist (g s x) (g s z) < e) →
        g.bracketPhase δ (g t x) (g t z) = g.bracketPhase δ x z ∧
          g.bracket δ (g t x) (g t z) = g t (g.bracket δ x z) := by
  obtain ⟨δ₀, hδ₀, hshort⟩ := h.exists_bracket_apply_of_abs_le
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨e, he, τ, hτ, hstep⟩ := hshort δ hδ
  refine ⟨e, he, fun x z t ht ↦ ?_⟩
  -- cut the interval between `0` and `t` into `n` equal steps of length at most `τ`
  obtain ⟨n, hn, hnτ⟩ := exists_pos_nat_mul_inv_lt |t| hτ
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : |t / n| ≤ τ := by rw [abs_div, Nat.abs_cast, div_eq_mul_inv]; exact hnτ.le
  have hmem (k : ℕ) (hk : k ≤ n) : (k : ℝ) * (t / n) ∈ uIcc 0 t := by
    have h := mem_image_of_mem (· * t) (mem_uIcc_of_le (a := (0 : ℝ)) (b := 1) (x := k / n)
      (by positivity) ((div_le_one hn₀).2 (Nat.cast_le.2 hk)))
    rwa [image_mul_const_uIcc, zero_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc] at h
  have hind (k : ℕ) (hk : k ≤ n) :
      g.bracketPhase δ (g (k * (t / n)) x) (g (k * (t / n)) z) = g.bracketPhase δ x z ∧
        g.bracket δ (g (k * (t / n)) x) (g (k * (t / n)) z) =
          g (k * (t / n)) (g.bracket δ x z) := by
    induction k with
    | zero => simp [g.map_zero_apply]
    | succ k ih =>
      obtain ⟨ihv, ihw⟩ := ih (by omega)
      have hadd (a : X) : g ((k + 1 : ℕ) * (t / n)) a = g (t / n) (g (k * (t / n)) a) := by
        rw [← g.map_add]
        congr 1
        push_cast
        ring
      have hc := ht _ (hmem (k + 1) hk)
      rw [hadd, hadd] at hc
      obtain ⟨hv, hw⟩ := hstep _ _ _ hs (ht _ (hmem k (by omega))) hc
      rw [hadd, hadd, hadd, hv, hw, ihv, ihw]
      exact ⟨rfl, rfl⟩
  simpa [mul_div_cancel₀ t hn₀.ne'] using hind n le_rfl

/-- On a compact space, at every small scale the bracket `w = [x, z]` of close points lies in the
local weak stable set of `x`, and `z` lies in the local strong unstable set of `w`. -/
theorem exists_bracket_mem_localWeakStableSet [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ), ∀ ⦃x z : X⦄, dist x z < e →
      g.bracket δ x z ∈ g.localWeakStableSet x δ ∧
        z ∈ g.localStrongUnstableSet (g.bracket δ x z) δ := by
  obtain ⟨δ₀, hδ₀, hbr⟩ := h.exists_isBracket_iff
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨e, he, hiff⟩ := hbr δ hδ
  have hδpos := hδ.1
  -- at a scale `δ'` much smaller than `δ`, flowing back for the time shift costs at most `δ`
  obtain ⟨τ, hτ, hdisp⟩ := g.exists_pos_forall_abs_le_dist_apply_le (η := δ / 3) (by positivity)
  have hδ' : min τ (δ / 3) ∈ Ioc 0 δ₀ :=
    ⟨lt_min hτ (by positivity), (min_le_right _ _).trans (by linarith [hδ.2])⟩
  obtain ⟨e', he', hiff'⟩ := hbr _ hδ'
  refine ⟨min e e', lt_min he he', fun x z hxz ↦ ?_⟩
  have hb := (hiff' (hxz.trans_le (min_le_right _ _)) _ _).2 ⟨rfl, rfl⟩
  have hle : min τ (δ / 3) ≤ δ := (min_le_right _ _).trans (by linarith)
  obtain ⟨-, hw⟩ := (hiff (hxz.trans_le (min_le_left _ _)) _ _).1 (hb.mono hle)
  rw [← hw]
  refine ⟨mem_localWeakStableSet_iff.2 ⟨_, (hb.mono hle).phase_mem, ?_⟩,
    mem_localStrongUnstableSet_comm.1 (hb.mono hle).mem_unstable⟩
  have := apply_mem_localStrongStableSet_of_dist_le (η := δ / 3) (fun u hu ↦ hdisp u
    (hu.trans ((abs_neg _).trans_le ((abs_le.2 hb.phase_mem).trans (min_le_left _ _)))))
    hb.mem_stable
  rw [g.map_neg_apply_map] at this
  exact localStrongStableSet_mono (by linarith [min_le_right τ (δ / 3)]) this

end TauCeti.HasFlowHyperbolicLocalProductStructure
