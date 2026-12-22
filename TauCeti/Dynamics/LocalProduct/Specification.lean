/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.Specification.Basic
public import TauCeti.Dynamics.TopologicalMixing
import TauCeti.Dynamics.LocalProduct.Shadowing
import TauCeti.Dynamics.Specification.Entropy
import TauCeti.Dynamics.Specification.Gluing
import TauCeti.Dynamics.TopologicalMixing.Transitions
import TauCeti.Dynamics.Transitions
import TauCeti.Topology.Homeomorph.Semiconj
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Specification for homeomorphisms with hyperbolic local product structure

Let `f` be a homeomorphism of a nonempty compact metric space with hyperbolic local product
structure. If `f` is topologically transitive, then it has weak specification: any finite list of
orbit segments is shadowed by one orbit, with gaps of bounded length between the segments. As `f`
is expansive, its topological entropy is then positive unless the space is finite. If `f` is
topologically mixing, then it has strong specification, and the shadowing point can be taken
periodic, with any period that leaves a long enough gap after the last segment. This is Bowen's
specification property.

In each case the orbit segments are glued into a pseudo-orbit by orbits connecting the end of one
segment to the start of the next, and the shadowing lemma is applied. Transitivity gives connecting
orbits of bounded length, and mixing gives them in every large length. For a periodic pseudo-orbit
uniqueness of the shadowing point makes it periodic.

Bowen states the second result for *C-dense* basic sets, those in which the unstable set of every
periodic point is dense. `Homeomorph.isTopologicallyMixing_of_dense_unstable` shows that this
condition implies mixing.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.hasWeakSpecification`: weak specification of
  transitive homeomorphisms.
* `Homeomorph.HasHyperbolicLocalProductStructure.coverEntropy_pos`: positive entropy of transitive
  homeomorphisms of infinite spaces.
* `Homeomorph.HasHyperbolicLocalProductStructure.hasStrongSpecification`: strong specification of
  mixing homeomorphisms.
* `Homeomorph.HasHyperbolicLocalProductStructure.exists_isPeriodicPt_forall_dist_zpow_lt`: Bowen's
  specification property, with periodic shadowing points.
* `Homeomorph.isTopologicallyMixing_of_dense_unstable`: a homeomorphism with dense periodic points
  whose unstable sets are all dense is topologically mixing.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397.
* R. Bowen, *Equilibrium states and the ergodic theory of Anosov diffeomorphisms*, Lecture Notes
  in Mathematics 470, Springer (1975), Chapter 3.
-/

public section

open Function Set Filter TauCeti
open scoped Topology

namespace Homeomorph

/-- If the periodic points of `f` are dense, and the unstable set of every periodic point is dense,
then `f` is topologically mixing. The second condition is Bowen's *C-density*. -/
theorem isTopologicallyMixing_of_dense_unstable {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hd : Dense (periodicPts f))
    (hu : ∀ p ∈ periodicPts f,
      Dense {y | Tendsto (fun n ↦ dist (f.symm^[n] y) (f.symm^[n] p)) atTop (𝓝 0)}) :
    IsTopologicallyMixing f := by
  refine isTopologicallyMixing_iff.2 fun U V hU hUne hV hVne ↦ ?_
  obtain ⟨p, hpU, hp⟩ := hd.inter_open_nonempty U hU hUne
  obtain ⟨Q, hQ, hpQ⟩ := hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  -- for each residue `j` mod `Q`, a point of the unstable set of `p` that `f^[j]` maps into `V`
  have hy (j : ℕ) : ∃ y, Tendsto (fun n ↦ dist (f.symm^[n] y) (f.symm^[n] p)) atTop (𝓝 0) ∧
      f^[j] y ∈ V := by
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨y, hyV, hy⟩ := (hu p ⟨Q, hQ, hpQ⟩).inter_open_nonempty (f^[j] ⁻¹' V)
      (hV.preimage (f.continuous.iterate j)) ⟨f.symm^[j] v, by
        rwa [mem_preimage, LeftInverse.iterate f.apply_symm_apply j v]⟩
    exact ⟨y, hy, hyV⟩
  choose y hy hyV using hy
  have hpQ' : IsPeriodicPt f.symm Q p := by
    have h := LeftInverse.iterate f.symm_apply_apply Q p
    rwa [hpQ.eq] at h
  have hlarge : ∀ᶠ n in atTop, ∀ j ∈ Finset.range Q,
      dist (f.symm^[n] (y j)) (f.symm^[n] p) < r :=
    (Finset.eventually_all _).2 fun j _ ↦ (hy j).eventually_lt_const hr
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hlarge
  refine eventually_atTop.2 ⟨n₀ + Q, fun n hn ↦ ?_⟩
  have hj := Nat.mod_lt n hQ
  have hdiv : n % Q + Q * (n / Q) = n := Nat.mod_add_div n Q
  refine ⟨f^[n] (f.symm^[Q * (n / Q)] (y (n % Q))), ⟨_, hball ?_, rfl⟩, ?_⟩
  · have h := hn₀ (Q * (n / Q)) (by omega) (n % Q) (Finset.mem_range.2 hj)
    rwa [(hpQ'.mul_const (n / Q)).eq] at h
  · rw [← hdiv, iterate_add_apply, hdiv,
      LeftInverse.iterate f.apply_symm_apply (Q * (n / Q)) _]
    exact hyV _

namespace HasHyperbolicLocalProductStructure

variable {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}

/-- Orbit segments of a homeomorphism with hyperbolic local product structure are shadowed by one
orbit, with the gap after the `i`-th segment in `S i`, as soon as any two points are connected by
orbit segments with lengths in `S i`, up to an error `α` depending only on the scale. -/
private theorem exists_shadowing_of_transitions (hf : f.HasHyperbolicLocalProductStructure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, ∀ S : Set ℕ, (∀ u z : X, ∃ n ∈ S, ∃ w, dist w u < α ∧ dist (f^[n] w) z < α) →
      ∀ (k : ℕ) (x : Fin (k + 1) → X) (length : Fin (k + 1) → ℕ),
        ∃ (y : X) (start : Fin (k + 1) → ℕ), (∀ i, i.val = 0 → start i = 0) ∧
          (∀ i j, j.val = i.val + 1 → ∃ n ∈ S, start j = start i + length i + n) ∧
          ∀ i n, n < length i → dist (f^[start i + n] y) (f^[n] (x i)) < ε := by
  obtain ⟨α, hα, h⟩ := hf.exists_forall_dist_iterate_le
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (half_pos hε)
  refine ⟨α / 2, half_pos hα, fun S hS k x length ↦ ?_⟩
  obtain ⟨ξ, start, hξ, h0, hstep, hseg⟩ := exists_pseudoOrbit_of_transitions (half_pos hα)
    (fun _ ↦ hS) (fun i ↦ x (Fin.ofNat (k + 1) i)) (fun i ↦ length (Fin.ofNat (k + 1) i)) k
  have hval (i : Fin (k + 1)) : Fin.ofNat (k + 1) i.val = i := Fin.ofNat_val_eq_self i
  rw [mul_div_cancel₀ α two_ne_zero] at hξ
  obtain ⟨y, hy⟩ := h ξ (∑ i, (start i.val + length i)) fun n _ ↦ hξ n
  refine ⟨y, fun i ↦ start i, fun i hi ↦ by simp only [hi, h0], fun i j hij ↦ ?_, fun i n hn ↦ ?_⟩
  · obtain ⟨n, hn, h⟩ := hstep i (by omega)
    exact ⟨n, hn, by simp only [hij, h, hval]⟩
  · have hle : start i.val + length i ≤ ∑ i, (start i.val + length i) :=
      Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ start i.val + length i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h₁ := hseg i (by omega) n (by rwa [hval])
    rw [hval] at h₁
    dsimp only
    rw [← h₁]
    exact (hy _ (by omega)).trans_lt (half_lt_self hε)

/-- A topologically transitive homeomorphism of a nonempty compact metric space with hyperbolic
local product structure has weak specification. -/
theorem hasWeakSpecification [Nonempty X] (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] : HasWeakSpecification f := by
  refine hasWeakSpecification_def.2 fun ε hε ↦ ?_
  obtain ⟨α, hα, h⟩ := hf.exists_shadowing_of_transitions hε
  obtain ⟨N, hN⟩ := MulAction.exists_bounded_iterate_transitions_of_metric f hα
  refine ⟨N, fun k x length ↦ ?_⟩
  obtain _ | k := k
  · exact ⟨Classical.arbitrary X, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · obtain ⟨y, start, h0, hstep, hy⟩ := h (Iic N) hN k x length
    refine ⟨y, start, h0, fun i j hij ↦ ?_, hy⟩
    obtain ⟨n, hn, hj⟩ := hstep i j hij
    have hn : n ≤ N := hn
    omega

/-- A topologically transitive homeomorphism of an infinite compact metric space with hyperbolic
local product structure has positive topological entropy. -/
theorem coverEntropy_pos [Infinite X] (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] :
    0 < Dynamics.coverEntropy f univ := by
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  exact HasWeakSpecification.coverEntropy_pos_of_isExpansive (T := f.toEquiv)
    hf.hasWeakSpecification hexp hδ

/-- A topologically mixing homeomorphism of a nonempty compact metric space with hyperbolic local
product structure has strong specification. -/
theorem hasStrongSpecification [Nonempty X] (hf : f.HasHyperbolicLocalProductStructure)
    (hmix : IsTopologicallyMixing f) : HasStrongSpecification f := by
  refine hasStrongSpecification_def.2 fun ε hε ↦ ?_
  obtain ⟨α, hα, h⟩ := hf.exists_shadowing_of_transitions hε
  obtain ⟨N, hN⟩ := (hmix.eventually_orbit_transitions hα).exists
  refine ⟨N, fun k x length ↦ ?_⟩
  obtain _ | k := k
  · exact ⟨Classical.arbitrary X, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · obtain ⟨y, start, h0, hstep, hy⟩ := h {N} (fun u z ↦ ⟨N, rfl, hN u z⟩) k x length
    refine ⟨y, start, h0, fun i j hij ↦ ?_, hy⟩
    obtain ⟨n, rfl, hj⟩ := hstep i j hij
    exact hj

/-- A pseudo-orbit that returns to its starting point at the time `P > 0` is shadowed by a point
with `f^[P] y = y`. -/
private theorem exists_isPeriodicPt_shadowing (hf : f.HasHyperbolicLocalProductStructure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, ∀ (ξ : ℕ → X) (P : ℕ), 0 < P → (∀ t, dist (f (ξ t)) (ξ (t + 1)) < α) →
      ξ P = ξ 0 → ∃ y, IsPeriodicPt f P y ∧ ∀ t < P, dist (f^[t] y) (ξ t) < ε := by
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  obtain ⟨α, hα, h⟩ := hf.existsUnique_forall_dist_zpow_le hexp
    (lt_min (half_pos hδ) (half_pos hε)) (by linarith [min_le_left (δ / 2) (ε / 2)])
  refine ⟨α, hα, fun ξ P hP hξ hP0 ↦ ?_⟩
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  obtain ⟨y, hy, huniq⟩ := h (fun n ↦ ξ (n % P).toNat) fun n ↦ by
    have h₀ := Int.emod_nonneg n hP'.ne'
    have h₁ := Int.emod_lt_of_pos n hP'
    have hsucc : (n + 1) % (P : ℤ) = (n % (P : ℤ) + 1) % P := by simp [Int.add_emod]
    have hlt := hξ (n % P).toNat
    rcases (show n % (P : ℤ) + 1 < P ∨ n % (P : ℤ) + 1 = P by omega) with hn | hn
    · rwa [hsucc, Int.emod_eq_of_lt (by omega) hn, Int.toNat_add h₀ zero_le_one]
    · rw [show (n % (P : ℤ)).toNat + 1 = P by omega, hP0] at hlt
      rwa [hsucc, hn, Int.emod_self]
  refine ⟨y, huniq _ fun n ↦ ?_, fun t ht ↦ ?_⟩
  · have := hy (n + P)
    rwa [Int.add_emod_right, ← zpow_iterate_apply] at this
  · have := hy t
    rw [zpow_natCast, coe_pow, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast] at this
    exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))

/-- If each interval `[A i, B i]`, `i ≤ k`, is nonempty and ends before `A (i + 1)`, then it ends
before all later `A j`. -/
private theorem lt_of_segments {k M : ℕ} {A B : ℕ → ℤ} (hAB : ∀ i ≤ k, A i ≤ B i)
    (hBA : ∀ i ≤ k, B i + M < A (i + 1)) (i j : ℕ) (hij : i < j) (hj : j ≤ k + 1) : B i < A j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' := hBA j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · have := ih h (by omega)
      have := hAB j (by omega)
      omega
    · omega

/-- The specification property for segments indexed by natural numbers: the segments start at the
points `z i` at the times `A i` and last until the times `B i`, and the last segment is followed by
a return to `z 0` at the time `A (k + 1)`. -/
private theorem exists_isPeriodicPt_of_segments (hf : f.HasHyperbolicLocalProductStructure)
    (hmix : IsTopologicallyMixing f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (k : ℕ) (z : ℕ → X) (A B : ℕ → ℤ), (∀ i ≤ k, A i ≤ B i) →
      (∀ i ≤ k, B i + M < A (i + 1)) → z (k + 1) = z 0 →
        ∃ y, IsPeriodicPt f (A (k + 1) - A 0).toNat y ∧ ∀ i ≤ k, ∀ t : ℕ, A i + t ≤ B i →
          dist (f^[(A i - A 0).toNat + t] y) (f^[t] (z i)) < ε := by
  obtain ⟨α, hα, hshadow⟩ := hf.exists_isPeriodicPt_shadowing hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hmix.eventually_orbit_transitions (half_pos hα))
  refine ⟨M, fun k z A B hAB hBA hz ↦ ?_⟩
  have hBlast (i : ℕ) (hi : i ≤ k) : B i < A (k + 1) :=
    lt_of_segments hAB hBA i (k + 1) (by omega) le_rfl
  -- glue the segments with the prescribed gaps
  obtain ⟨ξ, start, hξ, h0, hstep, hseg⟩ := exists_pseudoOrbit_of_transitions (half_pos hα)
    (S := fun i ↦ {n | i ≤ k → (n : ℤ) = A (i + 1) - B i - 1})
    (fun i u v ↦ by
      by_cases hi : i ≤ k
      · have := hBA i hi
        exact ⟨(A (i + 1) - B i - 1).toNat, fun _ ↦ Int.toNat_of_nonneg (by omega),
          hM _ (by omega) u v⟩
      · exact ⟨M, fun h ↦ absurd h hi, hM M le_rfl u v⟩)
    z (fun i ↦ if i ≤ k then (B i - A i + 1).toNat else 1) (k + 1)
  rw [mul_div_cancel₀ α two_ne_zero] at hξ
  have hstart (i : ℕ) (hi : i ≤ k + 1) : (start i : ℤ) = A i - A 0 := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      obtain ⟨n, hn, h⟩ := hstep i hi
      have hn : (n : ℤ) = A (i + 1) - B i - 1 := hn (by omega)
      have := hAB i (by omega)
      have := ih (by omega)
      rw [h, ite_eq_left (by omega)]
      omega
  have hlast := hstart (k + 1) le_rfl
  have hAB0 := hAB 0 (Nat.zero_le k)
  have hB0 := hBlast 0 (Nat.zero_le k)
  have hzero : ξ (start (k + 1)) = ξ 0 := by
    have h₁ := hseg (k + 1) le_rfl 0 (by simp)
    have h₂ := hseg 0 (Nat.zero_le _) 0 (by rw [ite_eq_left (Nat.zero_le k)]; omega)
    rw [add_zero, iterate_zero, id_eq] at h₁ h₂
    rw [h₁, hz, ← h₂, h0]
  obtain ⟨y, hyP, hy⟩ := hshadow ξ (start (k + 1)) (by omega) hξ hzero
  refine ⟨y, by rwa [← hlast, Int.toNat_natCast], fun i hi t ht ↦ ?_⟩
  have hsi := hstart i (by omega)
  have := hBlast i hi
  rw [← hsi, Int.toNat_natCast, ← hseg i (by omega) t (by rw [ite_eq_left hi]; omega)]
  exact hy _ (by omega)

/-- **Bowen's specification property.** Let `f` be a topologically mixing homeomorphism of a compact
metric space with hyperbolic local product structure. For every `ε > 0` there is `M` such that for
all points `x 0, …, x k`, all integer intervals `[a i, b i]` separated by gaps longer than `M`, and
every `P` with `b k + M < a 0 + P`, there is a point `y` with `f^[P] y = y` whose orbit follows that
of `x i` within `ε` at all times in `[a i, b i]`. -/
theorem exists_isPeriodicPt_forall_dist_zpow_lt (hf : f.HasHyperbolicLocalProductStructure)
    (hmix : IsTopologicallyMixing f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (k : ℕ) (x : Fin (k + 1) → X) (a b : Fin (k + 1) → ℤ), (∀ i, a i ≤ b i) →
      (∀ i : Fin k, b i.castSucc + M < a i.succ) →
      ∀ P : ℕ, b (Fin.last k) + M < a 0 + P →
        ∃ y, IsPeriodicPt f P y ∧
          ∀ i n, a i ≤ n → n ≤ b i → dist ((f ^ n) y) ((f ^ n) (x i)) < ε := by
  obtain ⟨M, h⟩ := hf.exists_isPeriodicPt_of_segments hmix hε
  refine ⟨M, fun k x a b hab hgap P hP ↦ ?_⟩
  -- extend the data to `ℕ`, with the first segment repeated at the time `a 0 + P`
  obtain ⟨A, hA, hAlast⟩ : ∃ A : ℕ → ℤ, (∀ i : Fin (k + 1), A i = a i) ∧ A (k + 1) = a 0 + P :=
    ⟨fun i ↦ if h : i < k + 1 then a ⟨i, h⟩ else a 0 + P, fun i ↦ dite_eq_left i.isLt, by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℤ, ∀ i : Fin (k + 1), B i = b i :=
    ⟨fun i ↦ if h : i < k + 1 then b ⟨i, h⟩ else 0, fun i ↦ dite_eq_left i.isLt⟩
  obtain ⟨z, hz, hzlast⟩ : ∃ z : ℕ → X, (∀ i : Fin (k + 1), z i = (f ^ a i) (x i)) ∧
      z (k + 1) = (f ^ a 0) (x 0) :=
    ⟨fun i ↦ if h : i < k + 1 then (f ^ a ⟨i, h⟩) (x ⟨i, h⟩) else (f ^ a 0) (x 0),
      fun i ↦ dite_eq_left i.isLt, by simp⟩
  have hA0 : A 0 = a 0 := hA 0
  obtain ⟨y, hyP, hy⟩ := h k z A B
    (fun i hi ↦ (hA ⟨i, by omega⟩).trans_le ((hab _).trans_eq (hB ⟨i, by omega⟩).symm))
    (fun i hi ↦ by
      rcases hi.lt_or_eq with hi | rfl
      · have h₁ := hgap ⟨i, hi⟩
        rw [← hA, ← hB] at h₁
        exact h₁
      · have h₁ : B i = b (Fin.last i) := hB (Fin.last i)
        rw [h₁, hAlast]
        exact hP)
    (hzlast.trans (hz 0).symm)
  rw [hAlast, hA0, add_sub_cancel_left, Int.toNat_natCast] at hyP
  refine ⟨(f ^ (-a 0)) y, ?_, fun i n han hnb ↦ ?_⟩
  · rw [IsPeriodicPt, IsFixedPt, iterate_zpow_apply, add_comm, ← zpow_iterate_apply, hyP.eq]
  · -- the time `n` is the time `t = n - a i` of the `i`-th segment
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = a i + t := ⟨(n - a i).toNat, by omega⟩
    have h₁ := hy i i.is_le t (by rwa [hA, hB])
    have ha : a 0 ≤ a i := (Fin.monotone_iff_le_succ.2 fun j ↦ by
      have := hab j.castSucc
      have := hgap j
      omega) (Fin.zero_le i)
    rw [hz, hA, hA0] at h₁
    have e₁ : (f ^ (a i + t)) ((f ^ (-a 0)) y) = f^[(a i - a 0).toNat + t] y := by
      rw [← zpow_add_apply, show a i + t + -a 0 = (((a i - a 0).toNat + t : ℕ) : ℤ) by omega,
        zpow_natCast, coe_pow]
    have e₂ : (f ^ (a i + t)) (x i) = f^[t] ((f ^ a i) (x i)) := by
      rw [iterate_zpow_apply, add_comm]
    rwa [e₁, e₂]

end HasHyperbolicLocalProductStructure

end Homeomorph
