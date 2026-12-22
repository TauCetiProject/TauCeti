/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.SpectralDecomposition
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Dynamics.LocalProduct.Shadowing
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Spectral decomposition of homeomorphisms with hyperbolic local product structure

Let `f` be a homeomorphism of a compact metric space `X` satisfying Bowen's Axiom A*: `f` has
hyperbolic local product structure (axioms (A2) and (A3)) and its periodic points are dense (axiom
(A1)). Then `X` is a finite disjoint union of nonempty closed sets permuted by `f`, on each of which
the return maps are topologically mixing (`Homeomorph.IsSpectralDecomposition`), and the unstable
sets of the periodic points of a piece are dense in that piece.

The proof works with `ε`-chains, finite pseudo-orbits with errors below `ε`. For an iterate
`g = f^[N]` consider the relation `x ⇝ y`: for every `ε > 0` there is an `ε`-chain of `g` from `x`
to `y`. If two periodic points `p` and `q` are close, a point of `W^s_δ(p) ∩ W^u_δ(q)` has a
backward orbit asymptotic to that of `q` and a forward orbit asymptotic to that of `p`, so `q ⇝ p`.
As the periodic points are dense, all close points are related, at a scale independent of `N`.
So `⇝` is an equivalence relation with finitely many classes, all open, and the number of classes
is bounded in `N`. For an `N` with the largest number of classes, passing to a multiple of `N` does
not change the relation. The classes for this `N` are the pieces, and shadowing the chains gives
mixing.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.exists_isSpectralDecomposition`: existence of the
  spectral decomposition.
* `Homeomorph.IsSpectralDecomposition.subset_closure_unstable`: for a homeomorphism with hyperbolic
  local product structure, if `f^[r]` maps a piece `P i` to itself, then for every periodic point
  `p ∈ P i` the points of `P i` whose backward orbit under `f^[r]` is asymptotic to that of `p` are
  dense in `P i`. This is Bowen's C-density.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Section 2: Axiom A*, C-density and the spectral decomposition 2.6–2.7.
-/

public section

open Filter Function Relation Set TauCeti
open scoped Topology

namespace Homeomorph

variable {X : Type*} [MetricSpace X]

/-! ### Chains -/

/-- There is an `ε`-chain of `g` from `x` to `y`: a finite sequence starting at `x` and ending at
`y` in which each point is `ε`-close to the image under `g` of the previous one. -/
private abbrev ChainAt (g : X → X) (ε : ℝ) : X → X → Prop :=
  ReflTransGen fun a b ↦ dist (g a) b < ε

/-- For every `ε > 0` there is an `ε`-chain of `g` from `x` to `y`. -/
private def Chain (g : X → X) (x y : X) : Prop :=
  ∀ ε > 0, ChainAt g ε x y

private theorem Chain.refl (g : X → X) (x : X) : Chain g x x := fun _ _ ↦ .refl

private theorem Chain.trans {g : X → X} {x y z : X} (h₁ : Chain g x y) (h₂ : Chain g y z) :
    Chain g x z := fun ε hε ↦ (h₁ ε hε).trans (h₂ ε hε)

/-- A chain can be extended by one step. -/
private theorem ChainAt.step {g : X → X} {ε : ℝ} {x a b : X} (h : ChainAt g ε x a)
    (hab : dist (g a) b < ε) : ChainAt g ε x b := ReflTransGen.tail h hab

/-- Orbits are chains. -/
private theorem chain_iterate (g : X → X) (x : X) (n : ℕ) : Chain g x (g^[n] x) := by
  intro ε hε
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (by rwa [iterate_succ_apply', dist_self])

/-- A periodic point is reached from its iterates. -/
private theorem chain_iterate_self {g : X → X} {p : X} (hp : p ∈ periodicPts g) (n : ℕ) :
    Chain g (g^[n] p) p := by
  obtain ⟨P, hP, hp⟩ := hp
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_right n hP)
  have h := chain_iterate g (g^[n] p) m
  rwa [← iterate_add_apply, ← hm, (hp.const_mul n).eq] at h

/-- There are chains from a periodic point to the point before it in its cycle. -/
private theorem exists_chain_apply_eq {g : X → X} {p : X} (hp : p ∈ periodicPts g) :
    ∃ a, Chain g p a ∧ g a = p := by
  obtain ⟨P, hP, hp⟩ := hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  exact ⟨g^[m] p, chain_iterate g p m, (iterate_succ_apply' g m p).symm.trans hp⟩

/-- A uniformly continuous map commuting with `g` carries chains to chains. -/
private theorem Chain.map {g h : X → X} (hh : UniformContinuous h) (hgh : Function.Commute h g)
    {x y : X} (hxy : Chain g x y) : Chain g (h x) (h y) := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 hh ε hε
  refine (hxy η hη).lift h fun a b hab ↦ ?_
  change dist (g (h a)) (h b) < ε
  rw [← hgh.eq]
  exact hηε hab

/-- A chain of `g^[k]`, `k > 0`, refines to a chain of `g`. -/
private theorem Chain.of_iterate {g : X → X} {k : ℕ} (hk : 0 < k) {x y : X}
    (h : Chain g^[k] x y) : Chain g x y := by
  intro ε hε
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have hε' := h ε hε
  clear h
  induction hε' with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    refine ih.trans ((chain_iterate g a k ε hε).step ?_)
    rwa [← iterate_succ_apply' g, ← Nat.zero_add k]

/-- A chain starting at a fixed point `p` of `g` is a finite pseudo-orbit, which can be delayed by
any number of steps. -/
private theorem ChainAt.exists_seq {g : X → X} {ε : ℝ} (hε : 0 < ε) {p y : X} (hp : g p = p)
    (h : ChainAt g ε p y) :
    ∃ m, ∀ k ≥ m, ∃ x : ℕ → X, x 0 = p ∧ x k = y ∧ ∀ n < k, dist (g (x n)) (x (n + 1)) < ε := by
  obtain ⟨m, x, hx₀, hxm, hx⟩ : ∃ m, ∃ x : ℕ → X, x 0 = p ∧ x m = y ∧
      ∀ n < m, dist (g (x n)) (x (n + 1)) < ε := by
    induction h with
    | refl => exact ⟨0, fun _ ↦ p, rfl, rfl, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, x, hx₀, hxm, hx⟩ := ih
      refine ⟨m + 1, fun n ↦ if n ≤ m then x n else c, by simpa using hx₀, by simp,
        fun n hn ↦ ?_⟩
      rcases (Nat.lt_succ_iff.1 hn).lt_or_eq with hn | rfl
      · simpa [hn.le, Nat.succ_le_iff.2 hn] using hx n hn
      · simpa [hxm] using hbc
  refine ⟨m, fun k hk ↦ ⟨fun n ↦ x (n - (k - m)), by simpa using hx₀, ?_, fun n hn ↦ ?_⟩⟩
  · simpa [Nat.sub_sub_self hk] using hxm
  · rcases lt_or_ge n (k - m) with h | h
    · simp only [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (Nat.succ_le_iff.2 h), hx₀, hp,
        dist_self, hε]
    · simpa only [Nat.sub_add_comm h] using hx (n - (k - m)) (by omega)

/-! ### Close points are related by chains -/

variable {f : X ≃ₜ X}

/-- A periodic point of `f` is a periodic point of every iterate of `f`. -/
private theorem mem_periodicPts_iterate {p : X} (hp : p ∈ periodicPts f) (N : ℕ) :
    p ∈ periodicPts f^[N] := by
  obtain ⟨P, hP, hp⟩ := hp
  exact ⟨P, hP, hp.iterate N⟩

/-- For a homeomorphism with hyperbolic local product structure, there are chains of every iterate
between any two periodic points that are close to each other, at a scale that does not depend on the
iterate. -/
private theorem exists_pos_forall_chain_periodicPts (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ e > 0, ∀ N > 0, ∀ p ∈ periodicPts f, ∀ q ∈ periodicPts f, dist p q < e →
      Chain f^[N] q p := by
  obtain ⟨δ, hδ, ρ, ⟨hρ₀, hρ₁⟩, c, -, hs, hu⟩ := hf.contraction
  obtain ⟨e, he, hprod⟩ := hf.inter_nonempty δ hδ
  refine ⟨e, he, fun N hN p ⟨A, hA, hp⟩ q ⟨B, hB, hq⟩ hpq ε hε ↦ ?_⟩
  obtain ⟨w, hws, hwu⟩ := hprod hpq
  have hlim (D : ℝ) : ∀ᶠ n : ℕ in atTop, c * ρ ^ n * D < ε := by
    have : Tendsto (fun n : ℕ ↦ c * ρ ^ n * D) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).const_mul c).mul_const D
    exact this.eventually_lt_const hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hlim (dist p w)).and (hlim (dist q w)))
  have hle {P : ℕ} (hP : 0 < P) : K ≤ N * (P * (K + 1)) :=
    calc K ≤ 1 * (1 * (K + 1)) := by omega
      _ ≤ N * (P * (K + 1)) := by gcongr <;> omega
  have hfix {P : ℕ} {z : X} (hz : IsPeriodicPt f P z) : f^[N * (P * (K + 1))] z = z := by
    rw [mul_left_comm]
    exact (hz.mul_const _).eq
  -- from `q` to a point `w'` of the backward orbit of `w`, along the orbit of `w`, and on to `p`
  set w' := f.symm^[N * (B * (K + 1))] w
  have h₁ : ChainAt f^[N] ε q w' := by
    obtain ⟨a, ha, haq⟩ := exists_chain_apply_eq (mem_periodicPts_iterate ⟨B, hB, hq⟩ N)
    refine (ha ε hε).step ?_
    rw [haq]
    have hq' : f.symm^[N * (B * (K + 1))] q = q := by
      conv_lhs => rw [← hfix hq]
      exact LeftInverse.iterate f.symm_apply_apply _ q
    calc dist q w' = dist (f.symm^[N * (B * (K + 1))] q) w' := by rw [hq']
      _ ≤ _ := hu hwu _
      _ < ε := (hK _ (hle hB)).2
  have h₂ : ChainAt f^[N] ε w' w := by
    have := chain_iterate f^[N] w' (B * (K + 1)) ε hε
    rwa [← iterate_mul, (RightInverse.iterate f.apply_symm_apply _ : RightInverse _ _) w] at this
  have h₃ : ChainAt f^[N] ε w p := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hA K.succ_pos).ne'
    refine (chain_iterate f^[N] w m ε hε).step ?_
    rw [← iterate_succ_apply' f^[N], ← iterate_mul, ← hm, dist_comm]
    calc dist p (f^[N * (A * (K + 1))] w)
        = dist (f^[N * (A * (K + 1))] p) (f^[N * (A * (K + 1))] w) := by rw [hfix hp]
      _ ≤ _ := hs hws _
      _ < ε := (hK _ (hle hA)).1
  exact h₁.trans (h₂.trans h₃)

/-- If moreover the periodic points are dense, there are chains of every iterate between any two
points that are close to each other. -/
private theorem exists_pos_forall_chain (hf : f.HasHyperbolicLocalProductStructure)
    (hper : Dense (periodicPts f)) :
    ∃ e > 0, ∀ N > 0, ∀ x y : X, dist x y < e → Chain f^[N] x y := by
  obtain ⟨e, he, h⟩ := exists_pos_forall_chain_periodicPts hf
  refine ⟨e, he, fun N hN x y hxy ε hε ↦ ?_⟩
  have hη : 0 < (e - dist x y) / 2 := by linarith
  obtain ⟨p, ⟨hpx, hpε⟩, hp⟩ := hper.inter_open_nonempty
    (Metric.ball x ((e - dist x y) / 2) ∩ f^[N] ⁻¹' Metric.ball (f^[N] x) ε)
    (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (f.continuous.iterate N)))
    ⟨x, Metric.mem_ball_self hη, Metric.mem_ball_self hε⟩
  obtain ⟨q, ⟨hqy, hqε⟩, hq⟩ := hper.inter_open_nonempty
    (Metric.ball y ((e - dist x y) / 2) ∩ Metric.ball y ε)
    (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨y, Metric.mem_ball_self hη,
      Metric.mem_ball_self hε⟩
  rw [Metric.mem_ball] at hpx hqy hqε
  rw [mem_preimage, Metric.mem_ball'] at hpε
  have hqp : dist q p < e := by
    linarith [dist_triangle4 q y x p, dist_comm x y, dist_comm x p]
  have h₁ : ChainAt f^[N] ε x p := (ChainAt.step .refl hpε).trans
    (chain_iterate_self (mem_periodicPts_iterate hp N) 1 ε hε)
  -- the last step goes from the point before `q` in its cycle to `y`
  obtain ⟨a, ha, haq⟩ := exists_chain_apply_eq (mem_periodicPts_iterate hq N)
  exact h₁.trans ((h N hN q hq p hp hqp ε hε).trans ((ha ε hε).step (haq.symm ▸ hqε)))

/-- If close points are joined by chains of `f^[N]`, and the periodic points of `f` are dense, the
relation of being joined by chains is symmetric. -/
private theorem Chain.symm (hper : Dense (periodicPts f)) {N : ℕ} {e : ℝ} (he : 0 < e)
    (h : ∀ x y : X, dist x y < e → Chain f^[N] x y) {x y : X} (hxy : Chain f^[N] x y) :
    Chain f^[N] y x := by
  -- go back from `f^[N] a` to `a` along the cycle of a nearby periodic point
  have hback (a : X) : Chain f^[N] (f^[N] a) a := by
    obtain ⟨p, ⟨hpa, hpe⟩, hp⟩ := hper.inter_open_nonempty
      (Metric.ball a e ∩ f^[N] ⁻¹' Metric.ball (f^[N] a) e)
      (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (f.continuous.iterate N)))
      ⟨a, Metric.mem_ball_self he, Metric.mem_ball_self he⟩
    exact (h _ _ (Metric.mem_ball'.1 hpe)).trans
      ((chain_iterate_self (mem_periodicPts_iterate hp N) 1).trans (h _ _ hpa))
  have hxy' := hxy e he
  clear hxy
  induction hxy' with
  | refl => exact .refl _ _
  | @tail b c _ hbc ih => exact ((h _ _ (by rwa [dist_comm])).trans (hback b)).trans ih

/-! ### The classes of the chain relation -/

variable [CompactSpace X]

/-- Axiom A* gives an iterate `f^[N]` and an equivalence relation on `X` with open classes, finitely
many, invariant under `f`, such that equivalent points are joined by chains of every iterate
`f^[N * k]`, `k > 0`. -/
private theorem exists_setoid_chain (hf : f.HasHyperbolicLocalProductStructure)
    (hper : Dense (periodicPts f)) :
    ∃ N > 0, ∃ s : Setoid X, Finite (Quotient s) ∧ (∀ x, IsOpen {y | s y x}) ∧
      (∀ x y, s x y ↔ s (f x) (f y)) ∧ ∀ k > 0, ∀ x y, s x y → Chain f^[N * k] x y := by
  obtain ⟨e, he, h⟩ := exists_pos_forall_chain hf hper
  let S (N : ℕ) (hN : 0 < N) : Setoid X :=
    ⟨Chain f^[N], .refl _, .symm hper he (h N hN), .trans⟩
  -- the number of classes is bounded by the size of an `e`-net
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).finite_cover_balls he
  have hsurj (N : ℕ) (hN : 0 < N) :
      Surjective fun x : t ↦ (Quotient.mk (S N hN) x : Quotient (S N hN)) := by
    refine Quotient.ind fun y ↦ ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
    exact ⟨⟨x, hx⟩, Quotient.sound (h N hN x y (Metric.mem_ball'.1 hyx))⟩
  have := ht.1.to_subtype
  have hfin (N : ℕ) (hN : 0 < N) : Finite (Quotient (S N hN)) := .of_surjective _ (hsurj N hN)
  -- an iterate with the largest number of classes
  let C : Set ℕ := {c | ∃ N, ∃ hN : 0 < N, Nat.card (Quotient (S N hN)) = c}
  have hC : BddAbove C := ⟨Nat.card t, by
    rintro _ ⟨N, hN, rfl⟩
    exact Nat.card_le_card_of_surjective _ (hsurj N hN)⟩
  obtain ⟨N, hN, hmax⟩ := Nat.sSup_mem (⟨_, 1, one_pos, rfl⟩ : C.Nonempty) hC
  refine ⟨N, hN, S N hN, hfin N hN, fun x ↦ ?_, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
    fun k hk x y hxy ↦ ?_⟩
  · refine Metric.isOpen_iff.2 fun y hy ↦ ⟨e, he, fun z hz ↦ ?_⟩
    exact (h N hN z y hz).trans hy
  · exact Chain.map (CompactSpace.uniformContinuous_of_continuous f.continuous)
      (Function.Commute.iterate_right (.refl _) N) hxy
  · have hcomm : Function.Commute f.symm f := fun z ↦ by simp
    have := Chain.map (CompactSpace.uniformContinuous_of_continuous f.symm.continuous)
      (hcomm.iterate_right N) hxy
    rwa [f.symm_apply_apply, f.symm_apply_apply] at this
  · -- `f^[N * k]` has at least as many classes as `f^[N]`, hence the same ones
    have hNk : 0 < N * k := Nat.mul_pos hN hk
    let F : Quotient (S (N * k) hNk) → Quotient (S N hN) :=
      Quotient.map id fun a b hab ↦ Chain.of_iterate hk (by rwa [← iterate_mul])
    have hF : Surjective F := Quotient.ind fun x ↦ ⟨Quotient.mk _ x, rfl⟩
    have hcard : Nat.card (Quotient (S (N * k) hNk)) ≤ Nat.card (Quotient (S N hN)) :=
      hmax ▸ le_csSup hC ⟨_, hNk, rfl⟩
    have := hfin (N * k) hNk
    exact Quotient.exact ((hF.bijective_of_nat_card_le hcard).1
      (Quotient.sound hxy : F (Quotient.mk _ x) = F (Quotient.mk _ y)))

/-! ### Mixing -/

/-- Shadowing of chains: let `p` be a point of an open set `U` fixed by `f^[M]`, `M > 0`. If there
are chains of `f^[M]` from `p` to a point `y` with `f^[j] y` in an open set `V`, then
`f^[M * k + j]` maps some point of `U` into `V` for all large `k`. -/
private theorem eventually_image_iterate_inter_nonempty
    (hf : f.HasHyperbolicLocalProductStructure) {M j : ℕ} (hM : 0 < M) {p y : X}
    (hp : f^[M] p = p) (hpy : Chain f^[M] p y) {U V : Set X} (hU : IsOpen U) (hpU : p ∈ U)
    (hV : IsOpen V) (hyV : f^[j] y ∈ V) :
    ∀ᶠ k in atTop, (f^[M * k + j] '' U ∩ V).Nonempty := by
  obtain ⟨β₁, hβ₁, hβU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hpU)
  obtain ⟨β₂, hβ₂, hβV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hV.preimage (f.continuous.iterate j)).mem_nhds hyV)
  have hfM := hf.pow (CompactSpace.uniformContinuous_of_continuous f.continuous)
    (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) hM
  obtain ⟨α, hα, hshadow⟩ := hfM.exists_forall_dist_iterate_le
    (CompactSpace.uniformContinuous_of_continuous (f ^ M).continuous) (lt_min hβ₁ hβ₂)
  simp only [coe_pow] at hshadow
  obtain ⟨m, hm⟩ := ChainAt.exists_seq hα hp (hpy α hα)
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨x, hx₀, hxk, hx⟩ := hm k hk
  obtain ⟨z, hz⟩ := hshadow x k hx
  refine ⟨_, mem_image_of_mem _ (hβU (a := z) ?_), ?_⟩
  · simpa [hx₀] using (hz 0 k.zero_le).trans (min_le_left _ _)
  · rw [add_comm, iterate_add_apply, iterate_mul]
    refine hβV (Metric.mem_closedBall.2 ?_)
    simpa only [hxk] using (hz k le_rfl).trans (min_le_right _ _)

omit [MetricSpace X] [CompactSpace X] in
/-- The powers of the permutation of the classes induced by an equivalence are induced by its
iterates. -/
private theorem quotientCongr_pow_mk {s : Setoid X} (g : X ≃ X) (h : ∀ x y, s x y ↔ s (g x) (g y))
    (r : ℕ) (x : X) : ((Quotient.congr g h) ^ r) (Quotient.mk s x) = Quotient.mk s (g^[r] x) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, iterate_succ_apply']; rfl

namespace HasHyperbolicLocalProductStructure

/-- **Spectral decomposition.** Let `f` be a homeomorphism of a compact metric space `X` with
hyperbolic local product structure and dense periodic points (Bowen's Axiom A*). Then `X` is a
disjoint union of finitely many nonempty closed sets `P i`, permuted by `f`, such that every power
`f ^ r`, `r > 0`, that maps `P i` to itself is topologically mixing on `P i`. -/
theorem exists_isSpectralDecomposition (hf : f.HasHyperbolicLocalProductStructure)
    (hper : Dense (periodicPts f)) :
    ∃ (m : ℕ) (P : Fin m → Set X) (σ : Equiv.Perm (Fin m)), f.IsSpectralDecomposition P σ := by
  obtain ⟨N, hN, s, hfin, hopen, hfs, hchain⟩ := exists_setoid_chain hf hper
  suffices h : f.IsSpectralDecomposition (fun i : Quotient s ↦ {x | Quotient.mk s x = i})
      (Quotient.congr f.toEquiv hfs) from
    ⟨_, _, _, h.reindex (Finite.equivFin (Quotient s))⟩
  have hPopen (i : Quotient s) : IsOpen {x | Quotient.mk s x = i} := by
    induction i using Quotient.ind with
    | _ x => simpa only [Quotient.eq] using hopen x
  refine ⟨hfin, fun i ↦ ?_, fun i ↦ Quotient.exists_rep i, fun i j hij ↦ ?_, ?_, fun i ↦ ?_,
    fun i r hr hi U V hU hU₀ hV ⟨v, hv, hvi⟩ ↦ ?_⟩
  · have : {x | Quotient.mk s x = i}ᶜ = ⋃ j ∈ {j | j ≠ i}, {x | Quotient.mk s x = j} := by
      ext x
      simp
    rw [← isOpen_compl_iff, this]
    exact isOpen_biUnion fun j _ ↦ hPopen j
  · exact disjoint_left.2 fun x hxi hxj ↦ hij (hxi.symm.trans hxj)
  · exact eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨_, rfl⟩
  · ext x
    obtain ⟨y, rfl⟩ := f.surjective x
    rw [f.injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, ← Equiv.apply_eq_iff_eq
      (Quotient.congr f.toEquiv hfs)]
    rfl
  -- a periodic point `p` of `U ∩ P i`, fixed by `f^[r * D]` with `D = N * Q`
  obtain ⟨p, ⟨hpU, hpi⟩, Q, hQ, hp⟩ := hper.inter_open_nonempty _ (hU.inter (hPopen i)) hU₀
  have hD : 0 < N * Q := Nat.mul_pos hN hQ
  have hpD : f^[r * (N * Q)] p = p := by
    rw [← mul_assoc]
    exact (hp.const_mul (r * N)).eq
  -- for each residue `j` mod `D`, chains lead from `p` to a point sent into `V` by `f^[r * j]`
  have hres (j : ℕ) : ∀ᶠ k in atTop, (f^[r * (N * Q * k + j)] '' (U ∩ {x | Quotient.mk s x = i}) ∩
      V).Nonempty := by
    obtain ⟨y, hy⟩ := (f.surjective.iterate (r * j)) v
    have hyi : Quotient.mk s y = i := by
      refine ((Quotient.congr f.toEquiv hfs) ^ (r * j)).injective ?_
      rw [quotientCongr_pow_mk, pow_mul, (IsFixedPt.perm_pow hi j).eq]
      exact (congrArg _ hy).trans hvi
    have hpy : Chain f^[r * (N * Q)] p y := by
      rw [show r * (N * Q) = N * (r * Q) by ring]
      exact hchain _ (Nat.mul_pos hr hQ) p y (Quotient.exact (hpi.trans hyi.symm))
    simpa only [mul_add, mul_assoc] using eventually_image_iterate_inter_nonempty hf
      (Nat.mul_pos hr hD) hpD hpy (hU.inter (hPopen i)) ⟨hpU, hpi⟩ hV (hy.symm ▸ hv)
  have hall : ∀ᶠ k in atTop, ∀ j < N * Q, (f^[r * (N * Q * k + j)] ''
      (U ∩ {x | Quotient.mk s x = i}) ∩ V).Nonempty :=
    (eventually_all_finite (finite_lt_nat (N * Q))).2 fun j _ ↦ hres j
  filter_upwards [(Nat.tendsto_div_const_atTop hD.ne').eventually hall] with n hn
  have := hn (n % (N * Q)) (Nat.mod_lt n hD)
  rwa [Nat.div_add_mod] at this

end HasHyperbolicLocalProductStructure

namespace IsSpectralDecomposition

variable {ι : Type*} {P : ι → Set X} {σ : Equiv.Perm ι}

omit [CompactSpace X] in
/-- **C-density.** Let `f` have hyperbolic local product structure and a spectral decomposition, and
let `f^[r]`, `r > 0`, map the piece `P i` to itself. Then for every periodic point `p ∈ P i` the
points of `P i` whose backward orbit under `f^[r]` is asymptotic to that of `p` are dense in
`P i`. -/
theorem subset_closure_unstable (h : f.IsSpectralDecomposition P σ)
    (hf : f.HasHyperbolicLocalProductStructure) {i : ι} {r : ℕ} (hr : 0 < r)
    (hi : MapsTo f^[r] (P i) (P i)) {p : X} (hp : p ∈ periodicPts f) (hpi : p ∈ P i) :
    P i ⊆ closure {y ∈ P i | Tendsto (fun n : ℕ ↦
      dist ((f.symm^[r])^[n] y) ((f.symm^[r])^[n] p)) atTop (𝓝 0)} := by
  intro x hx
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨δs, hδs, ρ, ⟨hρ₀, hρ₁⟩, c, -, -, hu⟩ := hf.contraction
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 (h.isOpen i) x hx
  -- `u` near `p` is mapped near `x` by an iterate `f^[r * n]` fixing `p`
  set δ := min δs (min (ε / 2) (ε' / 2))
  have hδ : 0 < δ := by positivity
  obtain ⟨e, he, hprod⟩ := hf.inter_nonempty δ hδ
  obtain ⟨Q, hQ, hpQ⟩ := hp
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h.eventually_nonempty i hr (h.mapsTo_iterate_iff.1 hi)
    (Metric.isOpen_ball (x := p) (ε := e)) ⟨p, Metric.mem_ball_self he, hpi⟩
    (Metric.isOpen_ball (x := x) (ε := δ)) ⟨x, Metric.mem_ball_self hδ, hx⟩)
  obtain ⟨_, ⟨u, ⟨hup, -⟩, rfl⟩, hux⟩ := hn (n * Q) (Nat.le_mul_of_pos_right n hQ)
  have hpn : f^[r * (n * Q)] p = p := by
    rw [← mul_assoc]
    exact (hpQ.const_mul (r * n)).eq
  -- the point `w` follows `u` forward in time and `p` backward in time
  obtain ⟨w, hws, hwu⟩ := hprod (Metric.mem_ball.1 hup)
  have hwx : dist (f^[r * (n * Q)] w) x < 2 * δ := by
    linarith [dist_triangle_left (f^[r * (n * Q)] w) x (f^[r * (n * Q)] u),
      mem_localStableSet_iff.1 hws (r * (n * Q)), Metric.mem_ball.1 hux]
  have h2ε : 2 * δ ≤ ε := by
    linarith [(min_le_right δs (min (ε / 2) (ε' / 2))).trans (min_le_left _ _)]
  have h2ε' : 2 * δ ≤ ε' := by
    linarith [(min_le_right δs (min (ε / 2) (ε' / 2))).trans (min_le_right _ _)]
  refine ⟨f^[r * (n * Q)] w, ⟨hball (hwx.trans_le h2ε'), ?_⟩, by
    rw [dist_comm]; exact hwx.trans_le h2ε⟩
  -- shift the time by `n * Q` steps of `f^[r]`
  rw [← tendsto_add_atTop_iff_nat (n * Q)]
  have hback (z : X) (k : ℕ) :
      (f.symm^[r])^[k + n * Q] (f^[r * (n * Q)] z) = f.symm^[r * k] z := by
    rw [iterate_add_apply, ← iterate_mul, ← iterate_mul]
    exact congrArg _ (LeftInverse.iterate f.symm_apply_apply (r * (n * Q)) z)
  refine squeeze_zero (g := fun k : ℕ ↦ c * ρ ^ (r * k) * dist p w) (fun _ ↦ dist_nonneg)
    (fun k ↦ ?_) ?_
  · conv_lhs => rw [← hpn, hback, hback, dist_comm]
    exact hu (localUnstableSet_mono (min_le_left _ _) hwu) (r * k)
  · have : Tendsto (fun k : ℕ ↦ ρ ^ (r * k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).comp
        (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hr) tendsto_id)
    simpa using (this.const_mul c).mul_const (dist p w)

end IsSpectralDecomposition

end Homeomorph
