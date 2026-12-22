/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CDense
public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.SpectralDecomposition
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.DiscreteQuotient

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Dynamics.LocalProduct.Shadowing
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.Dynamics.PseudoOrbit.Chain
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Spectral decomposition of homeomorphisms with hyperbolic local product structure

Let `f` be a homeomorphism of a compact metric space `X` satisfying Bowen's Axiom A*: `f` has
hyperbolic local product structure (axioms (A2) and (A3)) and its periodic points are dense (axiom
(A1)). Then `X` is a finite disjoint union of nonempty closed sets permuted by `f`, on each of which
the return maps are topologically mixing (`Homeomorph.IsSpectralDecomposition`), and the unstable
sets of the periodic points of a piece are dense in that piece.

The proof works with `ε`-chains, finite pseudo-orbits with errors below `ε`. For an iterate
`g = f^[N]` consider the relation `x ⇝ y` of chain reachability (`TauCeti.ChainReachable`): for
every `ε > 0` there is an `ε`-chain of `g` from `x` to `y`. If two periodic points `p` and `q` are
close, a point of `W^s_δ(p) ∩ W^u_δ(q)` has a backward orbit asymptotic to that of `q` and a forward
orbit asymptotic to that of `p`, so `q ⇝ p`. As the periodic points are dense, all close points are
related, at a scale independent of `N`. So `⇝` is an equivalence relation with finitely many
classes, all open, and the number of classes is bounded in `N`. For an `N` with the largest number
of classes, passing to a multiple of `N` does not change the relation. The classes for this `N` are
the pieces, and shadowing the chains gives mixing.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.exists_isSpectralDecomposition`: existence of the
  spectral decomposition.
* `Homeomorph.IsSpectralDecomposition.isCDenseOn_pow`: for a homeomorphism with hyperbolic local
  product structure, a power `f ^ r` that maps a piece `P i` to itself is C-dense on `P i`
  (`Homeomorph.IsCDenseOn`).

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Section 2: Axiom A*, C-density and the spectral decomposition 2.6–2.7.
-/

public section

open Filter Function Set TauCeti
open scoped Topology

namespace Homeomorph

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Close points are related by chains -/

variable {f : X ≃ₜ X}

/-- For a homeomorphism with hyperbolic local product structure, there are chains of every iterate
between any two periodic points that are close to each other, at a scale that does not depend on the
iterate. -/
private theorem exists_pos_forall_chain_periodicPts (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ e > 0, ∀ N > 0, ∀ p ∈ periodicPts f, ∀ q ∈ periodicPts f, dist p q < e →
      ChainReachable f^[N] q p := by
  obtain ⟨δ, hδ, ρ, ⟨hρ₀, hρ₁⟩, c, -, hs, hu⟩ := hf.contraction
  obtain ⟨e, he, hprod⟩ := hf.inter_nonempty δ hδ
  refine ⟨e, he, fun N hN p ⟨A, hA, hp⟩ q ⟨B, hB, hq⟩ hpq ↦
    chainReachable_iff.2 fun ε hε ↦ ?_⟩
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
  have h₁ : EpsilonChain f^[N] ε q w' := by
    obtain ⟨a, ha, haq⟩ := exists_chainReachable_apply_eq (mem_periodicPts_iterate ⟨B, hB, hq⟩ N)
    refine (ha.epsilonChain hε).step ?_
    rw [haq]
    have hq' : f.symm^[N * (B * (K + 1))] q = q := by
      conv_lhs => rw [← hfix hq]
      exact LeftInverse.iterate f.symm_apply_apply _ q
    calc dist q w' = dist (f.symm^[N * (B * (K + 1))] q) w' := by rw [hq']
      _ ≤ _ := hu hwu _
      _ < ε := (hK _ (hle hB)).2
  have h₂ : EpsilonChain f^[N] ε w' w := by
    have := (chainReachable_iterate f^[N] w' (B * (K + 1))).epsilonChain hε
    rwa [← iterate_mul, (RightInverse.iterate f.apply_symm_apply _ : RightInverse _ _) w] at this
  have h₃ : EpsilonChain f^[N] ε w p := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hA K.succ_pos).ne'
    refine ((chainReachable_iterate f^[N] w m).epsilonChain hε).step ?_
    rw [← iterate_succ_apply' f^[N], ← iterate_mul, ← hm, dist_comm]
    calc dist p (f^[N * (A * (K + 1))] w)
        = dist (f^[N * (A * (K + 1))] p) (f^[N * (A * (K + 1))] w) := by rw [hfix hp]
      _ ≤ _ := hs hws _
      _ < ε := (hK _ (hle hA)).1
  exact h₁.trans (h₂.trans h₃)

/-- If the periodic points are dense, then close to every point `a` there is a periodic point whose
image under `f^[N]` is close to that of `a`. -/
private theorem exists_periodicPts_dist_lt (hper : Dense (periodicPts f)) (N : ℕ) (a : X) {η : ℝ}
    (hη : 0 < η) : ∃ p ∈ periodicPts f, dist a p < η ∧ dist (f^[N] a) (f^[N] p) < η := by
  obtain ⟨p, ⟨hpa, hpN⟩, hp⟩ := hper.inter_open_nonempty
    (Metric.ball a η ∩ f^[N] ⁻¹' Metric.ball (f^[N] a) η)
    (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (f.continuous.iterate N)))
    ⟨a, Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩
  exact ⟨p, hp, Metric.mem_ball'.1 hpa, Metric.mem_ball'.1 hpN⟩

/-- If moreover the periodic points are dense, there are chains of every iterate between any two
points that are close to each other. -/
private theorem exists_pos_forall_chain (hf : f.HasHyperbolicLocalProductStructure)
    (hper : Dense (periodicPts f)) :
    ∃ e > 0, ∀ N > 0, ∀ x y : X, dist x y < e → ChainReachable f^[N] x y := by
  obtain ⟨e, he, h⟩ := exists_pos_forall_chain_periodicPts hf
  refine ⟨e, he, fun N hN x y hxy ↦ chainReachable_iff.2 fun ε hε ↦ ?_⟩
  have hη : 0 < (e - dist x y) / 2 := by linarith
  obtain ⟨p, hp, hpx, hpε⟩ := exists_periodicPts_dist_lt hper N x (lt_min hη hε)
  obtain ⟨q, hq, hqy, -⟩ := exists_periodicPts_dist_lt hper N y (lt_min hη hε)
  rw [lt_min_iff] at hpx hpε hqy
  have hqp : dist q p < e := by
    linarith [dist_triangle4 q y x p, dist_comm x y, dist_comm y q]
  have h₁ : EpsilonChain f^[N] ε x p := ((EpsilonChain.refl _ _ _).step hpε.2).trans
    ((chainReachable_iterate_self (mem_periodicPts_iterate hp N) 1).epsilonChain hε)
  -- the last step goes from the point before `q` in its cycle to `y`
  obtain ⟨a, ha, haq⟩ := exists_chainReachable_apply_eq (mem_periodicPts_iterate hq N)
  exact h₁.trans (((h N hN q hq p hp hqp).epsilonChain hε).trans
    ((ha.epsilonChain hε).step (by rw [haq, dist_comm]; exact hqy.2)))

/-- If close points are joined by chains of `f^[N]`, and the periodic points of `f` are dense, the
relation of being joined by chains is symmetric. -/
private theorem chainReachable_symm (hper : Dense (periodicPts f)) {N : ℕ} {e : ℝ} (he : 0 < e)
    (h : ∀ x y : X, dist x y < e → ChainReachable f^[N] x y) {x y : X}
    (hxy : ChainReachable f^[N] x y) :
    ChainReachable f^[N] y x := by
  -- go back from `f^[N] a` to `a` along the cycle of a nearby periodic point
  have hback (a : X) : ChainReachable f^[N] (f^[N] a) a := by
    obtain ⟨p, hp, hpa, hpe⟩ := exists_periodicPts_dist_lt hper N a he
    exact (h _ _ hpe).trans ((chainReachable_iterate_self (mem_periodicPts_iterate hp N) 1).trans
      (h _ _ (by rwa [dist_comm])))
  have hxy' := hxy.epsilonChain he
  clear hxy
  induction hxy' using EpsilonChain.induction_on with
  | refl => exact .refl _ _
  | step b c _ hbc ih => exact ((h _ _ (by rwa [dist_comm])).trans (hback b)).trans ih

/-! ### The classes of the chain relation -/

variable [CompactSpace X]

/-- Axiom A* gives an iterate `f^[N]` and a discrete quotient of `X` (an equivalence relation with
open classes), invariant under `f`, such that equivalent points are joined by chains of every
iterate `f^[N * k]`, `k > 0`. -/
private theorem exists_discreteQuotient_chain (hf : f.HasHyperbolicLocalProductStructure)
    (hper : Dense (periodicPts f)) :
    ∃ N > 0, ∃ S : DiscreteQuotient X, (∀ x y, S.toSetoid x y ↔ S.toSetoid (f x) (f y)) ∧
      ∀ k > 0, ∀ x y, S.toSetoid x y → ChainReachable f^[N * k] x y := by
  obtain ⟨e, he, h⟩ := exists_pos_forall_chain hf hper
  let S (N : ℕ) (hN : 0 < N) : Setoid X :=
    ⟨ChainReachable f^[N], .refl _, chainReachable_symm hper he (h N hN), .trans⟩
  -- the relation of `S N hN` is `ChainReachable f^[N]`; all conversions below go through `hS`
  have hS (N : ℕ) (hN : 0 < N) (x y : X) : S N hN x y ↔ ChainReachable f^[N] x y := Iff.rfl
  -- the number of classes is bounded by the size of an `e`-net
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).finite_cover_balls he
  have hsurj (N : ℕ) (hN : 0 < N) :
      Surjective fun x : t ↦ (Quotient.mk (S N hN) x : Quotient (S N hN)) := by
    refine Quotient.ind fun y ↦ ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
    exact ⟨⟨x, hx⟩, Quotient.eq.2 ((hS N hN x y).2 (h N hN x y (Metric.mem_ball'.1 hyx)))⟩
  have := ht.1.to_subtype
  have hfin (N : ℕ) (hN : 0 < N) : Finite (Quotient (S N hN)) := .of_surjective _ (hsurj N hN)
  -- an iterate with the largest number of classes
  let C : Set ℕ := {c | ∃ N, ∃ hN : 0 < N, Nat.card (Quotient (S N hN)) = c}
  have hC : BddAbove C := ⟨Nat.card t, by
    rintro _ ⟨N, hN, rfl⟩
    exact Nat.card_le_card_of_surjective _ (hsurj N hN)⟩
  obtain ⟨N, hN, hmax⟩ := Nat.sSup_mem (⟨_, 1, one_pos, rfl⟩ : C.Nonempty) hC
  refine ⟨N, hN, ⟨S N hN, fun x ↦ ?_⟩, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
    fun k hk x y hxy ↦ ?_⟩
  · refine Metric.isOpen_iff.2 fun y hy ↦ ⟨e, he, fun z hz ↦ ?_⟩
    rw [Set.mem_ofPred, hS N hN] at hy ⊢
    exact hy.trans (h N hN y z (by rwa [dist_comm]))
  · rw [hS N hN] at hxy ⊢
    exact ChainReachable.map (CompactSpace.uniformContinuous_of_continuous f.continuous)
      (Function.Commute.iterate_right (.refl _) N) hxy
  · rw [hS N hN] at hxy ⊢
    have hcomm : Function.Commute f.symm f := fun z ↦ by simp
    have := ChainReachable.map (CompactSpace.uniformContinuous_of_continuous f.symm.continuous)
      (hcomm.iterate_right N) hxy
    rwa [f.symm_apply_apply, f.symm_apply_apply] at this
  · -- `f^[N * k]` has at least as many classes as `f^[N]`, hence the same ones
    have hNk : 0 < N * k := Nat.mul_pos hN hk
    let F : Quotient (S (N * k) hNk) → Quotient (S N hN) :=
      Quotient.map id fun a b hab ↦ (hS N hN a b).2 <|
        ChainReachable.of_iterate hk (by rw [← iterate_mul]; exact (hS _ hNk a b).1 hab)
    have hFmk (z : X) : F (Quotient.mk _ z) = Quotient.mk _ z := Quotient.map_mk _ _ z
    have hF : Surjective F := Quotient.ind fun x ↦ ⟨Quotient.mk _ x, hFmk x⟩
    have hcard : Nat.card (Quotient (S (N * k) hNk)) ≤ Nat.card (Quotient (S N hN)) :=
      hmax ▸ le_csSup hC ⟨_, hNk, rfl⟩
    have := hfin (N * k) hNk
    rw [hS N hN] at hxy
    exact (hS _ hNk x y).1 (Quotient.eq.1 ((hF.bijective_of_nat_card_le hcard).1
      (by rw [hFmk, hFmk]; exact Quotient.eq.2 ((hS N hN x y).2 hxy))))

/-! ### Mixing -/

/-- Shadowing of chains: let `p` be a point of an open set `U` fixed by `f^[M]`, `M > 0`. If there
are chains of `f^[M]` from `p` to a point `y` with `f^[j] y` in an open set `V`, then
`f^[M * k + j]` maps some point of `U` into `V` for all large `k`. -/
private theorem eventually_image_iterate_inter_nonempty
    (hf : f.HasHyperbolicLocalProductStructure) {M j : ℕ} (hM : 0 < M) {p y : X}
    (hp : f^[M] p = p) (hpy : ChainReachable f^[M] p y) {U V : Set X} (hU : IsOpen U) (hpU : p ∈ U)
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
  obtain ⟨m, hm⟩ := (hpy.epsilonChain hα).exists_seq_of_isFixedPt hα hp
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨x, hx₀, hxk, hx⟩ := hm k hk
  obtain ⟨z, hz⟩ := hshadow x k hx
  refine ⟨_, mem_image_of_mem _ (hβU (a := z) ?_), ?_⟩
  · simpa [hx₀] using (hz 0 k.zero_le).trans (min_le_left _ _)
  · rw [add_comm, iterate_add_apply, iterate_mul]
    refine hβV (Metric.mem_closedBall.2 ?_)
    simpa only [hxk] using (hz k le_rfl).trans (min_le_right _ _)

namespace HasHyperbolicLocalProductStructure

/-- **Spectral decomposition.** Let `f` be a homeomorphism of a compact metric space `X` with
hyperbolic local product structure and dense periodic points (Bowen's Axiom A*). Then `X` is a
disjoint union of finitely many nonempty closed sets `P i`, permuted by `f`, such that every power
`f ^ r`, `r > 0`, that maps `P i` to itself is topologically mixing on `P i`. -/
theorem exists_isSpectralDecomposition (hf : f.HasHyperbolicLocalProductStructure)
    (hper : Dense (periodicPts f)) :
    ∃ (m : ℕ) (P : Fin m → Set X) (σ : Equiv.Perm (Fin m)), f.IsSpectralDecomposition P σ := by
  obtain ⟨N, hN, S, hfs, hchain⟩ := exists_discreteQuotient_chain hf hper
  suffices h : f.IsSpectralDecomposition (fun i : S ↦ S.proj ⁻¹' {i})
      (Quotient.congr f.toEquiv hfs) from
    ⟨_, _, _, h.reindex (Finite.equivFin S)⟩
  -- the projection semiconjugates `f` to the permutation it induces on the classes
  have hsc : Semiconj S.proj f (Quotient.congr f.toEquiv hfs) :=
    fun x ↦ (Quotient.congr_mk _ hfs x).symm
  refine ⟨inferInstance, fun i ↦ S.isClosed_preimage {i}, fun i ↦ S.proj_surjective i,
    fun i j hij ↦ ?_, ?_, fun i ↦ ?_, fun i r hr hi U V hU hU₀ hV ⟨v, hv, hvi⟩ ↦ ?_⟩
  · exact disjoint_left.2 fun x hxi hxj ↦ hij (hxi.symm.trans hxj)
  · exact eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨_, rfl⟩
  · ext x
    obtain ⟨y, rfl⟩ := f.surjective x
    simp only [f.injective.mem_set_image, mem_preimage, mem_singleton_iff, hsc y,
      EmbeddingLike.apply_eq_iff_eq]
  -- a periodic point `p` of `U ∩ P i`, fixed by `f^[r * D]` with `D = N * Q`
  obtain ⟨p, ⟨hpU, hpi⟩, Q, hQ, hp⟩ :=
    hper.inter_open_nonempty _ (hU.inter (S.isOpen_preimage {i})) hU₀
  have hD : 0 < N * Q := Nat.mul_pos hN hQ
  have hpD : f^[r * (N * Q)] p = p := by
    rw [← mul_assoc]
    exact (hp.const_mul (r * N)).eq
  -- for each residue `j` mod `D`, chains lead from `p` to a point sent into `V` by `f^[r * j]`
  have hres (j : ℕ) : ∀ᶠ k in atTop, (f^[r * (N * Q * k + j)] '' (U ∩ S.proj ⁻¹' {i}) ∩
      V).Nonempty := by
    obtain ⟨y, hy⟩ := (f.surjective.iterate (r * j)) v
    have hyi : S.proj y = i := by
      refine ((Quotient.congr f.toEquiv hfs) ^ (r * j)).injective ?_
      rw [pow_mul, (IsFixedPt.perm_pow hi j).eq, ← pow_mul, Equiv.Perm.coe_pow,
        ← hsc.iterate_right (r * j) y, hy]
      exact hvi
    have hpy : ChainReachable f^[r * (N * Q)] p y := by
      rw [show r * (N * Q) = N * (r * Q) by ring]
      exact hchain _ (Nat.mul_pos hr hQ) p y
        (Quotient.exact (hpi.trans hyi.symm : S.proj p = S.proj y))
    simpa only [mul_add, mul_assoc] using eventually_image_iterate_inter_nonempty hf
      (Nat.mul_pos hr hD) hpD hpy (hU.inter (S.isOpen_preimage {i})) ⟨hpU, hpi⟩ hV (hy.symm ▸ hv)
  have hall : ∀ᶠ k in atTop, ∀ j < N * Q, (f^[r * (N * Q * k + j)] ''
      (U ∩ S.proj ⁻¹' {i}) ∩ V).Nonempty :=
    (eventually_all_finite (finite_lt_nat (N * Q))).2 fun j _ ↦ hres j
  filter_upwards [(Nat.tendsto_div_const_atTop hD.ne').eventually hall] with n hn
  have := hn (n % (N * Q)) (Nat.mod_lt n hD)
  rwa [Nat.div_add_mod] at this

end HasHyperbolicLocalProductStructure

namespace IsSpectralDecomposition

variable {ι : Type*} {P : ι → Set X} {σ : Equiv.Perm ι}

omit [CompactSpace X] in
/-- **C-density.** Let `f` have hyperbolic local product structure and a spectral decomposition, and
let `f^[r]`, `r > 0`, map the piece `P i` to itself. Then `f ^ r` is C-dense on `P i`: the unstable
set of every periodic point of `P i` is dense in `P i`. -/
theorem isCDenseOn_pow (h : f.IsSpectralDecomposition P σ)
    (hf : f.HasHyperbolicLocalProductStructure) {i : ι} {r : ℕ} (hr : 0 < r)
    (hi : MapsTo f^[r] (P i) (P i)) : (f ^ r).IsCDenseOn (P i) := by
  refine isCDenseOn_iff.2 fun p hp hpi ↦ ?_
  simp only [coe_pow, coe_pow_symm] at hp ⊢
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
    rw [iterate_mul]
    exact (hpQ.const_mul n).eq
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
