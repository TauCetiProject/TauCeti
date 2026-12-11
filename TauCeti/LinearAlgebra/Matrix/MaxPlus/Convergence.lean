/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Cyclicity
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Eventual convergence of max-plus powers

For an irreducible max-plus matrix with maximum cycle mean zero, the powers eventually equal the
spectral projector if and only if the critical cyclicity is one
(`Matrix.eventually_eq_spectralProjector_iff`).

Closed walks of weight zero at a critical node can lengthen walks through that node without
changing their weight. Walks avoiding the critical nodes are controlled by a matrix whose cycle
means are strictly negative. After subtracting a negative upper bound on those means, its powers
are bounded by its Kleene plus. Undoing the shift forces the original powers below every finite
threshold.

## References

* J. van der Woude and G. J. Olsder, *On a proof of the general version of the spectral theorem in
  max-plus algebra*, IEEE CDC, 2005, Special case 5.3, p. 7807.
* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Theorem 3.109, p. 149.
-/

public section

open Filter Finset Set

namespace Matrix

variable {n R : Type*}

open Classical in
/-- Erases outgoing arcs at the critical nodes. Every remaining positive-length closed walk
avoids the critical nodes. -/
private noncomputable def eraseCriticalRows [AddCommMonoid R] [LE R]
    (A : Matrix n n (WithBot R)) : Matrix n n (WithBot R) :=
  of fun i j ↦ if A.IsCriticalNode i then ⊥ else A i j

section LowerBound

variable [Fintype n] [DecidableEq n] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {A : Matrix n n (WithBot R)}

/-- If the diagonal power entries at `s` are eventually nonnegative, the sum of the two
Kleene-plus entries through `s` bounds the corresponding power entry from below for all large
exponents. -/
theorem eventually_kleenePlus_add_kleenePlus_le_mpPow_of_eventually_apply_self_nonneg
    {s : n} (hs : ∀ᶠ k in atTop, 0 ≤ A.mpPow k s s) (i j : n) :
    ∀ᶠ k in atTop, A.kleenePlus i s + A.kleenePlus s j ≤ A.mpPow k i j := by
  have hattain (x y : n) : ∃ k, A.kleenePlus x y ≤ A.mpPow k x y := by
    obtain ⟨k, -, -, w, hw₀, hw₁, hw⟩ := A.exists_walkWeight_eq_kleenePlus x y
    refine ⟨k, ?_⟩
    rw [← hw, mpPow_apply]
    exact le_sup (by simp [hw₀, hw₁])
  obtain ⟨a, ha⟩ := hattain i s
  obtain ⟨b, hb⟩ := hattain s j
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop (a + N + b)] with k hk
  let m := k - (a + b)
  have hm : N ≤ m := by
    dsimp [m]
    omega
  have hlen : k = a + m + b := by
    dsimp [m]
    omega
  have hloop : A.mpPow a i s ≤ A.mpPow a i s + A.mpPow m s s :=
    le_add_of_nonneg_right (hN m hm)
  have hprefix : A.kleenePlus i s ≤ A.mpPow (a + m) i s := by
    rw [mpPow_add, mpMul_apply]
    exact ha.trans (le_sup_of_le (mem_univ s) hloop)
  rw [hlen, mpPow_add, mpMul_apply]
  exact le_sup_of_le (mem_univ s) (add_le_add hprefix hb)

end LowerBound

variable [Fintype n] [DecidableEq n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A : Matrix n n (WithBot R)}

/-- Above any finite threshold, a max-plus power entry can occur only at bounded exponents
if every cycle mean is strictly negative. This includes matrices with no finite closed walk. -/
theorem eventually_mpPow_apply_le_of_forall_cycleMeans_neg [Archimedean R]
    (hA : ∀ μ ∈ A.cycleMeans, μ < 0) (i j : n) (b : R) :
    ∀ᶠ k in atTop, A.mpPow k i j ≤ (b : WithBot R) := by
  obtain ⟨δ, hδ, hbound⟩ : ∃ δ : R, δ < 0 ∧ δ ∈ upperBounds A.cycleMeans := by
    by_cases h : A.cycleMeans.Nonempty
    · obtain ⟨δ, hδ, -⟩ := A.exists_isGreatest_cycleMeans h
      exact ⟨δ, hA δ hδ.1, hδ.2⟩
    · exact ⟨-1, neg_lt_zero.mpr zero_lt_one, fun μ hμ ↦ (h ⟨μ, hμ⟩).elim⟩
  let B := A.map (· + ((-δ : R) : WithBot R))
  have hB : 0 ∈ upperBounds B.cycleMeans := by
    dsimp [B]
    rw [cycleMeans_map_add]
    rintro _ ⟨μ, hμ, rfl⟩
    simpa only [sub_eq_add_neg] using (sub_nonpos.mpr (hbound hμ))
  let c := (B.kleenePlus i j).unbotD 0
  have hc : B.kleenePlus i j ≤ (c : WithBot R) := WithBot.le_coe_unbotD _ _
  have hgrow : Tendsto (fun k : ℕ ↦ k • (-δ)) atTop atTop :=
    tendsto_id.atTop_nsmul_const (neg_pos.mpr hδ)
  filter_upwards [eventually_gt_atTop 0, hgrow.eventually_ge_atTop (c - b)] with k hk hlarge
  have hpow := (B.mpPow_le_kleenePlus (mpPow_succ_apply_self_nonpos hB) hk i j).trans hc
  dsimp [B] at hpow
  rw [mpPow_map_add, map_apply, ← WithBot.coe_nsmul] at hpow
  apply (WithBot.add_le_add_iff_right (z := ((k • (-δ) : R) : WithBot R))
    WithBot.coe_ne_bot).mp
  refine hpow.trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact sub_le_iff_le_add'.mp hlarge

omit [Fintype n] [DecidableEq n] in
private theorem cycleMeans_eraseCriticalRows_neg (h0 : 0 ∈ upperBounds A.cycleMeans)
    (μ : R) (hμ : μ ∈ (eraseCriticalRows A).cycleMeans) : μ < 0 := by
  obtain ⟨k, c, hc⟩ := (mem_cycleMeans_iff _ _).mp hμ
  have hfin : (eraseCriticalRows A).cycleWeight c ≠ ⊥ := hc.trans_ne WithBot.coe_ne_bot
  have havoid (t : Fin (k + 1)) : ¬A.IsCriticalNode (c t) := by
    intro ht
    simpa [eraseCriticalRows, ht] using (cycleWeight_ne_bot_iff _ _).mp hfin t
  have hweight : A.cycleWeight c = ↑((k + 1) • μ) := by
    simpa [cycleWeight_def, eraseCriticalRows, havoid] using hc
  have hμA : μ ∈ A.cycleMeans := (A.mem_cycleMeans_iff μ).mpr ⟨k, c, hweight⟩
  refine lt_of_le_of_ne (h0 hμA) ?_
  rintro rfl
  have hcrit :=
    (isCriticalCycle_iff_cycleWeight_eq_zero ⟨hμA, h0⟩ c).mpr (by simpa using hweight)
  exact havoid 0 (isCriticalNode_iff_exists_isCriticalCycle.mpr ⟨k, c, hcrit, 0, rfl⟩)

section Path

variable [Quiver n]

private theorem addWeight_le_kleenePlus_of_isCriticalEndpoint
    (h0 : IsGreatest A.cycleMeans 0) {i j : n} (p : Quiver.Path i j)
    (hp : A.IsCriticalNode i ∨ A.IsCriticalNode j) :
    p.addWeight (fun {i j} _ ↦ A i j) ≤ A.kleenePlus i j := by
  cases p with
  | nil =>
    have hi := (kleenePlus_apply_self_eq_zero_iff h0 i).mpr (hp.elim id id)
    simp [hi]
  | cons p e =>
    exact (A.addWeight_le_mpPow (p.cons e)).trans
      (A.mpPow_le_kleenePlus (mpPow_succ_apply_self_nonpos h0.2) (by simp) _ _)

end Path

private theorem mpPow_apply_le_sup_spectralProjector_eraseCriticalRows
    (h0 : IsGreatest A.cycleMeans 0) (k : ℕ) (i j : n) :
    A.mpPow k i j ≤ A.spectralProjector i j ⊔ (eraseCriticalRows A).mpPow k i j := by
  classical
  by_cases h : A.mpPow k i j = ⊥
  · simp [h]
  let : Quiver.{0} n := ⟨fun _ _ ↦ PUnit⟩
  obtain ⟨p, hp, hw⟩ := A.exists_path_length_eq_addWeight_eq_mpPow
    (fun _ _ _ ↦ ⟨PUnit.unit⟩) h
  by_cases hvisit : ∃ s ∈ p.vertices, A.IsCriticalNode s
  · obtain ⟨s, hs, hcrit⟩ := hvisit
    obtain ⟨q, r, rfl⟩ := p.exists_eq_comp_of_mem_vertices hs
    apply le_sup_of_le_left
    rw [← hw, Quiver.Path.addWeight_comp, spectralProjector_apply]
    exact le_sup_of_le (mem_filter.mpr ⟨mem_univ s, hcrit⟩)
      (add_le_add (addWeight_le_kleenePlus_of_isCriticalEndpoint h0 q (.inr hcrit))
        (addWeight_le_kleenePlus_of_isCriticalEndpoint h0 r (.inl hcrit)))
  · have hweight : p.addWeight (fun {i j} _ ↦ eraseCriticalRows A i j) =
        p.addWeight (fun {i j} _ ↦ A i j) :=
      p.addWeight_congr_of_mem_vertices fun {x _} _ hx _ ↦ by
        have hnot : ¬A.IsCriticalNode x := fun hc ↦ hvisit ⟨x, hx, hc⟩
        simp [eraseCriticalRows, hnot]
    apply le_sup_of_le_right
    rw [← hw, ← hweight, ← hp]
    exact (eraseCriticalRows A).addWeight_le_mpPow p

private theorem eventually_mpPow_apply_le_spectralProjector [Archimedean R]
    (h0 : IsGreatest A.cycleMeans 0) {i j : n} (hfin : A.spectralProjector i j ≠ ⊥) :
    ∀ᶠ k in atTop, A.mpPow k i j ≤ A.spectralProjector i j := by
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hfin
  filter_upwards [eventually_mpPow_apply_le_of_forall_cycleMeans_neg
    (cycleMeans_eraseCriticalRows_neg h0.2) i j b] with k hk
  have hk' : (eraseCriticalRows A).mpPow k i j ≤ A.spectralProjector i j := hb ▸ hk
  exact (mpPow_apply_le_sup_spectralProjector_eraseCriticalRows h0 k i j).trans
    (sup_le le_rfl hk')

/-- For an irreducible max-plus matrix with maximum cycle mean zero, its powers eventually equal
the spectral projector exactly when its critical cyclicity is one. -/
theorem eventually_eq_spectralProjector_iff [Archimedean R]
    (h0 : IsGreatest A.cycleMeans 0) (hA : A.mpPattern.IsIrreducible) :
    (∀ᶠ k in atTop, A.mpPow k = A.spectralProjector) ↔ A.criticalCyclicity = 1 := by
  classical
  constructor
  · intro h
    apply Nat.dvd_one.mp
    apply criticalCyclicity_dvd (μ := (0 : R))
    filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with k hk hsucc
    simpa using hsucc.trans hk.symm
  · intro hσ
    have hfin (i j : n) : A.spectralProjector i j ≠ ⊥ := by
      obtain ⟨k, c, hc⟩ := (A.mem_cycleMeans_iff 0).mp h0.1
      have hcrit : A.IsCriticalNode (c 0) := isCriticalNode_iff_exists_isCriticalCycle.mpr
        ⟨k, c, (isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mpr (by simpa using hc), 0, rfl⟩
      have hkleene (x y : n) : A.kleenePlus x y ≠ ⊥ := by
        obtain ⟨k, hk, hxy⟩ := (isIrreducible_mpPattern_iff A).mp hA x y
        exact ne_bot_of_le_ne_bot hxy
          (A.mpPow_le_kleenePlus (mpPow_succ_apply_self_nonpos h0.2) hk x y)
      have hle : A.kleenePlus i (c 0) + A.kleenePlus (c 0) j ≤ A.spectralProjector i j := by
        rw [spectralProjector_apply]
        exact le_sup (f := fun s ↦ A.kleenePlus i s + A.kleenePlus s j)
          (mem_filter.mpr ⟨mem_univ (c 0), hcrit⟩)
      exact ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hkleene _ _, hkleene _ _⟩) hle
    have hpoint (i j : n) : ∀ᶠ k in atTop, A.mpPow k i j = A.spectralProjector i j := by
      have hlower : ∀ᶠ k in atTop, ∀ s : {s // A.IsCriticalNode s},
          A.kleenePlus i s + A.kleenePlus s j ≤ A.mpPow k i j :=
        eventually_all.mpr fun ⟨s, hs⟩ ↦ by
          have hperiod : (criticalPattern A).period s = 1 := Nat.dvd_one.mp
            (hσ ▸ period_criticalPattern_dvd_criticalCyclicity hs)
          have hdiag := eventually_mpPow_period_mul_apply_self_eq_zero h0 hs
          simp only [hperiod, one_mul] at hdiag
          exact eventually_kleenePlus_add_kleenePlus_le_mpPow_of_eventually_apply_self_nonneg
            (hdiag.mono fun _ hk ↦ hk.ge) i j
      filter_upwards [eventually_mpPow_apply_le_spectralProjector h0 (hfin i j), hlower]
        with k hu hl
      refine le_antisymm hu ?_
      rw [spectralProjector_apply]
      exact Finset.sup_le fun s hs ↦ hl ⟨s, (mem_filter.mp hs).2⟩
    exact (eventually_all.mpr fun i ↦ eventually_all.mpr (hpoint i)).mono
      fun _ h ↦ Matrix.ext h

end Matrix
