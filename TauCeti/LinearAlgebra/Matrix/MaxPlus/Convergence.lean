/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Cyclicity
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Eventual convergence of max-plus powers

Over an Archimedean ordered field, the powers of an irreducible max-plus matrix with maximum
cycle mean zero eventually equal the spectral projector if and only if the critical cyclicity
is one (`Matrix.eventually_eq_spectralProjector_iff`).

Over the same fields, if every cycle mean of a matrix is strictly negative, each power entry
is eventually at most any prescribed finite threshold
(`Matrix.eventually_mpPow_apply_le_of_forall_cycleMeans_neg`). If the maximum cycle mean is
zero, each finite spectral-projector entry eventually bounds the corresponding power entry
(`Matrix.eventually_mpPow_apply_le_spectralProjector`); if moreover the critical cyclicity is
one, the two entries are eventually equal (`Matrix.eventually_mpPow_apply_eq_spectralProjector`),
irreducible or not.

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
  of (({i | A.IsCriticalNode i} : Set n).piecewise (fun _ _ ↦ ⊥) (fun i j ↦ A i j))

private theorem eraseCriticalRows_apply_of_isCriticalNode [AddCommMonoid R] [LE R]
    {A : Matrix n n (WithBot R)} {i j : n} (hi : A.IsCriticalNode i) :
    eraseCriticalRows A i j = ⊥ := by
  classical
  have hi' : i ∈ ({s | A.IsCriticalNode s} : Set n) := hi
  rw [eraseCriticalRows, of_apply, Set.piecewise_eq_of_mem _ _ _ hi']

private theorem eraseCriticalRows_apply_of_not_isCriticalNode [AddCommMonoid R] [LE R]
    {A : Matrix n n (WithBot R)} {i j : n} (hi : ¬A.IsCriticalNode i) :
    eraseCriticalRows A i j = A i j := by
  classical
  have hi' : i ∉ ({s | A.IsCriticalNode s} : Set n) := hi
  rw [eraseCriticalRows, of_apply, Set.piecewise_eq_of_notMem _ _ _ hi']

section LowerBound

variable [Fintype n] [DecidableEq n] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {A : Matrix n n (WithBot R)}

/-- If the diagonal power entries at `s` are eventually nonnegative, the sum of the two
Kleene-plus entries through `s` bounds the corresponding power entry from below for all large
exponents. -/
theorem eventually_kleenePlus_add_kleenePlus_le_mpPow_of_eventually_apply_self_nonneg
    {s : n} (hs : ∀ᶠ k in atTop, 0 ≤ A.mpPow k s s) (i j : n) :
    ∀ᶠ k in atTop, A.kleenePlus i s + A.kleenePlus s j ≤ A.mpPow k i j := by
  obtain ⟨a, -, -, ha⟩ := A.exists_mpPow_eq_kleenePlus i s
  obtain ⟨b, -, -, hb⟩ := A.exists_mpPow_eq_kleenePlus s j
  rw [← map_add_atTop_eq_nat (a + b), eventually_map]
  filter_upwards [hs] with k hnonneg
  have hloop : A.mpPow a i s ≤ A.mpPow a i s + A.mpPow k s s :=
    le_add_of_nonneg_right hnonneg
  have hprefix : A.kleenePlus i s ≤ A.mpPow (a + k) i s := by
    rw [mpPow_add, mpMul_apply]
    exact ha.symm.le.trans (le_sup_of_le (mem_univ s) hloop)
  rw [← add_assoc, add_comm k a, mpPow_add, mpMul_apply]
  exact le_sup_of_le (mem_univ s) (add_le_add hprefix hb.symm.le)

end LowerBound

variable [Fintype n] [DecidableEq n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A : Matrix n n (WithBot R)}

/-- Over an Archimedean ordered field, if every cycle mean is strictly negative, each max-plus
power entry is eventually at most any prescribed finite threshold. This includes matrices with
no finite closed walk. -/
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
    have hmono : Monotone (fun μ : R ↦ μ + -δ) := monotone_id.add_const (-δ)
    simpa only [add_neg_cancel] using hmono.mem_upperBounds_image hbound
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
    exact (cycleWeight_ne_bot_iff _ _).mp hfin t (eraseCriticalRows_apply_of_isCriticalNode ht)
  have hweight : A.cycleWeight c = ↑((k + 1) • μ) := by
    rw [← hc]
    simp only [cycleWeight_def]
    exact Finset.sum_congr rfl fun t _ ↦
      (eraseCriticalRows_apply_of_not_isCriticalNode (havoid t)).symm
  have hμA : μ ∈ A.cycleMeans := (A.mem_cycleMeans_iff μ).mpr ⟨k, c, hweight⟩
  refine lt_of_le_of_ne (h0 hμA) ?_
  rintro rfl
  have hcrit := isCriticalCycle_of_cycleWeight_eq_nsmul h0 hweight
  exact havoid 0 (isCriticalNode_iff_exists_isCriticalCycle.mpr ⟨k, c, hcrit, 0, rfl⟩)

private theorem mpPow_apply_le_sup_spectralProjector_eraseCriticalRows
    (h0 : IsGreatest A.cycleMeans 0) (k : ℕ) (i j : n) :
    A.mpPow k i j ≤ A.spectralProjector i j ⊔ (eraseCriticalRows A).mpPow k i j := by
  classical
  by_cases h : A.mpPow k i j = ⊥
  · simp [h]
  let := toQuiver A.mpPattern
  obtain ⟨p, hp, hw⟩ := A.exists_mpPattern_path_length_eq_addWeight_eq_mpPow h
  by_cases hvisit : ∃ s ∈ p.vertices, A.IsCriticalNode s
  · obtain ⟨s, hs, hcrit⟩ := hvisit
    obtain ⟨q, r, rfl⟩ := p.exists_eq_comp_of_mem_vertices hs
    apply le_sup_of_le_left
    rw [← hw, Quiver.Path.addWeight_comp]
    exact (add_le_add
      (addWeight_le_kleenePlus_of_isCriticalNode_or_isCriticalNode h0 q (.inr hcrit))
      (addWeight_le_kleenePlus_of_isCriticalNode_or_isCriticalNode h0 r (.inl hcrit))).trans
      (kleenePlus_add_kleenePlus_le_spectralProjector hcrit i j)
  · have hweight : p.addWeight (fun {i j} _ ↦ eraseCriticalRows A i j) =
        p.addWeight (fun {i j} _ ↦ A i j) :=
      p.addWeight_congr_of_mem_vertices fun {x _} _ hx _ ↦
        eraseCriticalRows_apply_of_not_isCriticalNode fun hc ↦ hvisit ⟨x, hx, hc⟩
    apply le_sup_of_le_right
    rw [← hw, ← hweight, ← hp]
    exact (eraseCriticalRows A).addWeight_le_mpPow p

/-- Over an Archimedean ordered field, if the maximum cycle mean is zero, a finite
spectral-projector entry eventually bounds the corresponding max-plus power entry. -/
theorem eventually_mpPow_apply_le_spectralProjector [Archimedean R]
    (h0 : IsGreatest A.cycleMeans 0) (i j : n) (hfin : A.spectralProjector i j ≠ ⊥) :
    ∀ᶠ k in atTop, A.mpPow k i j ≤ A.spectralProjector i j := by
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hfin
  filter_upwards [eventually_mpPow_apply_le_of_forall_cycleMeans_neg
    (cycleMeans_eraseCriticalRows_neg h0.2) i j b] with k hk
  have hk' : (eraseCriticalRows A).mpPow k i j ≤ A.spectralProjector i j := hb ▸ hk
  exact (mpPow_apply_le_sup_spectralProjector_eraseCriticalRows h0 k i j).trans
    (sup_le le_rfl hk')

/-- Over an Archimedean ordered field, if the maximum cycle mean is zero and the critical
cyclicity is one, each finite spectral-projector entry is eventually equal to the corresponding
max-plus power entry. The matrix need not be irreducible. -/
theorem eventually_mpPow_apply_eq_spectralProjector [Archimedean R]
    (h0 : IsGreatest A.cycleMeans 0) (hσ : A.criticalCyclicity = 1) {i j : n}
    (hfin : A.spectralProjector i j ≠ ⊥) :
    ∀ᶠ k in atTop, A.mpPow k i j = A.spectralProjector i j := by
  classical
  have hlower : ∀ᶠ k in atTop, ∀ s : {s // A.IsCriticalNode s},
      A.kleenePlus i s + A.kleenePlus s j ≤ A.mpPow k i j :=
    eventually_all.mpr fun ⟨s, hs⟩ ↦ by
      have hperiod : (criticalPattern A).period s = 1 := Nat.dvd_one.mp
        (hσ ▸ period_criticalPattern_dvd_criticalCyclicity hs)
      have hdiag := eventually_mpPow_period_mul_apply_self_eq_zero h0 hs
      simp only [hperiod, one_mul] at hdiag
      exact eventually_kleenePlus_add_kleenePlus_le_mpPow_of_eventually_apply_self_nonneg
        (hdiag.mono fun _ hk ↦ hk.ge) i j
  filter_upwards [eventually_mpPow_apply_le_spectralProjector h0 i j hfin, hlower] with k hu hl
  exact le_antisymm hu ((A.spectralProjector_apply_le_iff i j _).mpr fun s hs ↦ hl ⟨s, hs⟩)

/-- Over an Archimedean ordered field, the powers of an irreducible max-plus matrix with maximum
cycle mean zero eventually equal the spectral projector exactly when its critical cyclicity is
one. -/
theorem eventually_eq_spectralProjector_iff [Archimedean R]
    (h0 : IsGreatest A.cycleMeans 0) (hA : A.mpPattern.IsIrreducible) :
    (∀ᶠ k in atTop, A.mpPow k = A.spectralProjector) ↔ A.criticalCyclicity = 1 := by
  constructor
  · intro h
    apply Nat.dvd_one.mp
    apply criticalCyclicity_dvd (μ := (0 : R))
    filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with k hk hsucc
    simpa using hsucc.trans hk.symm
  · intro hσ
    exact (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      eventually_mpPow_apply_eq_spectralProjector h0 hσ
        (A.spectralProjector_apply_ne_bot_of_isIrreducible hA i j)).mono
      fun _ h ↦ Matrix.ext h

end Matrix
