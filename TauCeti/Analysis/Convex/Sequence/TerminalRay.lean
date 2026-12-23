/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Basic
public import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# Terminal rays of height sequences

`EqAffineFrom` records agreement with a finite affine ray from a given index, without
requiring the index to be the least one. `eqAffineFrom_iff` and `EqAffineFrom.eq` give the
height equation. `eqAffineFrom_iff_finite_and_unitSlope_eq` characterizes agreement using
`unitSlope`, and `EqAffineFrom.eventually_unitSlope_eq`
identifies the eventual slope. `exists_eqAffineFrom_iff_not_bddAbove_and_eventuallyConst_unitSlope`
characterizes the existence of an affine tail for an order-connected finite domain.

`IsTerminalRay h q σ` says that `h` ends in a terminal ray of slope `σ` from `q`: the heights
agree with the affine ray from `q`, and `q` is the least index with this property. Such a ray is
unique (`IsTerminalRay.unique`), every affine tail is the end of one
(`EqAffineFrom.exists_isTerminalRay`), and a sequence with order-connected finite domain ends in a
terminal ray exactly when its domain is unbounded and its unit slopes are eventually constant
(`exists_isTerminalRay_iff_not_bddAbove_and_eventuallyConst_unitSlope`).

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

open scoped Filter

namespace TauCeti

/-- The heights of `h` agree on `n ≥ q` with the finite affine ray of slope `σ`
through the height at `q`. The index `q` need not be the first index of agreement. -/
def EqAffineFrom (h : ℕ → WithTop ℝ) (q : ℕ) (σ : ℝ) : Prop :=
  ∀ n ≥ q, h n = (((h q).untop₀ + σ * ((n : ℝ) - q) : ℝ) : WithTop ℝ)

/-- Agreement with the affine ray from `q` is equivalent to the height equation at every
index at least `q`. This is not a simp lemma: automatic rewriting would erase the named
predicate even when callers want to use the slope and persistence API. -/
theorem eqAffineFrom_iff {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ} :
    EqAffineFrom h q σ ↔
      ∀ n ≥ q, h n = (((h q).untop₀ + σ * ((n : ℝ) - q) : ℝ) : WithTop ℝ) := Iff.rfl

/-- If `h` agrees with its affine ray from `q`, its height at any `n ≥ q` is given by the
ray of slope `σ` through the height at `q`. -/
theorem EqAffineFrom.eq {h : ℕ → WithTop ℝ} {q n : ℕ} {σ : ℝ}
    (haff : EqAffineFrom h q σ) (hn : q ≤ n) :
    h n = (((h q).untop₀ + σ * ((n : ℝ) - q) : ℝ) : WithTop ℝ) :=
  eqAffineFrom_iff.mp haff n hn

/-- A ray of slope `σ` starts at `q` exactly when the heights from `q` onward are
finite and their unit slopes equal `σ`. This does not require convexity. -/
theorem eqAffineFrom_iff_finite_and_unitSlope_eq {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ} :
    EqAffineFrom h q σ ↔ (∀ n ≥ q, h n ≠ ⊤) ∧ (∀ n ≥ q, unitSlope h n = σ) := by
  constructor
  · intro hray
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [hray.eq hn]
      exact WithTop.coe_ne_top
    · have hnext : q ≤ n + 1 := hn.trans n.le_succ
      rw [unitSlope_def, hray.eq hnext, hray.eq hn]
      simp only [WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]
      ring
  · rintro ⟨hfinite, hslope⟩
    refine eqAffineFrom_iff.mpr fun n hn => ?_
    have hsum : ∑ i ∈ Finset.Ico q n, unitSlope h i = σ * ((n : ℝ) - q) := calc
      _ = ∑ _i ∈ Finset.Ico q n, σ :=
        Finset.sum_congr rfl fun i hi => hslope i (Finset.mem_Ico.mp hi).1
      _ = _ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn]
        exact mul_comm _ _
    rw [eq_coe_add_sum_unitSlope (hfinite n hn) hn, hsum]

/-- If the finite affine tail of `h` has slope `σ`, then `unitSlope h` is eventually `σ`. -/
theorem EqAffineFrom.eventually_unitSlope_eq {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ}
    (haff : EqAffineFrom h q σ) : ∀ᶠ n in Filter.atTop, unitSlope h n = σ :=
  Filter.eventually_atTop.mpr ⟨q, (eqAffineFrom_iff_finite_and_unitSlope_eq.mp haff).2⟩

/-- Two finite affine tails of the same sequence have the same slope. -/
theorem EqAffineFrom.slope_unique {h : ℕ → WithTop ℝ} {q q' : ℕ} {σ σ' : ℝ}
    (haff : EqAffineFrom h q σ) (haff' : EqAffineFrom h q' σ') : σ = σ' := by
  obtain ⟨_, hn, hn'⟩ := (haff.eventually_unitSlope_eq.and haff'.eventually_unitSlope_eq).exists
  exact hn.symm.trans hn'

/-- Agreement with a finite affine ray persists from any later index, with the same slope. -/
theorem EqAffineFrom.mono {h : ℕ → WithTop ℝ} {q q' : ℕ} {σ : ℝ}
    (haff : EqAffineFrom h q σ) (hqq' : q ≤ q') : EqAffineFrom h q' σ := by
  obtain ⟨hfinite, hslope⟩ := eqAffineFrom_iff_finite_and_unitSlope_eq.mp haff
  exact eqAffineFrom_iff_finite_and_unitSlope_eq.mpr
    ⟨fun n hn => hfinite n (hqq'.trans hn), fun n hn => hslope n (hqq'.trans hn)⟩

/-- An affine tail starts at `p` exactly when the height at `p` is finite, the unit slope at `p`
is the slope of the tail, and the tail also starts at `p + 1`. -/
theorem eqAffineFrom_iff_add_one {h : ℕ → WithTop ℝ} {p : ℕ} {σ : ℝ} :
    EqAffineFrom h p σ ↔ h p ≠ ⊤ ∧ unitSlope h p = σ ∧ EqAffineFrom h (p + 1) σ := by
  simp only [eqAffineFrom_iff_finite_and_unitSlope_eq]
  constructor
  · rintro ⟨hfinite, hslope⟩
    exact ⟨hfinite p le_rfl, hslope p le_rfl, fun n hn => hfinite n (by omega),
      fun n hn => hslope n (by omega)⟩
  · rintro ⟨hp, hsp, hfinite, hslope⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rcases hn.eq_or_lt with rfl | hn
      exacts [hp, hfinite n hn]
    · rcases hn.eq_or_lt with rfl | hn
      exacts [hsp, hslope n hn]

/-- A sequence with order-connected finite domain has a finite affine tail exactly when
that domain is unbounded and its unit slopes are eventually constant. -/
theorem exists_eqAffineFrom_iff_not_bddAbove_and_eventuallyConst_unitSlope
    {h : ℕ → WithTop ℝ} (hh : Set.OrdConnected {n | h n ≠ ⊤}) :
    (∃ q σ, EqAffineFrom h q σ) ↔
      (¬ BddAbove {n | h n ≠ ⊤}) ∧ Filter.EventuallyConst (unitSlope h) Filter.atTop := by
  constructor
  · rintro ⟨q, σ, hray⟩
    have hfinite := (eqAffineFrom_iff_finite_and_unitSlope_eq.mp hray).1
    have hunbounded : ¬ BddAbove {n | h n ≠ ⊤} := by
      refine not_bddAbove_iff.mpr fun n => ?_
      exact ⟨max q (n + 1), hfinite _ (le_max_left ..), n.lt_succ_self.trans_le (le_max_right ..)⟩
    have hconst : Filter.EventuallyConst (unitSlope h) Filter.atTop :=
      Filter.eventuallyConst_iff_exists_eventuallyEq.mpr ⟨σ, hray.eventually_unitSlope_eq⟩
    exact ⟨hunbounded, hconst⟩
  · rintro ⟨hunbounded, hconst⟩
    obtain ⟨i, hi⟩ := Filter.eventuallyConst_atTop.mp hconst
    obtain ⟨q, hq, hiq⟩ := not_bddAbove_iff.mp hunbounded i
    have hfinite (n : ℕ) (hn : q ≤ n) : h n ≠ ⊤ := by
      obtain ⟨m, hm, hnm⟩ := not_bddAbove_iff.mp hunbounded n
      exact hh.out hq hm ⟨hn, hnm.le⟩
    have hslope (n : ℕ) (hn : q ≤ n) : unitSlope h n = unitSlope h i :=
      hi n (hiq.le.trans hn)
    exact ⟨q, unitSlope h i, eqAffineFrom_iff_finite_and_unitSlope_eq.mpr ⟨hfinite, hslope⟩⟩

/-- The sequence `h` ends in a terminal ray of slope `σ` from `q`: the heights agree with the
affine ray of slope `σ` through the height at `q` from `q` onward, and `q` is the least index
with this property. -/
def IsTerminalRay (h : ℕ → WithTop ℝ) (q : ℕ) (σ : ℝ) : Prop :=
  IsLeast {p | EqAffineFrom h p σ} q

/-- A terminal ray from `q` is an affine tail from `q` that starts no later than any other
affine tail of the same slope. -/
theorem isTerminalRay_iff {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ} :
    IsTerminalRay h q σ ↔ EqAffineFrom h q σ ∧ ∀ p, EqAffineFrom h p σ → q ≤ p := Iff.rfl

/-- A terminal ray agrees with its affine ray from its start. -/
theorem IsTerminalRay.eqAffineFrom {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ}
    (hq : IsTerminalRay h q σ) : EqAffineFrom h q σ :=
  hq.1

/-- A terminal ray starts no later than any affine tail of its slope. -/
theorem IsTerminalRay.le {h : ℕ → WithTop ℝ} {q p : ℕ} {σ : ℝ}
    (hq : IsTerminalRay h q σ) (hp : EqAffineFrom h p σ) : q ≤ p :=
  hq.2 hp

/-- A terminal ray from `0` is an affine tail from `0`. -/
@[simp] theorem isTerminalRay_zero_iff {h : ℕ → WithTop ℝ} {σ : ℝ} :
    IsTerminalRay h 0 σ ↔ EqAffineFrom h 0 σ :=
  ⟨IsTerminalRay.eqAffineFrom, fun h0 => ⟨h0, fun _ _ => Nat.zero_le _⟩⟩

/-- A terminal ray starts at `p + 1` exactly when there is an affine tail of slope `σ` from
`p + 1`, and the unit edge at `p`, if finite, has a different slope. -/
theorem isTerminalRay_add_one_iff {h : ℕ → WithTop ℝ} {p : ℕ} {σ : ℝ} :
    IsTerminalRay h (p + 1) σ ↔ EqAffineFrom h (p + 1) σ ∧ (h p ≠ ⊤ → unitSlope h p ≠ σ) := by
  constructor
  · intro hq
    refine ⟨hq.eqAffineFrom, fun hp hsp => ?_⟩
    have := hq.le (eqAffineFrom_iff_add_one.mpr ⟨hp, hsp, hq.eqAffineFrom⟩)
    omega
  · rintro ⟨hq, hp⟩
    refine ⟨hq, fun k hk => ?_⟩
    by_contra hlt
    obtain ⟨hpf, hsp, -⟩ := eqAffineFrom_iff_add_one.mp (hk.mono (by omega : k ≤ p))
    exact hp hpf hsp

/-- The start and the slope of a terminal ray are unique. -/
theorem IsTerminalRay.unique {h : ℕ → WithTop ℝ} {q q' : ℕ} {σ σ' : ℝ}
    (hq : IsTerminalRay h q σ) (hq' : IsTerminalRay h q' σ') : q = q' ∧ σ = σ' := by
  obtain rfl := hq.eqAffineFrom.slope_unique hq'.eqAffineFrom
  exact ⟨IsLeast.unique hq hq', rfl⟩

/-- Every affine tail is the end of a terminal ray of the same slope, starting no later. -/
theorem EqAffineFrom.exists_isTerminalRay {h : ℕ → WithTop ℝ} {p : ℕ} {σ : ℝ}
    (hp : EqAffineFrom h p σ) : ∃ q ≤ p, IsTerminalRay h q σ := by
  exact ⟨_, Nat.sInf_le hp, Nat.sInf_mem ⟨p, hp⟩, fun _ hk => Nat.sInf_le hk⟩

/-- A sequence with order-connected finite domain ends in a terminal ray exactly when that domain
is unbounded and its unit slopes are eventually constant. The slope of the ray is then the
eventual unit slope (`EqAffineFrom.eventually_unitSlope_eq`). -/
theorem exists_isTerminalRay_iff_not_bddAbove_and_eventuallyConst_unitSlope
    {h : ℕ → WithTop ℝ} (hh : Set.OrdConnected {n | h n ≠ ⊤}) :
    (∃ q σ, IsTerminalRay h q σ) ↔
      (¬ BddAbove {n | h n ≠ ⊤}) ∧ Filter.EventuallyConst (unitSlope h) Filter.atTop := by
  rw [← exists_eqAffineFrom_iff_not_bddAbove_and_eventuallyConst_unitSlope hh]
  constructor
  · rintro ⟨q, σ, hq⟩
    exact ⟨q, σ, hq.eqAffineFrom⟩
  · rintro ⟨p, σ, hp⟩
    obtain ⟨q, -, hq⟩ := hp.exists_isTerminalRay
    exact ⟨q, σ, hq⟩

end TauCeti
