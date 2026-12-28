/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import TauCeti.NumberTheory.HeckeStacks.ADLV.LeadingIndex
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Viehmann's function `φ_M` for the superbasic isocrystal

Let `K` be a commutative ring with an additive valuation `v : K → ℤ ∪ {∞}`, and let `b σ` be the
superbasic Frobenius `TauCeti.ADLV.superbasicFrobenius m σ ϖ` of `K^h`, which raises leading indices
(`TauCeti.ADLV.leadingIndex`) by `m`. Viehmann labels the stratum of a lattice `M` by the set
`A(M) = TauCeti.ADLV.leadingIndices v M` together with the function `φ_M`, here
`Submodule.superbasicPhi`. For a submodule `M` stable under `b σ` with `A(M)` bounded below, `φ_M`
gives the greatest Frobenius divisibility attained at each leading index and is `⊥` elsewhere. It is
bounded above by `TauCeti.semiModuleJump` and grows by at least one under translation by `h` when
`σ` fixes `ϖ`.

## Main definitions

* `Submodule.superbasicPhi`: the Frobenius divisibility function `φ_M`.

## Main results

* `Submodule.coe_le_superbasicPhi_iff`: if `A(M)` is bounded below, `n ≤ φ_M(a)` exactly
  when some `x ∈ M` of leading index `a` satisfies `b σ(x) ∈ ϖ^n M`, that is, when `a + m` is a
  leading index of `b σ(M) ∩ ϖ^n M` (`Submodule.coe_le_superbasicPhi_iff_add_mem_leadingIndices`).
* `Submodule.superbasicPhi_le_semiModuleJump`: `φ_M` is at most the jump of `A(M)`.
* `Submodule.superbasicPhi_add_one_le`: `φ_M(a) + 1 ≤ φ_M(a + h)` if `σ` fixes `ϖ`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §4.
-/

public section

namespace Submodule

open TauCeti TauCeti.ADLV
open scoped Pointwise

variable {K R : Type*} [CommRing K] [CommSemiring R] [Algebra R K] {h : ℕ} [NeZero h]
  {v : AddValuation K (WithTop ℤ)} {σ : K →+* K} {M : Submodule R (Fin h → K)}
  {ϖ : R} {n m : ℕ} {a : ℤ}

/-- Viehmann's function `φ_M` ([Vie06, §4]). At leading index `a`, take the supremum of those
`n ≥ 0` for which some `x` of that index in `M` has `bσ(x) ∈ ϖ^n M`. An empty or unbounded set
of such `n` gives `⊥`. If `M` is Frobenius-stable and `A(M)` is bounded below, this supremum is
attained on `A(M)`; see `coe_le_superbasicPhi_iff`. -/
noncomputable def superbasicPhi (M : Submodule R (Fin h → K)) (v : AddValuation K (WithTop ℤ))
    (σ : K →+* K) (ϖ : R) (m : ℕ) (a : ℤ) : WithBot ℕ :=
  sSup ((↑) '' {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
    superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M})

theorem superbasicPhi_def : M.superbasicPhi v σ ϖ m a =
    sSup ((↑) '' {n : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
      superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M}) := (rfl)

/-- Outside the leading indices of `M`, Viehmann's function `φ_M` is `⊥`. -/
theorem superbasicPhi_eq_bot_of_notMem (ha : a ∉ leadingIndices v (M : Set (Fin h → K))) :
    M.superbasicPhi v σ ϖ m a = ⊥ := by
  rw [superbasicPhi_def, eq_bot_iff]
  apply csSup_le'
  rintro _ ⟨_, ⟨x, hx, hi, _⟩, rfl⟩
  exact (ha (mem_leadingIndices.mpr ⟨x, hx, hi⟩)).elim

variable (hϖ : v (algebraMap R K ϖ) = 1) (hσ : ∀ c, v (σ c) = v c)
  (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))

include hϖ hσ hbdd

private theorem le_semiModuleJump_of_superbasicFrobenius_mem {x : Fin h → K}
    (hx : leadingIndex v x = a)
    (hdiv : superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M) :
    n ≤ semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a := by
  obtain ⟨y, hy, he⟩ := (mem_smul_pointwise_iff_exists ..).mp hdiv
  have hval : v (algebraMap R K (ϖ ^ n)) = ((n : ℤ) : WithTop ℤ) := by
    simp [v.map_pow, hϖ]
  -- Compare the indices of `ϖ^n y` and `bσ(x)` to recover the index of the quotient `y`.
  have hind := congrArg (leadingIndex v) he
  rw [← IsScalarTower.algebraMap_smul K (ϖ ^ n) y, leadingIndex_smul hval,
    leadingIndex_superbasicFrobenius hσ hϖ, hx] at hind
  have hmem : a + m - n * h ∈ leadingIndices v (M : Set (Fin h → K)) := by
    refine mem_leadingIndices.mpr ⟨y, hy, (WithTop.add_right_inj
      (WithTop.coe_ne_top (a := (h : ℤ) * n))).mp ?_⟩
    rw [hind]
    norm_cast
    simp [mul_comm]
  exact (isGreatest_semiModuleJump (NeZero.pos h) hbdd ⟨n, hmem⟩).2 hmem

/-- Frobenius divisibility cannot exceed the jump of the leading-index set. -/
theorem superbasicPhi_le_semiModuleJump (a : ℤ) (m : ℕ) :
    M.superbasicPhi v σ ϖ m a ≤
      (semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a : WithBot ℕ) := by
  rw [superbasicPhi_def]
  apply csSup_le'
  rintro _ ⟨n, ⟨x, _, hx, hd⟩, rfl⟩
  exact WithBot.coe_le_coe.mpr (le_semiModuleJump_of_superbasicFrobenius_mem hϖ hσ hbdd hx hd)

/-- If `A(M)` is bounded below, the divisibilities attained at `a` form the entire initial
segment up to `φ_M(a)`. A finite value is a maximum even without a stability assumption. -/
theorem coe_le_superbasicPhi_iff : (n : WithBot ℕ) ≤ M.superbasicPhi v σ ϖ m a ↔
    ∃ x ∈ M, leadingIndex v x = a ∧
      superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ n • M := by
  rw [superbasicPhi_def]
  set S := {k : ℕ | ∃ x ∈ M, leadingIndex v x = a ∧
    superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ ϖ ^ k • M} with hS
  have hs : S.Finite := by
    rw [hS]
    apply (Set.finite_Iic (semiModuleJump m h (leadingIndices v (M : Set (Fin h → K))) a)).subset
    rintro k ⟨x, _, hx, hd⟩
    exact le_semiModuleJump_of_superbasicFrobenius_mem hϖ hσ hbdd hx hd
  have hf := hs.image ((↑) : ℕ → WithBot ℕ)
  constructor
  · intro hn
    obtain hne | he := S.eq_empty_or_nonempty.symm
    · obtain ⟨k, hmem, hk⟩ := (hne.image _).csSup_mem hf
      rw [hS, Set.mem_ofPred] at hmem
      obtain ⟨x, hx, hi, hd⟩ := hmem
      rw [← hk] at hn
      exact ⟨x, hx, hi, M.pow_smul_antitone (WithBot.coe_le_coe.mp hn) hd⟩
    · simp [he] at hn
  · intro hn
    apply le_csSup hf.bddAbove
    exact Set.mem_image_of_mem _ (by simpa only [hS, Set.mem_ofPred] using hn)

/-- If `M` is Frobenius-stable and `A(M)` is bounded below, `φ_M` is finite exactly at
its leading indices. -/
@[simp] theorem superbasicPhi_eq_bot_iff
    (hF : ∀ x ∈ M, superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ M) :
    M.superbasicPhi v σ ϖ m a = ⊥ ↔ a ∉ leadingIndices v (M : Set (Fin h → K)) := by
  refine ⟨?_, superbasicPhi_eq_bot_of_notMem⟩
  intro he ha
  obtain ⟨x, hx, hi⟩ := mem_leadingIndices.mp ha
  have hn := (coe_le_superbasicPhi_iff (n := 0) hϖ hσ hbdd).mpr
    ⟨x, hx, hi, by simpa using hF x hx⟩
  simp [he] at hn

/-- If `A(M)` is bounded below, the inequality `n ≤ φ_M(a)` says that `a + m` is a leading index of
`bσ(M) ∩ ϖ^n M`, where `bσ = TauCeti.ADLV.superbasicFrobenius m σ ϖ`. -/
theorem coe_le_superbasicPhi_iff_add_mem_leadingIndices :
    (n : WithBot ℕ) ≤ M.superbasicPhi v σ ϖ m a ↔ a + m ∈ leadingIndices v
      (superbasicFrobenius m σ (algebraMap R K ϖ) '' M ∩ (↑(ϖ ^ n • M) : Set (Fin h → K))) := by
  rw [coe_le_superbasicPhi_iff hϖ hσ hbdd, mem_leadingIndices]
  have hadd (x : Fin h → K) := leadingIndex_superbasicFrobenius_eq_add_iff (m := m) (x := x)
    (a := a) hσ hϖ
  constructor
  · rintro ⟨x, hx, ha, hn⟩
    exact ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, (hadd x).mpr ha⟩
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, ha⟩
    exact ⟨x, hx, (hadd x).mp ha, hn⟩

/-- If `σ` fixes the uniformizer, then `φ_M(a) + 1 ≤ φ_M(a + h)`: Frobenius divisibility
grows by at least one under translation by `h`. -/
theorem superbasicPhi_add_one_le (hfix : σ (algebraMap R K ϖ) = algebraMap R K ϖ)
    (a : ℤ) (m : ℕ) :
    M.superbasicPhi v σ ϖ m a + 1 ≤ M.superbasicPhi v σ ϖ m (a + h) := by
  cases he : M.superbasicPhi v σ ϖ m a with
  | bot => simp
  | coe k =>
    obtain ⟨x, hx, hi, hd⟩ := (coe_le_superbasicPhi_iff hϖ hσ hbdd).mp he.ge
    apply (coe_le_superbasicPhi_iff (n := k + 1) hϖ hσ hbdd).mpr
    refine ⟨ϖ • x, M.smul_mem ϖ hx, ?_, ?_⟩
    · rw [← IsScalarTower.algebraMap_smul K ϖ x, leadingIndex_smul (k := 1) (by simpa using hϖ)]
      simp [hi]
    · have hsmul : superbasicFrobenius m σ (algebraMap R K ϖ) (ϖ • x) =
          ϖ • superbasicFrobenius m σ (algebraMap R K ϖ) x := by
        rw [← IsScalarTower.algebraMap_smul K ϖ x, map_smulₛₗ, hfix, IsScalarTower.algebraMap_smul]
      rw [hsmul, pow_succ', mul_smul]
      exact smul_mem_pointwise_smul _ _ _ hd

end Submodule
