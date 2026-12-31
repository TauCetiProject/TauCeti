/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
import Mathlib.Order.Int.LeastGreatest
import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.Order.Chain
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Vector values in a graded lattice chain

For a nonempty chain of full lattices over a discrete valuation ring stable under nonzero
scalars, the least lattice containing a nonzero vector determines its value. A strictly
decreasing grading then recovers each lattice as the set of vectors of value at least its grade.

## Main results

* `IsChain.exists_isLeast_mem_of_isFullLattice` finds the least member containing a nonzero
  vector by maximizing a length index.
* `IsChain.exists_forall_mem_iff_grade_le` recovers each member as the closed ball at its grade.
  The value at zero is `⊤`.
* `IsChain.exists_forall_mem_iff_grade_le_and_isLeast` also recovers the grade of each member
  as its least vector value when the ambient space is nonzero.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), §§1.8–1.9, pp. 267–268.
* `Submodule.FG.eq_zero_of_forall_mem_ideal_pow_smul` separates a finitely generated
  submodule by powers of the maximal ideal.
* `Submodule.lengthIndex_anti_right`, `Submodule.lengthIndex_add_lengthIndex` and
  `Submodule.lengthIndex_pos_of_lt` compare the indices of full lattices.
* OpenAI Codex assisted with the formalization.
-/

public section

open IsLocalRing Submodule TauCeti
open scoped Pointwise

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module O V] [Module K V]
  [IsScalarTower O K V] {C : Set (fullLattices O K V)}

/-- In a nonempty chain of full lattices over a discrete valuation ring stable under all
nonzero scalars of the fraction field, each nonzero ambient vector belongs to a least member. -/
theorem IsChain.exists_isLeast_mem_of_isFullLattice (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (hs : ∀ a : Kˣ, ∀ L ∈ C, a • L ∈ C) {x : V} (hx : x ≠ 0) :
    ∃ L, IsLeast {M ∈ C | x ∈ (M : Submodule O V)} L := by
  -- One index measures the entire chain. Its upper bound comes from a member excluding x.
  obtain ⟨N, hN⟩ := hne
  obtain ⟨r, hr, hrx⟩ := IsLattice.exists_ne_zero_smul_mem K (N : Submodule O V)
    IsFullLattice.span_eq_top x
  let a := Units.mk0 (algebraMap O K r) ((map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hr)
  let A := a⁻¹ • N
  have hA := hs a⁻¹ N hN
  have hxA : x ∈ (A : Submodule O V) := by
    have ha : a • x = r • x := by
      simp only [a, Units.smul_def, Units.val_mk0, IsScalarTower.algebraMap_smul]
    simp only [A, SubMulAction.val_smul]
    refine (mem_smul_pointwise_iff_exists x a⁻¹ (N : Submodule O V)).2 ⟨r • x, hrx, ?_⟩
    rw [← ha, inv_smul_smul]
  obtain ⟨ϖ, π, hϖ, hπ, _⟩ := exists_units_maximalIdeal_smul_eq O K V
  have hex : ∃ n : ℕ, x ∉ (π ^ n • A : fullLattices O K V).val := by
    by_contra! hall
    refine hx ((IsLattice.fg K (A : Submodule O V)).eq_zero_of_forall_mem_ideal_pow_smul
      (ringJacobson_eq_maximalIdeal O).symm.le fun n ↦ ?_)
    rw [maximalIdeal_pow_smul_eq_units_pow_smul hϖ hπ]
    simpa only [SubMulAction.val_smul] using hall n
  obtain ⟨n, hn⟩ := hex
  let B := π ^ n • A
  have hB := hs (π ^ n) A hA
  let P (z : ℤ) := ∃ L ∈ C, x ∈ (L : Submodule O V) ∧
    lengthIndex (A : Submodule O V) (L : Submodule O V) = z
  have hbdd : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨lengthIndex (A : Submodule O V) (B : Submodule O V), ?_⟩
    rintro z ⟨M, hM, hxM, rfl⟩
    rcases hC.total hB hM with h | h
    · exact lengthIndex_anti_right K _ h
    · exact (hn (h hxM)).elim
  obtain ⟨_, ⟨L, hL, hxL, rfl⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd hbdd ⟨_, A, hA, hxA, rfl⟩
  refine ⟨L, ⟨hL, hxL⟩, ?_⟩
  rintro M ⟨hM, hxM⟩
  rcases hC.total hL hM with h | h
  · exact h
  by_contra hle
  have hlt : (M : Submodule O V) < (L : Submodule O V) := lt_of_le_not_ge h hle
  have hpos := lengthIndex_pos_of_lt K (IsLattice.fg K (L : Submodule O V)) hlt
  have hi := hmax (lengthIndex (A : Submodule O V) (M : Submodule O V)) ⟨M, hM, hxM, rfl⟩
  rw [← lengthIndex_add_lengthIndex K _ (L : Submodule O V) _] at hi
  exact (lt_add_of_pos_right _ hpos).not_ge hi

/-- For a strictly decreasing real grading `c` of a nonempty scalar-stable chain of full
lattices over a discrete valuation ring, there is a function `α` taking zero to `⊤` and each
nonzero vector to the grade of its least containing member. For every member `L`, membership
is equivalent to having value at least `c L`. -/
theorem IsChain.exists_forall_mem_iff_grade_le (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (hs : ∀ a : Kˣ, ∀ L ∈ C, a • L ∈ C)
    (c : fullLattices O K V → ℝ) (hc : StrictAntiOn c C) :
    ∃ α : V → WithTop ℝ, α 0 = ⊤ ∧
      (∀ x ≠ 0, ∃ L, IsLeast {M ∈ C | x ∈ (M : Submodule O V)} L ∧ α x = c L) ∧
      ∀ L ∈ C, ∀ x, x ∈ (L : Submodule O V) ↔ (c L : WithTop ℝ) ≤ α x := by
  classical
  choose L hL using fun (x : V) (hx : x ≠ 0) ↦
    hC.exists_isLeast_mem_of_isFullLattice hne hs hx
  refine ⟨fun x ↦ if hx : x = 0 then ⊤ else ↑(c (L x hx)), dite_eq_left rfl, ?_, ?_⟩
  · exact fun x hx ↦ ⟨L x hx, hL x hx, dite_eq_right hx⟩
  intro M hM x
  by_cases hx : x = 0
  · subst x
    exact iff_of_true (zero_mem _) (by simp)
  simp only [dite_eq_right hx, WithTop.coe_le_coe]
  have hmin := hL x hx
  have hmem : x ∈ (M : Submodule O V) ↔ L x hx ≤ M :=
    ⟨fun hm ↦ hmin.2 ⟨hM, hm⟩, fun h ↦ h hmin.1.2⟩
  simpa only [Function.comp_apply, OrderDual.toDual_le_toDual] using
    hmem.trans (hC.le_iff_le_of_strictMonoOn hc.dual_right hmin.1.1 hM)

variable [Nontrivial V]

/-- In a nonzero space, the values from the least containing members of a nonempty
scalar-stable chain of full lattices recover each lattice as a closed ball. The least
value on that ball is its prescribed grade, for any strictly decreasing real grading. -/
theorem IsChain.exists_forall_mem_iff_grade_le_and_isLeast (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (hs : ∀ a : Kˣ, ∀ L ∈ C, a • L ∈ C)
    (c : fullLattices O K V → ℝ) (hc : StrictAntiOn c C) :
    ∃ α : V → WithTop ℝ, α 0 = ⊤ ∧
      (∀ x ≠ 0, ∃ L, IsLeast {M ∈ C | x ∈ (M : Submodule O V)} L ∧ α x = c L) ∧
      (∀ L ∈ C, ∀ x, x ∈ (L : Submodule O V) ↔ (c L : WithTop ℝ) ≤ α x) ∧
      ∀ L ∈ C, IsLeast (α '' ((L : Submodule O V) : Set V)) (c L : WithTop ℝ) := by
  obtain ⟨α, hzero, hleast, hball⟩ := hC.exists_forall_mem_iff_grade_le hne hs c hc
  refine ⟨α, hzero, hleast, hball, ?_⟩
  intro L hL
  obtain ⟨s, hfin, hgen⟩ := fg_def.mp (IsLattice.fg K (L : Submodule O V))
  have hspan : span O (s \ {0}) = (L : Submodule O V) := by
    rw [span_sdiff_singleton_zero, hgen]
  have hne' : (s \ {0}).Nonempty := by
    refine Set.ne_empty_iff_nonempty.mp fun he ↦ ?_
    have hfull : span K ((L : Submodule O V) : Set V) = ⊤ := IsFullLattice.span_eq_top
    rw [← hspan, span_span_of_tower, he, span_empty] at hfull
    exact bot_ne_top hfull
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image (s \ {0}) α hfin.sdiff hne'
  have hxL : x ∈ (L : Submodule O V) := by
    rw [← hspan]
    exact subset_span hx
  obtain ⟨M, hM, hxα⟩ := hleast x hx.2
  -- The closed ball at the minimum generator value contains the whole lattice.
  have hLM : (L : Submodule O V) ≤ (M : Submodule O V) := by
    rw [← hspan, span_le]
    intro y hy
    apply (hball M hM.1.1 y).mpr
    rw [← hxα]
    exact hmin y hy
  have heq : M = L := le_antisymm (hM.2 ⟨hL, hxL⟩) hLM
  subst M
  refine ⟨⟨x, hxL, hxα⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hball L hL y).mp hy
