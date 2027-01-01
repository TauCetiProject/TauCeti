/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Scott.Rank
public import TauCeti.ModelTheory.BackAndForth.AlternationHierarchy
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.ModelTheory.Infinitary.Equiv
import TauCeti.ModelTheory.Scott.AtomicDiagram

/-!
# Ash–Knight and parameterless Scott ranks

This file defines Ash and Knight's rank `ashKnightRank M` (`r(M)`), the least ordinal at which the
asymmetric back-and-forth relation `BFLe` stabilizes for all finite tuples of `M`, and Montalbán's
parameterless Scott rank `parameterlessScottRank M` (`SR_{p-less}(M)`), the least positive ordinal
in the universe of `M` at which every automorphism orbit of `M` is definable by a parameter-free
`Σ^in_α` formula, or `0` if no such ordinal exists (so `0 < parameterlessScottRank M`
distinguishes an attained rank from the `0` fallback, and holds for every countable structure over
any relational language).

It establishes the quantitative comparisons between `ashKnightRank M` and Tau Ceti's
`selfStabilizationOrdinal M` (`r_K(M) = ⨆ orbitRank`, see
`selfStabilizationOrdinal_eq_iSup_orbitRank`):

* `ashKnightRank_le_two_mul_selfStabilizationOrdinal`: `r(M) ≤ 2 · r_K(M)`.
* `selfStabilizationOrdinal_le_omega0_mul_ashKnightRank`: `r_K(M) ≤ ω · r(M)`.
* `selfStabilizationOrdinal_eq_iff_ashKnightRank_eq`: at every limit ordinal `λ` closed under
  left multiplication by `ω`, `r_K(M) = λ ↔ r(M) = λ`.

For countable structures over a relational language, it proves Montalbán's lower bound and, when the
language is also finite, the sharp upper bound:

* `ashKnightRank_le_parameterlessScottRank`: `r(M) ≤ SR_{p-less}(M)`.
* `parameterlessScottRank_le_one_add_ashKnightRank_add_one`: `SR_{p-less}(M) ≤ 1 + r(M) + 1`.
* `parameterlessScottRank_le_ashKnightRank_add_one`: `SR_{p-less}(M) ≤ r(M) + 1` (finite relational
  language).
* `parameterlessScottRank_eq_one_of_sameAtomicType`: `SR_{p-less}(M) = 1` for structures of
  arbitrary cardinality over a finite relational language when atomic-type agreement determines
  automorphism orbits.

All three ranks are isomorphism invariants. For countable structures over any relational language,
`ashKnightRank M`, `selfStabilizationOrdinal M`, and `parameterlessScottRank M` all lie below `ω₁`.

## References

* C. J. Ash and J. Knight, *Computable Structures and the Hyperarithmetical Hierarchy*,
  Elsevier, 2000, Chapter 15.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Definition II.16 and §II.9.
-/

public section

universe u v w w' o

namespace TauCeti

open FirstOrder FirstOrder.Language
open scoped Ordinal

variable {L : Language.{u, v}} [L.IsRelational]
variable (M : Type w) [L.Structure M]

/-- A structure stabilizes for the asymmetric back-and-forth relation `BFLe` at `α` when, for
every tuple length and pair of tuples in `M`, `a ≤_α b` upgrades to `a ≤_β b` for all `β`. -/
def BFLeStabilizes (α : Ordinal.{o}) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → M), BFLe (L := L) α n a b → ∀ β : Ordinal.{o}, BFLe (L := L) β n a b

/-- Unfolding characterization of `BFLeStabilizes`. -/
theorem bfLeStabilizes_def (α : Ordinal.{o}) :
    BFLeStabilizes (L := L) M α ↔
      ∀ (n : ℕ) (a b : Fin n → M),
        BFLe (L := L) α n a b → ∀ β : Ordinal.{o}, BFLe (L := L) β n a b :=
  Iff.rfl

variable {M}

namespace BFLeStabilizes

/-- Tuples related by `BFLe` at a stabilizing level are related by `BFLe` at every ordinal
level. -/
theorem bfLe_of_bfLe {α β : Ordinal.{o}} (h : BFLeStabilizes (L := L) M α) {n : ℕ}
    {a b : Fin n → M} (hab : BFLe (L := L) α n a b) : BFLe (L := L) β n a b :=
  h n a b hab β

/-- At every level above a `BFLe`-stabilizing level, `BFLe` coincides with it. -/
theorem bfLe_iff {α β : Ordinal.{o}} (h : BFLeStabilizes (L := L) M α) (hαβ : α ≤ β) {n : ℕ}
    {a b : Fin n → M} : BFLe (L := L) β n a b ↔ BFLe (L := L) α n a b :=
  ⟨fun hab => hab.mono hαβ, h.bfLe_of_bfLe⟩

/-- `BFLe`-stabilization persists at every higher level. -/
theorem mono {α β : Ordinal.{o}} (h : BFLeStabilizes (L := L) M α) (hαβ : α ≤ β) :
    BFLeStabilizes (L := L) M β :=
  fun n a b hab γ => h n a b (hab.mono hαβ) γ

end BFLeStabilizes

/-- In a countable structure, `BFLe` stabilizes at `α` exactly when `a ≤_α b` implies that an
automorphism carries `a` to `b`. -/
theorem bfLeStabilizes_iff_of_countable [Countable M] {α : Ordinal.{o}} :
    BFLeStabilizes (L := L) M α ↔
      ∀ (n : ℕ) (a b : Fin n → M), BFLe (L := L) α n a b → ∃ σ : M ≃[L] M, σ ∘ a = b := by
  simp only [bfLeStabilizes_def, bfLe_all_iff_exists_equiv_comp_eq]

/-- In a countable structure, `BFLe` stabilizes at `α` exactly when `BFLe α` coincides with lying
in the same automorphism orbit. -/
theorem bfLeStabilizes_iff_eq_orbit_of_countable [Countable M] {α : Ordinal.{o}} :
    BFLeStabilizes (L := L) M α ↔
      ∀ (n : ℕ) (a b : Fin n → M), BFLe (L := L) α n a b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b := by
  rw [bfLeStabilizes_iff_of_countable]
  exact forall₃_congr fun _ a b => ⟨fun h => ⟨h, fun ⟨σ, hσ⟩ => hσ ▸ σ.bfLe α a⟩, fun h => h.1⟩

/-- Internal stabilization of `BFEquiv` at `α` implies `BFLe`-stabilization at `2 * α`. -/
theorem SelfStabilizesCompletely.bfLeStabilizes_two_mul {α : Ordinal.{o}}
    (h : SelfStabilizesCompletely (L := L) M α) :
    BFLeStabilizes (L := L) M (2 * α) :=
  fun _ _ _ hab β => (h.bfEquiv_of_bfEquiv (β := ω * β) hab.bfEquiv_of_two_mul).bfLe

/-- `BFLe`-stabilization at `α` implies internal stabilization of `BFEquiv` at `ω * α`. -/
theorem BFLeStabilizes.selfStabilizesCompletely_omega0_mul {α : Ordinal.{o}}
    (h : BFLeStabilizes (L := L) M α) :
    SelfStabilizesCompletely (L := L) M (ω * α) :=
  (selfStabilizesCompletely_def M _).mpr fun _ _ _ =>
    ⟨fun hab => (h.bfLe_of_bfLe (β := 2 * (ω * α + 1)) hab.bfLe).bfEquiv_of_two_mul,
     fun hab => hab.mono le_self_add⟩

variable (M)

/-- Every structure has a `BFLe`-stabilizing ordinal in its own universe. -/
theorem exists_bfLeStabilizes : ∃ α : Ordinal.{w}, BFLeStabilizes (L := L) M α :=
  ⟨_, (selfStabilizesCompletely_selfStabilizationOrdinal (L := L) M).bfLeStabilizes_two_mul⟩

/-- Ash and Knight's rank `r(M)`: the least ordinal in the universe of `M` at which the
asymmetric back-and-forth relation `BFLe` stabilizes for all finite tuples of `M`. -/
noncomputable def ashKnightRank : Ordinal.{w} :=
  sInf {α | BFLeStabilizes (L := L) M α}

/-- Unfolding lemma for `ashKnightRank`. -/
theorem ashKnightRank_def :
    ashKnightRank (L := L) M = sInf {α | BFLeStabilizes (L := L) M α} :=
  (rfl)

/-- The infimum defining `ashKnightRank` is attained. -/
@[simp]
theorem bfLeStabilizes_ashKnightRank :
    BFLeStabilizes (L := L) M (ashKnightRank (L := L) M) :=
  csInf_mem (s := {α : Ordinal.{w} | BFLeStabilizes (L := L) M α}) (exists_bfLeStabilizes M)

variable {M}

/-- `ashKnightRank` is at most any `BFLe`-stabilizing level. -/
theorem ashKnightRank_le {α : Ordinal.{w}} (h : BFLeStabilizes (L := L) M α) :
    ashKnightRank (L := L) M ≤ α :=
  csInf_le' h

variable (M)

/-- A level stabilizes `BFLe` exactly when it is at least `ashKnightRank M`. -/
theorem ashKnightRank_le_iff {α : Ordinal.{w}} :
    ashKnightRank (L := L) M ≤ α ↔ BFLeStabilizes (L := L) M α :=
  ⟨(bfLeStabilizes_ashKnightRank M).mono, ashKnightRank_le⟩

/-- `r(M) ≤ 2 · r_K(M)`. -/
theorem ashKnightRank_le_two_mul_selfStabilizationOrdinal :
    ashKnightRank (L := L) M ≤ 2 * selfStabilizationOrdinal (L := L) M :=
  ashKnightRank_le
    (selfStabilizesCompletely_selfStabilizationOrdinal (L := L) M).bfLeStabilizes_two_mul

/-- `r_K(M) ≤ ω · r(M)`. -/
theorem selfStabilizationOrdinal_le_omega0_mul_ashKnightRank :
    selfStabilizationOrdinal (L := L) M ≤ ω * ashKnightRank (L := L) M :=
  selfStabilizationOrdinal_le M (bfLeStabilizes_ashKnightRank M).selfStabilizesCompletely_omega0_mul

/-- The Ash–Knight rank of a countable structure is countable. -/
theorem ashKnightRank_lt_omega_one [Countable M] :
    ashKnightRank (L := L) M < ω₁ :=
  (ashKnightRank_le_two_mul_selfStabilizationOrdinal M).trans_lt <|
    Ordinal.isPrincipal_mul_omega 1
      ((Ordinal.natCast_lt_omega0 2).trans Ordinal.omega0_lt_omega_one)
      (selfStabilizationOrdinal_lt_omega_one M)

section LimitComparison

variable {α : Ordinal.{w}} (hα : Order.IsSuccLimit α) (hω : ∀ β < α, ω * β < α)
include hα hω

/-- At any limit ordinal `α` closed under left multiplication by `ω`, `r_K(M) ≤ α ↔ r(M) ≤ α`. -/
theorem selfStabilizationOrdinal_le_iff_ashKnightRank_le :
    selfStabilizationOrdinal (L := L) M ≤ α ↔ ashKnightRank (L := L) M ≤ α := by
  constructor
  · intro h
    have hstab : SelfStabilizesCompletely (L := L) M α := (selfStabilizationOrdinal_le_iff M).mp h
    exact ashKnightRank_le fun _ _ _ hab β =>
      (hstab.bfEquiv_of_bfEquiv (β := ω * β) (hab.bfEquiv_of_isSuccLimit hα)).bfLe
  · intro h
    have hstab : BFLeStabilizes (L := L) M α := (ashKnightRank_le_iff M).mp h
    refine selfStabilizationOrdinal_le M ((selfStabilizesCompletely_def M α).mpr fun n a b => ?_)
    refine ⟨fun hab => ?_, fun hab => hab.mono le_self_add⟩
    have hle : BFLe (L := L) α n a b := (bfEquiv_iff_bfLe_of_isSuccLimit hα hω a b).mp hab
    have hall : ∀ β : Ordinal.{w}, BFEquiv (L := L) β n a b :=
      (bfLe_all_iff_bfEquiv_all a b).mp (hstab n a b hle)
    exact hall (α + 1)

omit hα in
/-- At any ordinal `α` closed under left multiplication by `ω`, `r_K(M) < α ↔ r(M) < α`. -/
theorem selfStabilizationOrdinal_lt_iff_ashKnightRank_lt :
    selfStabilizationOrdinal (L := L) M < α ↔ ashKnightRank (L := L) M < α := by
  constructor
  · intro h
    have h2w : (2 : Ordinal.{w}) ≤ ω := (Ordinal.natCast_lt_omega0 2).le
    refine (ashKnightRank_le_two_mul_selfStabilizationOrdinal M).trans_lt ?_
    exact (mul_le_mul_left h2w _).trans_lt (hω _ h)
  · intro h
    exact (selfStabilizationOrdinal_le_omega0_mul_ashKnightRank M).trans_lt (hω _ h)

/-- At any limit ordinal `α` closed under left multiplication by `ω`, `r_K(M) = α ↔ r(M) = α`. -/
theorem selfStabilizationOrdinal_eq_iff_ashKnightRank_eq :
    selfStabilizationOrdinal (L := L) M = α ↔ ashKnightRank (L := L) M = α := by
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt,
    selfStabilizationOrdinal_le_iff_ashKnightRank_le M hα hω,
    selfStabilizationOrdinal_lt_iff_ashKnightRank_lt M hω]

end LimitComparison

/-! ## Montalbán's parameterless Scott rank -/

section Parameterless

variable {L : Language.{u, v}} (M : Type w) [L.Structure M]

/-- Every automorphism orbit of finite tuples in `M` is definable without parameters by a `Σ^in_α`
formula. -/
def OrbitsDefinableBySigmaInf (α : Ordinal.{o}) : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormulaω Empty n,
    φ.IsSigmaInf α ∧ ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b

/-- Unfolding lemma for `OrbitsDefinableBySigmaInf`. -/
theorem orbitsDefinableBySigmaInf_def (α : Ordinal.{o}) :
    OrbitsDefinableBySigmaInf (L := L) M α ↔
      ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormulaω Empty n,
        φ.IsSigmaInf α ∧ ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b :=
  Iff.rfl

variable {M}

/-- Definability of orbits by `Σ^in_α` formulas persists at every higher level. -/
theorem OrbitsDefinableBySigmaInf.mono {α β : Ordinal.{o}} (hαβ : α ≤ β)
    (h : OrbitsDefinableBySigmaInf (L := L) M α) : OrbitsDefinableBySigmaInf (L := L) M β := by
  intro n a
  obtain ⟨φ, hφ, hdef⟩ := h n a
  exact ⟨φ, hφ.mono hαβ, hdef⟩

variable (M)

/-- Montalbán's parameterless Scott rank `SR_{p-less}(M)`: the least positive ordinal in the
universe of `M` at which every automorphism orbit of finite tuples is definable without parameters
by a `Σ^in_α` formula, or `0` if no such ordinal exists. See `parameterlessScottRank_pos_iff` and
`parameterlessScottRank_eq_zero_iff` to distinguish an attained rank from the `0` fallback. -/
noncomputable def parameterlessScottRank : Ordinal.{w} :=
  sInf {α | 0 < α ∧ OrbitsDefinableBySigmaInf (L := L) M α}

/-- Unfolding lemma for `parameterlessScottRank`. -/
theorem parameterlessScottRank_def :
    parameterlessScottRank (L := L) M =
      sInf {α | 0 < α ∧ OrbitsDefinableBySigmaInf (L := L) M α} :=
  (rfl)

private theorem parameterlessScottRank_mem_of_exists
    (h : ∃ α : Ordinal.{w}, OrbitsDefinableBySigmaInf (L := L) M α) :
    0 < parameterlessScottRank (L := L) M ∧
      OrbitsDefinableBySigmaInf (L := L) M (parameterlessScottRank (L := L) M) :=
  let ⟨α, hα⟩ := h
  csInf_mem (s := {β : Ordinal.{w} | 0 < β ∧ OrbitsDefinableBySigmaInf (L := L) M β})
    ⟨α + 1, lt_of_le_of_lt bot_le (lt_add_one α), hα.mono le_self_add⟩

/-- `parameterlessScottRank M` is positive (attaining its defining infimum rather than taking
the `0` fallback) iff some ordinal in the universe of `M` defines every automorphism orbit by
a parameter-free `Σ^in_α` formula. -/
theorem parameterlessScottRank_pos_iff :
    0 < parameterlessScottRank (L := L) M ↔
      ∃ α : Ordinal.{w}, OrbitsDefinableBySigmaInf (L := L) M α := by
  constructor
  · intro hpos
    by_contra hno
    have hempty :
        {α : Ordinal.{w} | 0 < α ∧ OrbitsDefinableBySigmaInf (L := L) M α} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun α ⟨_, hα⟩ => hno ⟨α, hα⟩
    rw [parameterlessScottRank_def, hempty, Ordinal.sInf_empty] at hpos
    exact lt_irrefl 0 hpos
  · exact fun h => (parameterlessScottRank_mem_of_exists M h).1

/-- `parameterlessScottRank M` takes its `0` fallback iff no ordinal in the universe of `M`
defines every automorphism orbit by a parameter-free `Σ^in_α` formula. -/
theorem parameterlessScottRank_eq_zero_iff :
    parameterlessScottRank (L := L) M = 0 ↔
      ¬ ∃ α : Ordinal.{w}, OrbitsDefinableBySigmaInf (L := L) M α :=
  ⟨fun h => (parameterlessScottRank_pos_iff M).not.mp (by simp [h]),
   fun h => le_antisymm (not_lt.mp ((parameterlessScottRank_pos_iff M).not.mpr h)) bot_le⟩

/-- Whenever `parameterlessScottRank M` is positive, the infimum is attained: every orbit is
`Σ^in`-definable without parameters at `parameterlessScottRank M`. -/
theorem orbitsDefinableBySigmaInf_parameterlessScottRank_of_pos
    (hpos : 0 < parameterlessScottRank (L := L) M) :
    OrbitsDefinableBySigmaInf (L := L) M (parameterlessScottRank (L := L) M) :=
  (parameterlessScottRank_mem_of_exists M ((parameterlessScottRank_pos_iff M).mp hpos)).2

variable {M}

/-- `parameterlessScottRank` is at most any positive level defining all orbits. -/
theorem parameterlessScottRank_le {α : Ordinal.{w}} (hα : 0 < α)
    (h : OrbitsDefinableBySigmaInf (L := L) M α) :
    parameterlessScottRank (L := L) M ≤ α :=
  csInf_le' ⟨hα, h⟩

/-- When `parameterlessScottRank M` is positive, a level is at least
`parameterlessScottRank M` iff it is positive and defines every orbit by a `Σ^in_α`
formula. -/
theorem parameterlessScottRank_le_iff_of_pos (M : Type w) [L.Structure M]
    (hpos : 0 < parameterlessScottRank (L := L) M) {α : Ordinal.{w}} :
    parameterlessScottRank (L := L) M ≤ α ↔
      0 < α ∧ OrbitsDefinableBySigmaInf (L := L) M α :=
  ⟨fun h => ⟨hpos.trans_le h,
      (orbitsDefinableBySigmaInf_parameterlessScottRank_of_pos M hpos).mono h⟩,
   fun ⟨hα, h⟩ => parameterlessScottRank_le hα h⟩

end Parameterless

section ParameterlessRelational

variable {L : Language.{u, v}} [L.IsRelational] {M : Type w} [L.Structure M]

/-- If every orbit is `Σ^in_α`-definable without parameters, then `BFLe` stabilizes at `α`. -/
theorem OrbitsDefinableBySigmaInf.bfLeStabilizes {α : Ordinal.{o}}
    (h : OrbitsDefinableBySigmaInf (L := L) M α) : BFLeStabilizes (L := L) M α := by
  intro n a b hab β
  obtain ⟨φ, hφ, hdef⟩ := h n b
  have hbb : φ.Realize Empty.elim b := (hdef b).mpr ⟨Language.Equiv.refl L M, rfl⟩
  obtain ⟨σ, hσ⟩ := (hdef a).mp (hab.realize_of_isSigmaInf hφ hbb)
  exact hσ ▸ (σ.bfLe (β + 1) b).flip

/-- Whenever `parameterlessScottRank M` is positive (attained), it bounds Ash–Knight's rank
from above: `r(M) ≤ SR_{p-less}(M)`. -/
theorem ashKnightRank_le_parameterlessScottRank_of_pos (M : Type w) [L.Structure M]
    (hpos : 0 < parameterlessScottRank (L := L) M) :
    ashKnightRank (L := L) M ≤ parameterlessScottRank (L := L) M :=
  ashKnightRank_le
    (orbitsDefinableBySigmaInf_parameterlessScottRank_of_pos M hpos).bfLeStabilizes

/-- Over a finite relational language, if atomic-type agreement determines automorphism orbits in
`M`, then every orbit is definable without parameters by a finitary quantifier-free formula
(`Σ^in_0`), regardless of the cardinality of `M`. -/
theorem orbitsDefinableBySigmaInf_zero_of_sameAtomicType [Finite (Σ k, L.Relations k)]
    (h : ∀ (n : ℕ) (a b : Fin n → M),
      SameAtomicType (L := L) a b → ∃ σ : M ≃[L] M, σ ∘ a = b) :
    OrbitsDefinableBySigmaInf (L := L) M (0 : Ordinal.{o}) := by
  intro n a
  refine ⟨(firstOrderAtomicDiagram (L := L) a).toOmega,
    BoundedFormulaInf.isSigmaInf_zero.mpr (isQF_firstOrderAtomicDiagram a).isFinitaryQF_toInf,
    fun b => ?_⟩
  rw [BoundedFormula.realize_toInf, realize_firstOrderAtomicDiagram_iff_sameAtomicType]
  exact ⟨h n a b, fun ⟨σ, hσ⟩ => hσ ▸ (σ.bfLe (0 : Ordinal.{0}) a).sameAtomicType⟩

/-- Over a finite relational language, if atomic-type agreement determines automorphism orbits in
`M`, then `M` has parameterless Scott rank `1`, regardless of the cardinality of `M`. -/
theorem parameterlessScottRank_eq_one_of_sameAtomicType [Finite (Σ k, L.Relations k)]
    (h : ∀ (n : ℕ) (a b : Fin n → M),
      SameAtomicType (L := L) a b → ∃ σ : M ≃[L] M, σ ∘ a = b) :
    parameterlessScottRank (L := L) M = 1 := by
  have h0 : OrbitsDefinableBySigmaInf (L := L) M (0 : Ordinal.{w}) :=
    orbitsDefinableBySigmaInf_zero_of_sameAtomicType h
  have hpos : 0 < parameterlessScottRank (L := L) M :=
    (parameterlessScottRank_pos_iff M).mpr ⟨0, h0⟩
  exact le_antisymm (parameterlessScottRank_le zero_lt_one (h0.mono bot_le))
    (Order.one_le_iff_pos.mpr hpos)

/-- On a countable structure over any relational language, if `BFLe` stabilizes at `α`, then
every orbit is `Σ^in_{1 + α + 1}`-definable without parameters. -/
theorem BFLeStabilizes.orbitsDefinableBySigmaInf_one_add_add_one [Countable M]
    {α : Ordinal.{o}} (h : BFLeStabilizes (L := L) M α) :
    OrbitsDefinableBySigmaInf (L := L) M (1 + α + 1) := by
  intro n a
  obtain ⟨φ, hφ, hdef⟩ := exists_isPiInf_one_add_iff_bfLe (L := L) M α a
  refine ⟨φ, BoundedFormulaInf.IsSigmaInf.of_isPiInf (lt_add_one (1 + α)) hφ, fun b => ?_⟩
  exact (hdef b).trans ((bfLeStabilizes_iff_eq_orbit_of_countable.mp h) n a b)

/-- On a countable structure over a finite relational language, if `BFLe` stabilizes at `α`, then
every orbit is `Σ^in_{α+1}`-definable without parameters. -/
theorem BFLeStabilizes.orbitsDefinableBySigmaInf_add_one [Finite (Σ k, L.Relations k)]
    [Countable M] {α : Ordinal.{o}} (h : BFLeStabilizes (L := L) M α) :
    OrbitsDefinableBySigmaInf (L := L) M (α + 1) := by
  intro n a
  obtain ⟨φ, hφ, hdef⟩ := exists_isPiInf_iff_bfLe (L := L) M α a
  refine ⟨φ, BoundedFormulaInf.IsSigmaInf.of_isPiInf (lt_add_one α) hφ, fun b => ?_⟩
  exact (hdef b).trans ((bfLeStabilizes_iff_eq_orbit_of_countable.mp h) n a b)

section Countable

variable (M) [Countable M]

/-- Every countable structure over a relational language has a positive ordinal at which
all automorphism orbits are `Σ^in_α`-definable without parameters. -/
theorem exists_pos_orbitsDefinableBySigmaInf :
    ∃ α : Ordinal.{w}, 0 < α ∧ OrbitsDefinableBySigmaInf (L := L) M α :=
  ⟨1 + ashKnightRank (L := L) M + 1, lt_of_le_of_lt bot_le (lt_add_one _),
    (bfLeStabilizes_ashKnightRank M).orbitsDefinableBySigmaInf_one_add_add_one⟩

/-- For a countable structure over a relational language, the parameterless Scott rank is
positive. -/
theorem parameterlessScottRank_pos : 0 < parameterlessScottRank (L := L) M :=
  let ⟨α, _, hα⟩ := exists_pos_orbitsDefinableBySigmaInf M
  (parameterlessScottRank_pos_iff M).mpr ⟨α, hα⟩

/-- For a countable structure over a relational language, the parameterless Scott rank is
at least `1`. -/
theorem one_le_parameterlessScottRank : 1 ≤ parameterlessScottRank (L := L) M :=
  Order.one_le_iff_pos.mpr (parameterlessScottRank_pos M)

/-- For a countable structure over a relational language, every orbit is `Σ^in`-definable
at the parameterless Scott rank. -/
@[simp]
theorem orbitsDefinableBySigmaInf_parameterlessScottRank :
    OrbitsDefinableBySigmaInf (L := L) M (parameterlessScottRank (L := L) M) :=
  orbitsDefinableBySigmaInf_parameterlessScottRank_of_pos M (parameterlessScottRank_pos M)

/-- For a countable structure over a relational language, a level is at least
`parameterlessScottRank M` exactly when it is positive and defines every orbit by a `Σ^in_α`
formula. -/
theorem parameterlessScottRank_le_iff {α : Ordinal.{w}} :
    parameterlessScottRank (L := L) M ≤ α ↔ 0 < α ∧ OrbitsDefinableBySigmaInf (L := L) M α :=
  parameterlessScottRank_le_iff_of_pos M (parameterlessScottRank_pos M)

/-- Montalbán's lower bound for a countable structure over a relational language:
`r(M) ≤ SR_{p-less}(M)`. -/
theorem ashKnightRank_le_parameterlessScottRank :
    ashKnightRank (L := L) M ≤ parameterlessScottRank (L := L) M :=
  ashKnightRank_le_parameterlessScottRank_of_pos M (parameterlessScottRank_pos M)

/-- Upper bound for a countable structure over an arbitrary relational language:
`SR_{p-less}(M) ≤ 1 + r(M) + 1`. -/
theorem parameterlessScottRank_le_one_add_ashKnightRank_add_one :
    parameterlessScottRank (L := L) M ≤ 1 + ashKnightRank (L := L) M + 1 :=
  parameterlessScottRank_le (lt_of_le_of_lt bot_le (lt_add_one _))
    (bfLeStabilizes_ashKnightRank M).orbitsDefinableBySigmaInf_one_add_add_one

/-- The parameterless Scott rank of a countable structure over a relational language is
countable. -/
theorem parameterlessScottRank_lt_omega_one :
    parameterlessScottRank (L := L) M < ω₁ :=
  (parameterlessScottRank_le_one_add_ashKnightRank_add_one M).trans_lt <|
    (Cardinal.isSuccLimit_omega 1).add_one_lt <|
      Ordinal.isPrincipal_add_omega 1
        (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)
        (ashKnightRank_lt_omega_one M)

end Countable

section CountableFinite

variable (M) [Finite (Σ k, L.Relations k)] [Countable M]

/-- Montalbán's upper bound for a countable structure over a finite relational language:
`SR_{p-less}(M) ≤ r(M) + 1`. -/
theorem parameterlessScottRank_le_ashKnightRank_add_one :
    parameterlessScottRank (L := L) M ≤ ashKnightRank (L := L) M + 1 :=
  parameterlessScottRank_le (lt_of_le_of_lt bot_le (lt_add_one _))
    (bfLeStabilizes_ashKnightRank M).orbitsDefinableBySigmaInf_add_one

end CountableFinite

end ParameterlessRelational

end TauCeti

namespace FirstOrder.Language.Equiv

open TauCeti

variable {L : Language.{u, v}}
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private theorem orbitsDefinableBySigmaInf_of_equiv {α : Ordinal.{o}}
    (h : OrbitsDefinableBySigmaInf (L := L) M α) (e : M ≃[L] N) :
    OrbitsDefinableBySigmaInf (L := L) N α := by
  intro n a
  obtain ⟨φ, hφ, hdef⟩ := h n (e.symm ∘ a)
  refine ⟨φ, hφ, fun b => ?_⟩
  have hreal : φ.Realize Empty.elim b ↔ φ.Realize Empty.elim (e.symm ∘ b) := by
    have := StrongHomClass.realize_boundedFormulaInf e.symm φ (v := Empty.elim) (xs := b)
    rw [Subsingleton.elim (e.symm ∘ (Empty.elim : Empty → N)) Empty.elim] at this
    exact this.symm
  rw [hreal, hdef]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨e.comp (σ.comp e.symm), ?_⟩
    ext i
    have hi := congrFun hσ i
    simpa only [Function.comp_apply, Equiv.comp_apply, e.apply_symm_apply] using congrArg e hi
  · rintro ⟨τ, hτ⟩
    refine ⟨e.symm.comp (τ.comp e), ?_⟩
    ext i
    have hi := congrFun hτ i
    simpa only [Function.comp_apply, Equiv.comp_apply, e.apply_symm_apply] using
      congrArg e.symm hi

/-- `Σ^in_α`-definability of automorphism orbits is invariant under isomorphism. -/
theorem orbitsDefinableBySigmaInf_iff (e : M ≃[L] N) {α : Ordinal.{o}} :
    OrbitsDefinableBySigmaInf (L := L) M α ↔ OrbitsDefinableBySigmaInf (L := L) N α :=
  ⟨fun h => orbitsDefinableBySigmaInf_of_equiv h e,
   fun h => orbitsDefinableBySigmaInf_of_equiv h e.symm⟩

/-- Montalbán's parameterless Scott rank is an isomorphism invariant. -/
theorem parameterlessScottRank_eq {N : Type w} [L.Structure N] (e : M ≃[L] N) :
    parameterlessScottRank (L := L) M = parameterlessScottRank (L := L) N := by
  simp only [parameterlessScottRank_def, e.orbitsDefinableBySigmaInf_iff]

variable [L.IsRelational]

private theorem bfLeStabilizes_of_equiv {α : Ordinal.{o}}
    (h : BFLeStabilizes (L := L) M α) (e : M ≃[L] N) : BFLeStabilizes (L := L) N α := by
  intro n a b hab β
  have hmid : BFLe (L := L) β n (e.symm ∘ a) (e.symm ∘ b) :=
    h n _ _ ((e.symm.bfLe (α + 1) a).flip.trans (hab.trans (e.symm.bfLe α b))) β
  exact (e.symm.bfLe β a).trans (hmid.trans (e.symm.bfLe (β + 1) b).flip)

/-- `BFLe`-stabilization at a level is invariant under isomorphism. -/
theorem bfLeStabilizes_iff (e : M ≃[L] N) {α : Ordinal.{o}} :
    BFLeStabilizes (L := L) M α ↔ BFLeStabilizes (L := L) N α :=
  ⟨fun h => bfLeStabilizes_of_equiv h e, fun h => bfLeStabilizes_of_equiv h e.symm⟩

/-- Ash–Knight's rank is an isomorphism invariant. -/
theorem ashKnightRank_eq {N : Type w} [L.Structure N] (e : M ≃[L] N) :
    ashKnightRank (L := L) M = ashKnightRank (L := L) N := by
  simp only [ashKnightRank_def, e.bfLeStabilizes_iff]

end FirstOrder.Language.Equiv
