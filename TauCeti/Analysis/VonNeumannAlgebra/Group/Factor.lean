/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.Analysis.VonNeumannAlgebra.Factor
public import TauCeti.Analysis.VonNeumannAlgebra.Group.Subgroup.Basic
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Infinite

/-!
# The center of a group von Neumann algebra and the Murray–von Neumann ICC factor theorem

For a group `Γ` with measurable multiplication and measurable singletons on its counting-measure
space (in particular any discrete group `[DiscreteMeasurableSpace Γ]`, countable or uncountable),
an operator `x ∈ groupVonNeumannAlgebra Γ` is central, that is, lies in
`(groupVonNeumannAlgebra Γ).commutant`, if and only if its Fourier coefficients are constant on
conjugacy classes (`TauCeti.mem_commutant_groupVonNeumannAlgebra_iff_of_mem`).

Comparing conjugacy-invariance with `ℓ²` square-summability yields **Murray and von Neumann's ICC
factor theorem** (`TauCeti.isFactor_groupVonNeumannAlgebra_iff`): `groupVonNeumannAlgebra Γ` is a
factor if and only if every nonidentity conjugacy class of `Γ` is infinite. Both are the case
`H = ⊤` of the description in `TauCeti.Analysis.VonNeumannAlgebra.Group.Subgroup.Basic` of the
relative commutant of the von Neumann subalgebra `L(H)` of a subgroup. Consequently,
nontrivial commutative groups never give factors
(`TauCeti.not_isFactor_groupVonNeumannAlgebra_of_isMulCommutative`), while nonabelian free groups
yield factors (`TauCeti.isFactor_groupVonNeumannAlgebra_of_isFreeGroup`,
`TauCeti.isFactor_groupVonNeumannAlgebra_freeGroup`), which are also finite by
`TauCeti.isFinite_groupVonNeumannAlgebra`. (As further mathematical context, these
infinite-dimensional finite factors are the classical type II₁ free-group factors; type
classification is not formalized here.)

## References

* F. J. Murray and J. von Neumann, *On rings of operators. IV*, Ann. of Math. (2) **44** (1943),
  716–808, Lemma 5.3.4.
* J. Peterson, *Notes on von Neumann Algebras* (2013), Theorem 5.1.6.
* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Proposition 1.3.9.
-/

public section

open MeasureTheory VonNeumannAlgebra
open scoped ENNReal InnerProductSpace

namespace TauCeti

section Center

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]

/-- **Center characterization of `groupVonNeumannAlgebra Γ`.** An operator
`x ∈ groupVonNeumannAlgebra Γ` lies in `(groupVonNeumannAlgebra Γ).commutant` if and only if its
Fourier coefficients are constant on conjugacy classes of `Γ`. -/
theorem mem_commutant_groupVonNeumannAlgebra_iff_of_mem
    {x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)}
    (hx : x ∈ groupVonNeumannAlgebra Γ) :
    x ∈ (groupVonNeumannAlgebra Γ).commutant ↔
      ∀ g h : Γ, IsConj g h → groupVonNeumannCoeff x g = groupVonNeumannCoeff x h := by
  rw [← Subgroup.vonNeumannSubalgebra_top,
    Subgroup.mem_commutant_vonNeumannSubalgebra_iff_of_mem hx]
  refine ⟨fun hx' g h hgh => ?_, fun hconj k _ g => hconj _ _ (isConj_iff.2 ⟨k⁻¹, by group⟩)⟩
  obtain ⟨k, rfl⟩ := isConj_iff.1 hgh
  exact (hx' k (Subgroup.mem_top k) g).symm

/-- The von Neumann subalgebra `L(H)` of a subgroup is a factor if and only if it meets its
commutant in the scalars. -/
theorem _root_.Subgroup.isFactor_vonNeumannSubalgebra_iff (H : Subgroup Γ) :
    H.vonNeumannSubalgebra.IsFactor ↔
      H.vonNeumannSubalgebra.commutant ⊓ H.vonNeumannSubalgebra = ⊥ := by
  rw [isFactor_iff_inf_commutant_eq_bot, inf_comm,
    and_iff_right L2.instNontrivialLpCount]

variable (Γ) in
/-- **The ICC factor theorem** (Murray–von Neumann). When singletons in `Γ` are measurable,
`groupVonNeumannAlgebra Γ` is a factor if and only if every conjugacy class of `Γ` other than `{1}`
is infinite. No countability of `Γ` is assumed. -/
theorem isFactor_groupVonNeumannAlgebra_iff :
    (groupVonNeumannAlgebra Γ).IsFactor ↔ ∀ g : Γ, g ≠ 1 → {h : Γ | IsConj g h}.Infinite := by
  have horbit (g : Γ) : (Set.range fun h : (⊤ : Subgroup Γ) => (h : Γ) * g * (h : Γ)⁻¹) =
      {h : Γ | IsConj g h} := by
    ext k
    simp [isConj_iff]
  rw [← Subgroup.vonNeumannSubalgebra_top, Subgroup.isFactor_vonNeumannSubalgebra_iff,
    Subgroup.vonNeumannSubalgebra_top]
  simpa only [Subgroup.vonNeumannSubalgebra_top, horbit] using
    (⊤ : Subgroup Γ).commutant_vonNeumannSubalgebra_inf_eq_bot_iff

end Center

/-! ### Abelian and free-group corollaries -/

/-- For a nontrivial commutative group with measurable singletons, `groupVonNeumannAlgebra Γ` is
not a factor. -/
theorem not_isFactor_groupVonNeumannAlgebra_of_isMulCommutative (Γ : Type*) [Group Γ]
    [Nontrivial Γ] [IsMulCommutative Γ] [MeasurableSpace Γ] [MeasurableMul Γ]
    [MeasurableSingletonClass Γ] :
    ¬ (groupVonNeumannAlgebra Γ).IsFactor := by
  rw [isFactor_groupVonNeumannAlgebra_iff]
  push Not
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  refine ⟨g, hg, (Set.finite_singleton g).subset fun h hh => ?_⟩
  obtain ⟨k, rfl⟩ := isConj_iff.1 hh
  rw [Set.mem_singleton_iff, isMulCommutative_iff.1 ‹_› k g]
  group

/-- For a nonabelian free group with measurable singletons, `groupVonNeumannAlgebra Γ` is a
factor. -/
theorem isFactor_groupVonNeumannAlgebra_of_isFreeGroup (Γ : Type*) [Group Γ] [IsFreeGroup Γ]
    [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]
    (h : ¬ IsMulCommutative Γ) :
    (groupVonNeumannAlgebra Γ).IsFactor :=
  (isFactor_groupVonNeumannAlgebra_iff Γ).2 fun _ => IsFreeGroup.infinite_setOf_isConj h

/-- When `α` has at least two elements and `FreeGroup α` has measurable singletons,
`groupVonNeumannAlgebra (FreeGroup α)` is a factor. -/
theorem isFactor_groupVonNeumannAlgebra_freeGroup (α : Type*) [Nontrivial α]
    [MeasurableSpace (FreeGroup α)] [MeasurableMul (FreeGroup α)]
    [MeasurableSingletonClass (FreeGroup α)] :
    (groupVonNeumannAlgebra (FreeGroup α)).IsFactor :=
  (isFactor_groupVonNeumannAlgebra_iff (FreeGroup α)).2 fun _ => FreeGroup.infinite_setOf_isConj

end TauCeti
