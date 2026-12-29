/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Grade
public import TauCeti.RingTheory.Finiteness.FGSubmodule
import TauCeti.LinearAlgebra.Dimension.CovBy

/-!
# The poset of finite-dimensional subspaces

The finite-dimensional subspaces of a vector space `V` over a division ring `K`, ordered by
inclusion, form a poset with least element `⊥`. It is graded by the dimension, whether or not `V`
is finite-dimensional, and every interval `[W, U]` in it is isomorphic to the lattice of subspaces
of `Kⁿ`, where `n = dim U - dim W` is the length of the interval.

The underlying type `{W : Submodule K V // W.FG}` is that of the finitely generated submodules of a
module, which over a division ring are the finite-dimensional subspaces. Its order, its least
element and the isomorphism `Submodule.iccSubtypeFGOrderIso` of `[W, U]` with the lattice of
subspaces of `U ⧸ W` are those of finitely generated submodules, and so is the finiteness of the
intervals when `K` is finite.

## Main definitions

* `TauCeti.FiniteDimensionalSubspace K V`: the finite-dimensional subspaces of `V`.
* `TauCeti.FiniteDimensionalSubspace.instGradeMinOrder`: its grading by the dimension.

## Main results

* `TauCeti.FiniteDimensionalSubspace.finrank_quotient_eq_grade_sub_grade`: the length of the
  interval `[W, U]` is the dimension of `U ⧸ W`.
* `TauCeti.FiniteDimensionalSubspace.nonempty_orderIso_Icc`: the interval `[W, U]` is isomorphic to
  the lattice of subspaces of `Kⁿ`, where `n` is its length.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18, Example 3.18.3(c).
* `TauCeti.FiniteDimensionalSubspace` generalizes `EnumerativeCombinatorics.FinDimSubspace` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin
  Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, from `ℕ →₀ F` over a field
  `F` to any vector space. The lengths and isomorphism types of intervals correspond to
  `EnumerativeCombinatorics.FinDimSubspace.intervalLength_eq` and
  `EnumerativeCombinatorics.FinDimSubspace.nonempty_orderIso_Icc` in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of the same repository; the
  latter comes from `EnumerativeCombinatorics.FinDimSubspace.iccOrderIso` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/SubspaceChains.lean`.
-/

public section

open Module

namespace TauCeti

/-- The finite-dimensional subspaces of a vector space `V` over a division ring `K`, ordered by
inclusion. -/
abbrev FiniteDimensionalSubspace (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    Type _ :=
  {W : Submodule K V // W.FG}

namespace FiniteDimensionalSubspace

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The finite-dimensional subspaces are graded by the dimension. -/
noncomputable instance instGradeMinOrder : GradeMinOrder ℕ (FiniteDimensionalSubspace K V) where
  grade W := finrank K (W : Submodule K V)
  grade_strictMono _ _ h := Submodule.finrank_lt_finrank_of_lt (Subtype.coe_lt_coe.2 h)
  covBy_grade _ _ h := by
    rw [Nat.covBy_iff_add_one_eq, (Submodule.covBy_iff_le_and_finrank_eq_add_one.1
      (Submodule.coe_covBy_coe_subtype_fg.2 h)).2]
  isMin_grade W h := by simp [h.eq_bot]

/-- The grade of a finite-dimensional subspace is its dimension. -/
@[simp]
theorem grade_eq (W : FiniteDimensionalSubspace K V) :
    grade ℕ W = finrank K (W : Submodule K V) :=
  (rfl)

/-- For finite-dimensional subspaces `W ≤ U`, the dimension of `U ⧸ W` is the length of the
interval `[W, U]`. -/
theorem finrank_quotient_eq_grade_sub_grade {W U : FiniteDimensionalSubspace K V} (h : W ≤ U) :
    finrank K (U.val ⧸ W.val.submoduleOf U.val) = grade ℕ U - grade ℕ W := by
  rw [grade_eq, grade_eq, ← (Submodule.submoduleOfEquivOfLe h).finrank_eq,
    Submodule.finrank_quotient]

/-- For finite-dimensional subspaces `W ≤ U`, the interval `[W, U]` is isomorphic to the lattice of
subspaces of `Kⁿ`, where `n = dim U - dim W` is its length. -/
theorem nonempty_orderIso_Icc {W U : FiniteDimensionalSubspace K V} (h : W ≤ U) :
    Nonempty (Set.Icc W U ≃o Submodule K (Fin (grade ℕ U - grade ℕ W) → K)) :=
  ⟨(Submodule.iccSubtypeFGOrderIso h).trans <| Submodule.orderIsoMapComap <|
    LinearEquiv.ofFinrankEq _ _ <| by simp [finrank_quotient_eq_grade_sub_grade h]⟩

end FiniteDimensionalSubspace

end TauCeti
