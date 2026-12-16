/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Module (Matrix n n R) (n → R)` through `Matrix.mulVec` is the action restricted below.
public import Mathlib.LinearAlgebra.Matrix.Action
-- `GL` occurs in every statement below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `SpecialLinearGroup` occurs in the transitivity statement over a field.
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
-- `SubMulAction` carries the action on the nonzero vectors.
public import Mathlib.GroupTheory.GroupAction.SubMulAction
-- `Subgroup.index` and `MulAction.index_stabilizer_of_transitive` occur in the stabilizer-index
-- formula below.
public import Mathlib.GroupTheory.Index
-- `Nat.card` occurs in the count below.
public import Mathlib.SetTheory.Cardinal.Finite
-- Non-public: `Set.ncard_compl` removes the zero vector, inside the count only.
import Mathlib.Data.Set.Card
-- Non-public: extending an isomorphism of lines to the whole space, inside the transitivity proof.
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
-- Non-public: a faithful action stays faithful on a spanning invariant subset, inside the
-- faithfulness proof.
import TauCeti.LinearAlgebra.Span.GroupAction
-- Non-public: a right-linear automorphism of coordinate vectors is an invertible matrix, inside the
-- transitivity proof.
import TauCeti.LinearAlgebra.Matrix.ToLin
-- Non-public: a dilatransvection corrects the determinant, inside the special linear transitivity
-- proof.
import Mathlib.LinearAlgebra.Transvection.Basic
-- Non-public: a linear form vanishing on a proper subspace, inside the special linear transitivity
-- proof.
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# The general linear group permuting the nonzero vectors

An invertible matrix carries a nonzero vector to a nonzero vector, because it has an inverse; so
`GL n R` acts on the nonzero vectors of `n → R`. The underlying `GL n R`-set is
`TauCeti.nonzeroVectors`, a `SubMulAction` of the `Matrix.mulVec` action of
`Mathlib.LinearAlgebra.Matrix.Action`, and the permutation representation it carries is Mathlib's
`MulAction.toPermHom`.

That representation is faithful: a matrix commutes with right scalar multiplication, so it is
determined by its values on any set spanning `n → R` as a right `R`-module, and the nonzero
vectors span (over the trivial semiring there are none, but then `n → R` is zero). Over a finite
semiring the set being permuted has `|R| ^ |n| - 1` elements, which can make the representation
surjective in small cases; the two-dimensional worked case, `GL₂(𝔽₂) ≅ S₃`, is in
`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/FieldCardTwo.lean`.

## Main definitions

* `TauCeti.nonzeroVectors`: the nonzero vectors of `n → R` as a `GL n R`-set.
* `TauCeti.nonzeroVectorsEquivFinThree`: a numbering of the three nonzero vectors in dimension two
  over a semiring with two elements.

## Main results

* `TauCeti.faithfulSMulNonzeroVectors`: the action on the nonzero vectors is faithful.
* `TauCeti.natCard_nonzeroVectors`: there are `|R| ^ |n| - 1` nonzero vectors.
* `TauCeti.natCard_nonzeroVectors_fin_two_of_card_eq_two`: in dimension two over a semiring with
  two elements, there are three nonzero vectors.
* `TauCeti.exists_smul_eq_of_ne_zero` and `TauCeti.isPretransitive_nonzeroVectors`: over a
  division ring the action on the nonzero vectors is transitive.
* `TauCeti.exists_specialLinearGroup_smul_eq_of_ne_zero`: over a field, in dimension at least two,
  already the determinant-one matrices act transitively on the nonzero vectors.
* `TauCeti.orbit_eq_compl_zero`: over a division ring, the `GL n D`-orbit of any nonzero vector is
  `{0}ᶜ`.
* `TauCeti.index_stabilizer_vector_eq_card_pow_sub_one`: over a division ring `D`, the stabilizer
  in `GL n D` of a nonzero vector has index `Nat.card D ^ Fintype.card n - 1` (counting the
  nonzero vectors when `D` is finite, and equal to `0` when `D` is infinite since `Subgroup.index`
  returns `0` for an infinite quotient).

## Provenance

`TauCeti.orbit_eq_compl_zero` and `TauCeti.index_stabilizer_vector_eq_card_pow_sub_one` are
adapted from `New.index_stabilizer_GL_vector` in
`grh/src/Lib/General/LinearAlgebra/TensorChains.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/TensorChains.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from finite fields to
arbitrary division rings.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- **The nonzero vectors of `n → R` as a `GL n R`-set.** An invertible matrix has an inverse, so
it cannot send a nonzero vector to zero; the action is the `Matrix.mulVec` action of
`Mathlib.LinearAlgebra.Matrix.Action` read through the unit group. -/
def nonzeroVectors (n R : Type*) [Fintype n] [DecidableEq n] [Semiring R] :
    SubMulAction (GL n R) (n → R) where
  carrier := {v | v ≠ 0}
  smul_mem' g _ hv := (smul_ne_zero_iff_ne g).2 hv

@[simp]
theorem mem_nonzeroVectors {v : n → R} : v ∈ nonzeroVectors n R ↔ v ≠ 0 := Iff.rfl

/-- **The action of `GL n R` on the nonzero vectors of `n → R` is faithful.** Over the trivial
semiring there are no nonzero vectors, but then `GL n R` is trivial as well. -/
instance faithfulSMulNonzeroVectors : FaithfulSMul (GL n R) (nonzeroVectors n R) :=
  -- Matrices act faithfully on `n → R`, commuting with right scalars, and the nonzero vectors
  -- span `n → R` over `Rᵐᵒᵖ`.
  have : FaithfulSMul (Matrix n n R) (n → R) := ⟨Matrix.ext_iff_smul.2⟩
  SubMulAction.faithfulSMul_of_span_eq_top (R := Rᵐᵒᵖ) _ <| Submodule.eq_top_iff'.2 fun v ↦ by
    by_cases hv : v = 0
    · exact hv ▸ zero_mem _
    · exact Submodule.subset_span hv

/-- **The number of nonzero vectors** is `|R| ^ |n| - 1`. Over an infinite semiring both sides are
`0`: `Nat.card R = 0`, and `nonzeroVectors n R` is empty (when `n` is empty) or infinite. -/
theorem natCard_nonzeroVectors :
    Nat.card (nonzeroVectors n R) = Nat.card R ^ Nat.card n - 1 := by
  rw [← Nat.card_fun, ← Set.ncard_singleton (0 : n → R), ← Set.ncard_compl {0}]
  have h : (nonzeroVectors n R : Set (n → R)) = {0}ᶜ := by
    ext v
    simp [mem_nonzeroVectors]
  rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq]

/-- **A plane over a semiring with two elements has three nonzero vectors.** -/
theorem natCard_nonzeroVectors_fin_two_of_card_eq_two (hR : Nat.card R = 2) :
    Nat.card (nonzeroVectors (Fin 2) R) = 3 := by
  rw [natCard_nonzeroVectors, hR, Nat.card_fin]
  decide

/-- **A numbering of the three nonzero vectors of a plane over a semiring with two elements.**
The numbering is an arbitrary choice. -/
noncomputable def nonzeroVectorsEquivFinThree (hR : Nat.card R = 2) :
    nonzeroVectors (Fin 2) R ≃ Fin 3 := by
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  exact Finite.equivFinOfCardEq (natCard_nonzeroVectors_fin_two_of_card_eq_two hR)

section DivisionRing

variable {D : Type*} [DivisionRing D]

/-- **Invertible matrices act transitively on the nonzero vectors** over a division ring: any
nonzero vector of `n → D` is carried to any other by some element of `GL n D`. -/
theorem exists_smul_eq_of_ne_zero {v w : n → D} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : GL n D, g • v = w := by
  -- `Matrix.mulVec` commutes with the right scalar action of `D`, so we work over `Dᵐᵒᵖ`. Extend
  -- the `Dᵐᵒᵖ`-linear isomorphism of the right lines through `v` and `w` sending `v` to `w` to an
  -- automorphism `f` of `n → D`, as in `Projectivization.linearEquiv_is_two_pretransitive` of
  -- `Mathlib.LinearAlgebra.Projectivization.Action`, and take the invertible matrix of `f`.
  obtain ⟨f, hf⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton Dᵐᵒᵖ _ v hv).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton Dᵐᵒᵖ _ w hw))
  have hfv : f v = w := by
    have h1 : (LinearEquiv.toSpanNonzeroSingleton Dᵐᵒᵖ _ v hv).symm _ = 1 :=
      LinearEquiv.coord_self Dᵐᵒᵖ _ v hv
    simpa [h1] using (hf ⟨v, Submodule.mem_span_singleton_self v⟩).symm
  refine ⟨matrixLinearEquivOp.symm f, ?_⟩
  rw [Units.smul_def, Matrix.smul_eq_mulVec, ← matrixLinearEquivOp_apply,
    MulEquiv.apply_symm_apply, hfv]

/-- The action of `GL n D` on the nonzero vectors of `n → D` is transitive. -/
instance isPretransitive_nonzeroVectors : MulAction.IsPretransitive (GL n D) (nonzeroVectors n D) :=
  ⟨fun v w ↦ (exists_smul_eq_of_ne_zero v.property w.property).imp fun _ hg ↦ Subtype.ext hg⟩

/-- The orbit of a nonzero vector `u : n → D` under `GL n D` is the set `{0}ᶜ` of all nonzero
vectors. -/
theorem orbit_eq_compl_zero {u : n → D} (hu : u ≠ 0) :
    MulAction.orbit (GL n D) u = {0}ᶜ := by
  refine Set.Subset.antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨g, rfl⟩
    exact (smul_ne_zero_iff_ne g).mpr hu
  · exact MulAction.mem_orbit_iff.mpr
      (exists_smul_eq_of_ne_zero hu
        (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hv))

/-- Over a division ring `D`, the stabilizer in `GL n D` of a nonzero vector `u : n → D` has index
`Nat.card D ^ Fintype.card n - 1`: when `D` is finite this counts the nonzero vectors in `n → D`,
and when `D` is infinite both sides are `0` (`Subgroup.index` returns `0` for an infinite
quotient). -/
theorem index_stabilizer_vector_eq_card_pow_sub_one {u : n → D} (hu : u ≠ 0) :
    (MulAction.stabilizer (GL n D) u).index = Nat.card D ^ Fintype.card n - 1 := by
  rw [← SubMulAction.stabilizer_of_subMul (⟨u, hu⟩ : nonzeroVectors n D),
    MulAction.index_stabilizer_of_transitive, natCard_nonzeroVectors,
    Nat.card_eq_fintype_card (α := n)]

end DivisionRing

section Field

variable {K : Type*} [Field K]

/-- **Determinant-one matrices act transitively on the nonzero vectors** over a field in dimension
at least two: any nonzero vector of `n → K` is carried to any other by some element of
`SpecialLinearGroup n K`. -/
theorem exists_specialLinearGroup_smul_eq_of_ne_zero (hn : 2 ≤ Fintype.card n) {v w : n → K}
    (hv : v ≠ 0) (hw : w ≠ 0) : ∃ g : SpecialLinearGroup n K, g • v = w := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_ne_zero hv hw
  let φ : (n → K) ≃ₗ[K] (n → K) := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  have hφv : φ v = w := by
    simpa [φ, Units.smul_def, ← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.coe_toLin]
      using hg
  -- A second direction modulo `K · w` gives a rank-one correction that fixes `w` and has
  -- determinant inverse to that of `φ`.
  obtain ⟨f', z, hf'z, hf'ker⟩ :=
    Submodule.exists_dual_apply_eq_one_of_ne_top
      (span_lt_top_of_card_lt_finrank (R := K) (s := {w}) (by
        simp only [Set.toFinset_singleton, Finset.card_singleton, Module.finrank_pi]
        omega)).ne
  have hf'w : f' w = 0 := hf'ker (Submodule.mem_span_singleton_self w)
  let d := LinearEquiv.det φ
  let z' : n → K := ((↑d⁻¹ : K) - 1) • z
  have hf'z' : f' z' = (↑d⁻¹ : K) - 1 := by
    simp [z', hf'z]
  have hunit : IsUnit (1 + f' z') := by
    rw [hf'z', add_sub_cancel]
    exact Units.isUnit _
  let ψ : (n → K) ≃ₗ[K] (n → K) := LinearEquiv.dilatransvection hunit
  have hψw : ψ w = w := by
    rw [LinearEquiv.dilatransvection.apply]
    simp [hf'w]
  have hψdet : LinearEquiv.det ψ = d⁻¹ := by
    apply Units.ext
    rw [LinearEquiv.coe_det, LinearEquiv.dilatransvection.coe_toLinearMap,
      LinearMap.transvection.det, hf'z']
    simp
  let θ := ψ * φ
  have hθdet : LinearEquiv.det θ = 1 := by
    simp [θ, hψdet, d]
  have hθv : θ v = w := by
    simp [θ, hφv, hψw]
  -- Read the corrected equivalence as a determinant-one matrix.
  refine ⟨SpecialLinearGroup.mk (LinearMap.toMatrix' (θ : (n → K) →ₗ[K] n → K)) ?_, ?_⟩
  · rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det, hθdet, Units.val_one]
  · rw [SpecialLinearGroup.smul_def, SpecialLinearGroup.coe_mk, Matrix.smul_eq_mulVec,
      ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    exact hθv

end Field

end TauCeti
