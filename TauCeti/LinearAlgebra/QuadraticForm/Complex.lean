/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.FieldTheory.IsCi.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Scalar representation and isotropy over algebraically closed fields

Every nonzero quadratic form over an algebraically closed field represents every scalar, and every
quadratic form on a space of dimension (or rank) at least two is isotropic. For a
finite-dimensional
nondegenerate form, a scalar is represented exactly when it is zero or its space has positive
dimension. These results apply in every characteristic and justify omitting complex places from
local-to-global scalar-representation predicates.

In characteristic different from two, classification and isotropy hold more generally over
separably closed fields (`TauCeti.LinearAlgebra.QuadraticForm.SepClosed`); in characteristic two,
isotropy in dimension two genuinely requires algebraic rather than separable closedness, since
`X² + t Y²` is anisotropic over the separable closure of `𝔽₂(t)`.
-/

public section
noncomputable section

open Polynomial QuadraticMap

namespace QuadraticForm

/-- A nonzero quadratic form over an algebraically closed field represents every scalar. -/
theorem represents_of_ne_zero_of_isAlgClosed
    {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K W} (hQ : Q ≠ 0) (a : K) : QuadraticMap.Represents Q a := by
  obtain ⟨v, hv⟩ : ∃ v, Q v ≠ 0 := by
    by_contra! h
    exact hQ (QuadraticMap.ext h)
  obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (a / Q v)
  exact (QuadraticMap.represents_iff Q a).2
    ⟨t • v, by rw [QuadraticMap.map_smul, ← ht, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

/-- A regular quadratic form on a space of positive rank over an algebraically closed field
represents every scalar. The rank is `Module.finrank`, which is `0` for an infinite-dimensional
space, so the hypothesis `hW` implies that `W` is finite-dimensional and no typeclass assumption is
needed for this. For a nonzero form on any space see
`QuadraticForm.represents_of_ne_zero_of_isAlgClosed`. -/
theorem represents_of_finrank_pos_of_isAlgClosed
    {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    (Q : QuadraticForm K W) (hQ : Q.Nondegenerate) (hW : 0 < Module.finrank K W) (a : K) :
    Q.Represents a := by
  let _ : Nontrivial W := Module.nontrivial_of_finrank_pos hW
  exact Q.represents_of_ne_zero_of_isAlgClosed hQ.ne_zero a

/-- A regular quadratic form over an algebraically closed field represents a scalar exactly when
the scalar is zero or the underlying space has positive dimension. -/
@[simp]
theorem represents_iff_eq_zero_or_finrank_pos_of_isAlgClosed
    {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]
    (Q : QuadraticForm K W) (hQ : Q.Nondegenerate) (a : K) :
    Q.Represents a ↔ a = 0 ∨ 0 < Module.finrank K W := by
  constructor
  · rw [QuadraticMap.represents_iff, Set.mem_range]
    rintro ⟨x, hx⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr <| Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x, fun h ↦ by
        subst x
        exact ha (by simpa using hx.symm)⟩
  · rintro (rfl | hW)
    · exact QuadraticMap.represents_zero Q
    · exact Q.represents_of_finrank_pos_of_isAlgClosed hQ hW a

/-- Every quadratic form on a space of dimension at least two over an algebraically closed field
(of arbitrary characteristic) is isotropic. -/
theorem not_anisotropic_of_isAlgClosed
    {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    (Q : QuadraticForm K W) (h : 2 ≤ Module.finrank K W) : ¬ Q.Anisotropic :=
  TauCeti.isCi_zero_of_isAlgClosed.not_anisotropic Q h

/-- Every quadratic form on a space of rank at least two (finite- or infinite-dimensional) over an
algebraically closed field (of arbitrary characteristic) is isotropic. -/
theorem not_anisotropic_of_two_le_rank_of_isAlgClosed
    {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    (Q : QuadraticForm K W) (h : 2 ≤ Module.rank K W) : ¬ Q.Anisotropic := fun hQ ↦ by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := 2) h
  let U : Submodule K W := Submodule.span K (Set.range v)
  have hfin : Module.finrank K U = 2 := by rw [finrank_span_eq_card hv, Fintype.card_fin]
  exact not_anisotropic_of_isAlgClosed (Q.comp U.subtype) hfin.ge
    (hQ.comp U.subtype U.injective_subtype)

end QuadraticForm
