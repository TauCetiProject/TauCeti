/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import TauCeti.CategoryTheory.Limits.Constructions.Countable

/-!
# K-flatness of direct-sum total complexes

A finite interval of K-flat columns gives a K-flat total complex by successive
extensions of shifted columns. If sequential colimits are exact and each right
tensor functor preserves them, the column filtration gives the same conclusion
for columns bounded above in index. Sequential colimits of finite partial coproducts
supply the countable coproducts for the total and the tensor products. The argument uses
`HomologicalComplex₂.prop_total_of_finite_columns` and adapts
the filtration in `HomologicalComplex₂.acyclic_total_of_bounded`. The degreewise
splittings allow the terms of a K-flat column to be nonflat.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

namespace HomologicalComplex₂

/-- A double complex of K-flat columns supported in the column interval
`[a, a + n]` has K-flat total complex. -/
theorem isKFlat_total_of_finite_columns [∀ K L : CochainComplex C ℤ, HasTensor K L]
    (K : HomologicalComplex₂ C (.up ℤ) (.up ℤ))
    (n : ℕ) (a : ℤ)
    (hb : ∀ p, p < a ∨ a + n < p → IsZero (K.X p))
    (hc : ∀ p, a ≤ p → p ≤ a + n → IsKFlat (K.X p)) :
    letI := hasTotal_of_isZero_X K a (a + n) hb
    IsKFlat (K.total (.up ℤ)) := by
  exact K.prop_total_of_finite_columns n a hb IsKFlat
    (fun i _ ↦ isKFlat_of_iso i) (fun hS _ _ _ ↦ hS.isKFlat_X₂)
    (fun p hp hp' ↦ (isKFlat_shift_iff _ _).2 (hc p hp hp'))

/-- Suppose sequential colimits are exact and preserved by each right tensor functor.
A double complex of K-flat columns vanishing above a fixed column index then has
K-flat direct-sum total complex. The columns themselves may be unbounded. -/
theorem isKFlat_total_of_boundedAbove [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    [∀ X : C, PreservesColimitsOfShape ℕ (MonoidalCategory.tensorRight X)]
    (K : HomologicalComplex₂ C (.up ℤ) (.up ℤ)) (b : ℤ) (hb : ∀ p, b < p → IsZero (K.X p)) :
    let _ := hasCountableCoproducts_of_finite_and_sequential C
    (∀ p, p ≤ b → IsKFlat (K.X p)) → IsKFlat (K.total (.up ℤ)) := by
  intro hcoprod hc
  let G := stupidTruncGESequence K
  let s := stupidTruncGESequenceCocone K
  have hz (m : ℕ) (p : ℤ) (hp : p < -(m : ℤ)) : IsZero ((G.obj m).X p) :=
    isZero_kernel_πStupidTruncLE_X K _ (by omega)
  have he (m : ℕ) (p : ℤ) (hp : -(m : ℤ) ≤ p) : IsIso ((s.ι.app m).f p) :=
    isIso_kernel_ι_πStupidTruncLE_f K _ (by omega)
  have : IsStrictlyLE K b := (isStrictlyLE_iff K b).2 hb
  have hbound (m : ℕ) (p : ℤ) (hp : p < -(m : ℤ) ∨ -(m : ℤ) + (b + m).toNat < p) :
      IsZero ((G.obj m).X p) := by
    rcases hp with h | h
    · exact hz m p h
    · exact (G.obj m).isZero_of_isStrictlyLE b p (by omega)
  have (m : ℕ) : IsKFlat ((G.totalComplex (.up ℤ)).obj m) := by
    refine isKFlat_total_of_finite_columns (G.obj m) (b + m).toNat _ (hbound m) fun p hp _ ↦ ?_
    by_cases h : p ≤ b
    · have := he m p hp
      have := hc p h
      exact isKFlat_of_iso (K := K.X p) (asIso ((s.ι.app m).f p)).symm
    · exact ((G.obj m).isZero_of_isStrictlyLE b p (lt_of_not_ge h)).isKFlat
  exact isKFlat_of_isColimit (G := G.totalComplex (.up ℤ))
    ((isColimitStupidTruncGESequenceCocone K).totalComplex (.up ℤ))

end HomologicalComplex₂
