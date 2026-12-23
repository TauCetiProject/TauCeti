/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import TauCeti.CategoryTheory.Limits.Constructions.Countable
import TauCeti.Algebra.Homology.TotalComplex.ObjectProperty
import TauCeti.Algebra.Homology.TotalComplex.SingleRow

/-!
# K-flatness of direct-sum total complexes

In a monoidal preadditive abelian category with tensor products of cochain complexes,
a finite interval of K-flat columns gives a K-flat total complex by successive
degreewise split extensions of shifted columns
(`HomologicalComplex₂.isKFlat_total_of_finite_columns`).

If sequential colimits are exact and each right tensor functor preserves them,
the same holds for columns bounded above in index
(`HomologicalComplex₂.isKFlat_total_of_boundedAbove`). The columns themselves may be
unbounded. As in `HomologicalComplex₂.acyclic_total_of_bounded`, the total complex is
the sequential colimit of the totals of the brutal truncations in the column direction.
Finite coproducts and sequential colimits supply the countable coproducts needed here.

Applying these results to a single row of flat objects gives
`CochainComplex.isKFlat_of_bounded_flat` and `CochainComplex.isKFlat_of_boundedAbove_flat`.
Here flatness means that left tensoring preserves finite limits, with preservation of
finite colimits also required for left tensoring by each term.

## References

* [Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K), for bounded-above
  complexes of flat modules.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

namespace HomologicalComplex₂

/-- A double complex of K-flat columns supported in the column interval
`[a, a + n]` has K-flat total complex. -/
theorem isKFlat_total_of_finite_columns [∀ K L : CochainComplex C ℤ, HasTensor K L]
    (K : HomologicalComplex₂ C (.up ℤ) (.up ℤ))
    (n : ℕ) (a : ℤ)
    (hb : ∀ p, p < a ∨ a + n < p → IsZero (K.X p))
    (hc : ∀ p, a ≤ p → p ≤ a + n → IsKFlat (K.X p)) :
    IsKFlat (@total _ _ _ _ _ _ _ _ K (.up ℤ) _ _ (hasTotal_of_isZero_X K a (a + n) hb)) := by
  -- At the sole object of the constant diagram, totalization and shifts evaluate
  -- by definition to the total and shifts of the given complexes.
  let j : Discrete PUnit.{1} := ⟨⟨⟩⟩
  let P : ObjectProperty (Discrete PUnit.{1} ⥤ CochainComplex C ℤ) :=
    fun F ↦ IsKFlat (F.obj j)
  have : P.IsClosedUnderIsomorphisms := by
    constructor
    intro X Y e h
    have : IsKFlat (X.obj j) := h
    exact isKFlat_of_iso (e.app j)
  refine P.prop_totalComplex_of_shifted_columns ?_ n a ((Functor.const _).obj K)
    (fun _ ↦ hb) (fun p hp hp' ↦ (isKFlat_shift_iff _ _).2 (hc p hp hp'))
  intro S hS hs h₁ h₃
  -- Evaluation sends the maps of S to their components at j.
  let E := (evaluation _ (CochainComplex C ℤ)).obj j
  have : ∀ i, IsSplitMono ((S.map E).f.f i) := hs j
  have : IsKFlat (S.map E).X₁ := h₁
  have : IsKFlat (S.map E).X₃ := h₃
  exact (hS.map_of_exact E).isKFlat_X₂

attribute [local instance]
  hasCountableCoproducts_of_hasFiniteCoproducts_and_hasSequentialColimits in
/-- Suppose sequential colimits are exact and preserved by each right tensor functor.
A double complex of K-flat columns vanishing above a fixed column index then has
K-flat direct-sum total complex. The columns themselves may be unbounded. -/
theorem isKFlat_total_of_boundedAbove [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    [∀ X : C, PreservesColimitsOfShape ℕ (tensorRight X)]
    (K : HomologicalComplex₂ C (.up ℤ) (.up ℤ)) (b : ℤ) (hb : ∀ p, b < p → IsZero (K.X p))
    (hc : ∀ p, p ≤ b → IsKFlat (K.X p)) : IsKFlat (K.total (.up ℤ)) := by
  let G := stupidTruncGESequence K
  have : IsStrictlyLE K b := (isStrictlyLE_iff K b).2 hb
  -- The m-th truncation is the kernel of the projection onto columns ≤ -m - 1.
  have hbound (m : ℕ) (p : ℤ) (hp : p < -(m : ℤ) ∨ -(m : ℤ) + (b + m).toNat < p) :
      IsZero ((G.obj m).X p) := by
    dsimp only [G, stupidTruncGESequence_obj]
    rcases hp with h | h
    · exact isZero_kernel_πStupidTruncLE_X K _ (by omega)
    · exact isZero_of_isStrictlyLE _ b p (by omega)
  have (m : ℕ) : IsKFlat ((G.totalComplex (.up ℤ)).obj m) := by
    rw [Functor.totalComplex_obj]
    refine isKFlat_total_of_finite_columns (G.obj m) (b + m).toNat _ (hbound m) fun p hp _ ↦ ?_
    have : IsKFlat (K.X p) := (le_or_gt p b).elim (hc p) fun h ↦ (hb p h).isKFlat
    have := isIso_kernel_ι_πStupidTruncLE_f K (-(m : ℤ) - 1) (i := p) (by omega)
    dsimp only [G, stupidTruncGESequence_obj]
    exact isKFlat_of_iso (K := K.X p) (asIso ((kernel.ι (K.πStupidTrunc
      (ComplexShape.embeddingUpIntLE (-(m : ℤ) - 1)))).f p)).symm
  exact isKFlat_of_isColimit (G := G.totalComplex (.up ℤ))
    ((isColimitStupidTruncGESequenceCocone K).totalComplex (.up ℤ))

end HomologicalComplex₂

namespace CochainComplex

open HomologicalComplex₂

/-- A bounded cochain complex of flat objects is K-flat when left tensoring by each term
preserves finite colimits. The bounds concern the actual terms. -/
theorem isKFlat_of_bounded_flat [∀ K L : CochainComplex C ℤ, HasTensor K L]
    (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    [∀ i, PreservesFiniteLimits (tensorLeft (K.X i))]
    [∀ i, PreservesFiniteColimits (tensorLeft (K.X i))] : K.IsKFlat := by
  have hb (p : ℤ) (hp : p < a ∨ a + (b - a).toNat < p) : IsZero (K.singleRow.X p) := by
    rw [singleRow_X]
    apply (single C (.up ℤ) 0).map_isZero
    exact hp.elim (fun h ↦ K.isZero_of_isStrictlyGE a p h)
      fun _ ↦ K.isZero_of_isStrictlyLE b p (by omega)
  have := hasTotal_of_isZero_X K.singleRow _ _ hb
  have := K.singleRow.isKFlat_total_of_finite_columns _ _ hb fun p _ _ ↦ by
    rw [singleRow_X]
    exact isKFlat_single_of_flat (K.X p) 0
  exact isKFlat_of_iso K.singleRowTotalIso

attribute [local instance]
  hasCountableCoproducts_of_hasFiniteCoproducts_and_hasSequentialColimits in
/-- A bounded above cochain complex of flat objects is K-flat when left tensoring by each term
preserves finite colimits and sequential colimits are exact and preserved by right tensoring
by each object, as for modules over a commutative ring. -/
theorem isKFlat_of_boundedAbove_flat [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    [∀ X : C, PreservesColimitsOfShape ℕ (tensorRight X)] (K : CochainComplex C ℤ) (b : ℤ)
    [K.IsStrictlyLE b] [∀ i, PreservesFiniteLimits (tensorLeft (K.X i))]
    [∀ i, PreservesFiniteColimits (tensorLeft (K.X i))] : K.IsKFlat := by
  have := K.singleRow.isKFlat_total_of_boundedAbove b
    (fun p hp ↦ by
      rw [singleRow_X]
      exact (single C (.up ℤ) 0).map_isZero (K.isZero_of_isStrictlyLE b p hp))
    (fun p _ ↦ by
      rw [singleRow_X]
      exact isKFlat_single_of_flat (K.X p) 0)
  exact isKFlat_of_iso K.singleRowTotalIso

end CochainComplex
