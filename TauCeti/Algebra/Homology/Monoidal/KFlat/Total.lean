/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import TauCeti.CategoryTheory.Limits.Constructions.Countable
import TauCeti.Algebra.Homology.ComplexShape.Basic
import TauCeti.Algebra.Homology.Embedding.CochainComplex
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
`CochainComplex.isKFlat_of_bounded_flat`, in particular `CochainComplex.isKFlat_double_of_flat` for
a two-term complex, and `CochainComplex.isKFlat_of_boundedAbove_flat`.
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
    IsKFlat (@total _ _ _ _ _ _ _ _ K (.up ℤ) _ _ (hasTotal_of_isZero_X K a (a + n) hb)) :=
  haveI := hasTotal_of_isZero_X K a (a + n) hb
  haveI : (CochainComplex.kFlat C).ContainsZero :=
    ⟨⟨_, isZero_zero _, (kFlat_iff _).2 (isZero_zero _).isKFlat⟩⟩
  (kFlat_iff _).1 ((CochainComplex.kFlat C).prop_total
    (fun hS hs h₁ h₃ ↦ haveI := hs; haveI := (kFlat_iff _).1 h₁; haveI := (kFlat_iff _).1 h₃
      (kFlat_iff _).2 hS.isKFlat_X₂)
    K a (a + n) hb fun p hp hp' ↦ (kFlat_iff _).2 (hc p hp hp'))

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
  have := K.singleRow.isKFlat_total_of_finite_columns _ _ hb fun p _ _ ↦ by
    rw [singleRow_X]
    exact isKFlat_single_of_flat (K.X p) 0
  exact isKFlat_of_iso K.singleRowTotalIso

/-- A two-term complex `X₀ ⟶ X₁` of flat objects is K-flat when left tensoring by `X₀` and `X₁`
preserves finite colimits. -/
theorem isKFlat_double_of_flat [∀ K L : CochainComplex C ℤ, HasTensor K L] {X₀ X₁ : C}
    (g : X₀ ⟶ X₁) {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j)
    [PreservesFiniteLimits (tensorLeft X₀)] [PreservesFiniteLimits (tensorLeft X₁)]
    [PreservesFiniteColimits (tensorLeft X₀)] [PreservesFiniteColimits (tensorLeft X₁)] :
    IsKFlat (double g hij) := by
  let P : ObjectProperty C := fun X ↦ PreservesFiniteLimits (tensorLeft X) ∧
    PreservesFiniteColimits (tensorLeft X)
  have hP {X Y : C} (e : X ≅ Y) (h : P X) : P Y :=
    have := h.1
    have := h.2
    ⟨preservesFiniteLimits_of_natIso ((curriedTensor C).mapIso e),
      preservesFiniteColimits_of_natIso ((curriedTensor C).mapIso e)⟩
  have h (k : ℤ) : P ((double g hij).X k) := by
    by_cases h₀ : k = i
    · subst h₀
      exact hP (doubleXIso₀ g hij).symm ⟨inferInstance, inferInstance⟩
    by_cases h₁ : k = j
    · subst h₁
      exact hP (doubleXIso₁ g hij (ComplexShape.ne_of_up_rel hij)).symm
        ⟨inferInstance, inferInstance⟩
    · have hz := (curriedTensor C).map_isZero (isZero_double_X g hij k h₀ h₁)
      exact ⟨⟨fun J _ _ ↦ Functor.preservesLimitsOfShape_of_isZero _ hz J⟩,
        ⟨fun J _ _ ↦ Functor.preservesColimitsOfShape_of_isZero _ hz J⟩⟩
  have := fun k ↦ (h k).1
  have := fun k ↦ (h k).2
  exact isKFlat_of_bounded_flat (double g hij) i j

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
