/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.QuantumGroups.HalfAlgebra.Presentation
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The root-lattice grading of the Serre presentation

Let `D` be a symmetrizable Cartan datum and `q` an element of a field `K`. The algebra
`T / I_S = TauCeti.HalfSerre D q` presented by the simple generators `θᵢ` and the quantum Serre
relations is graded by `Q⁺ = ι →₀ ℕ`, with `θᵢ` of degree `αᵢ`: the piece of degree `ν` is spanned
by the words in the `θᵢ` of multidegree `ν` (`TauCeti.halfSerreGradedPiece`).

Each piece is finite-dimensional, since only finitely many words have a given multidegree, and the
piece of degree `0` is the line `K · 1`; it is nonzero, because the augmentation sends `1` to `1`.
The pieces multiply according to the grading, and they form an internal direct sum for every `q`:
each quantum Serre relation is homogeneous, of multidegree `(1 - aᵢⱼ) αᵢ + αⱼ`, so the algebra map
sending `θᵢ` to its own summand of `⨁ ν, halfSerreGradedPiece D q ν` is well defined.

## Main definitions

* `TauCeti.halfSerreGradedPiece D q ν`: the span of the words of multidegree `ν` in `T / I_S`.

## Main results

* `TauCeti.iSup_halfSerreGradedPiece`: the pieces span `T / I_S`.
* `TauCeti.isInternal_halfSerreGradedPiece`: they form an internal direct sum, for every `q`.
* `TauCeti.instFiniteDimensionalHalfSerreGradedPiece`: each piece is finite-dimensional.
* `TauCeti.halfSerreGradedPiece_zero`, `TauCeti.finrank_halfSerreGradedPiece_zero`: the piece of
  degree `0` is `K · 1`, of dimension one.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2 and §3.1.
-/

public section

open scoped DirectSum

noncomputable section

namespace TauCeti

open FreeAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

/-- The piece of multidegree `ν ∈ Q⁺ = I →₀ ℕ` of `T / I_S`: the span of the words
`θᵢ₁ ⋯ θᵢₙ` with `αᵢ₁ + ⋯ + αᵢₙ = ν`. -/
def halfSerreGradedPiece (ν : I →₀ ℕ) : Submodule K (HalfSerre D q) :=
  GradedAlgebra.wordSpan K (halfSerreGenerator D q) (fun i => Finsupp.single i 1) ν

theorem halfSerreGradedPiece_def (ν : I →₀ ℕ) :
    halfSerreGradedPiece D q ν =
      GradedAlgebra.wordSpan K (halfSerreGenerator D q) (fun i => Finsupp.single i 1) ν :=
  (rfl)

instance : SetLike.GradedMonoid (halfSerreGradedPiece D q) :=
  GradedAlgebra.wordSpan_gradedMonoid _ _

theorem halfSerreGenerator_mem_halfSerreGradedPiece (i : I) :
    halfSerreGenerator D q i ∈ halfSerreGradedPiece D q (Finsupp.single i 1) :=
  GradedAlgebra.mem_wordSpan_self _ _ i

/-- The simple generators generate `T / I_S`. -/
theorem adjoin_range_halfSerreGenerator :
    Algebra.adjoin K (Set.range (halfSerreGenerator D q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift, AlgHom.range_eq_top]
  have h : FreeAlgebra.lift K (halfSerreGenerator D q) = halfSerreMk D q := by
    ext i; simp
  rw [h]
  exact halfSerreMk_surjective D q

/-- The graded pieces span `T / I_S`. -/
theorem iSup_halfSerreGradedPiece : ⨆ ν, halfSerreGradedPiece D q ν = ⊤ := by
  unfold halfSerreGradedPiece
  rw [GradedAlgebra.iSup_wordSpan, adjoin_range_halfSerreGenerator, Algebra.top_toSubmodule]

/-- A word of multidegree `ν` has length `|ν|` and only uses letters in the support of `ν`. -/
private theorem length_eq_and_mem_support {ν : I →₀ ℕ} {l : List I}
    (hl : (l.map fun i => Finsupp.single i 1).sum = ν) :
    l.length = ν.degree ∧ ∀ i ∈ l, i ∈ ν.support := by
  subst hl
  refine ⟨?_, fun i hi => ?_⟩
  · simp [map_list_sum, List.map_map, Function.comp_def, Finsupp.degree_single]
  · have hle : Finsupp.single i 1 ≤ (l.map fun i => Finsupp.single i (1 : ℕ)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hi)
    have h1 := hle i
    simp only [Finsupp.single_eq_same] at h1
    exact Finsupp.mem_support_iff.2 (by omega)

/-- Only finitely many words have a given multidegree. -/
private theorem finite_words (ν : I →₀ ℕ) :
    {l : List I | (l.map fun i => Finsupp.single i 1).sum = ν}.Finite := by
  refine ((List.finite_length_eq (α := ν.support) ν.degree).image
    (List.map Subtype.val)).subset fun l hl => ?_
  obtain ⟨hlen, hmem⟩ := length_eq_and_mem_support hl
  refine ⟨l.pmap Subtype.mk hmem, by simpa using hlen, ?_⟩
  simp [List.map_pmap]

instance instFiniteDimensionalHalfSerreGradedPiece (ν : I →₀ ℕ) :
    FiniteDimensional K (halfSerreGradedPiece D q ν) := by
  rw [halfSerreGradedPiece, GradedAlgebra.wordSpan_def]
  refine FiniteDimensional.span_of_finite K (((finite_words ν).image
    fun l => (l.map (halfSerreGenerator D q)).prod).subset ?_)
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hl, rfl⟩

/-- The piece of degree `0` of `T / I_S` is the line `K · 1`. -/
theorem halfSerreGradedPiece_zero : halfSerreGradedPiece D q 0 = K ∙ 1 := by
  rw [halfSerreGradedPiece, GradedAlgebra.wordSpan_def]
  congr 1
  ext a
  refine ⟨fun ⟨l, hl, ha⟩ => ?_, fun ha => ⟨[], by simp, by simpa using ha.symm⟩⟩
  have hlen := (length_eq_and_mem_support hl).1
  rw [map_zero, List.length_eq_zero_iff] at hlen
  subst hlen
  simpa using ha.symm

/-- `1 ≠ 0` in `T / I_S`: the augmentation sends `1` to `1`. -/
theorem halfSerre_one_ne_zero : (1 : HalfSerre D q) ≠ 0 := fun h => by
  simpa using congrArg (halfSerreAugmentation D q) h

/-- The piece of degree `0` of `T / I_S` is one-dimensional. -/
theorem finrank_halfSerreGradedPiece_zero : Module.finrank K (halfSerreGradedPiece D q 0) = 1 := by
  rw [halfSerreGradedPiece_zero, finrank_span_singleton (halfSerre_one_ne_zero D q)]

/-! ### The pieces form a direct sum -/

section DirectSum

open _root_.DirectSum

variable [DecidableEq I]

/-- The decomposition of `T / I_S` into its graded pieces: the algebra map to
`⨁ ν, halfSerreGradedPiece D q ν` sending `θᵢ` to its own summand. The quantum Serre relations
hold there because each Serre element is homogeneous. -/
private def halfSerreDecompose : HalfSerre D q →ₐ[K] ⨁ ν, halfSerreGradedPiece D q ν :=
  halfSerreLift D q
    (fun i => of (fun ν => halfSerreGradedPiece D q ν) (Finsupp.single i 1)
      ⟨halfSerreGenerator D q i, halfSerreGenerator_mem_halfSerreGradedPiece D q i⟩)
    fun i j hij => by
      rw [QuantizedEnvelopingAlgebra.serreSum_of, show (⟨QuantizedEnvelopingAlgebra.serreSum D q
          (fun l => halfSerreGenerator D q l) i j, _⟩ : halfSerreGradedPiece D q
          (D.serreLength i j • Finsupp.single i 1 + Finsupp.single j 1)) = 0 from
        Subtype.ext (serreSum_halfSerreGenerator D q hij), map_zero]

/-- **The grading of `T / I_S`.** For every `q`, the pieces `halfSerreGradedPiece D q ν`,
`ν ∈ Q⁺`, form an internal direct sum decomposition of `T / I_S`: the quantum Serre relations are
homogeneous, so the multidegree grading of the free algebra descends. -/
theorem isInternal_halfSerreGradedPiece : IsInternal (halfSerreGradedPiece D q) := by
  have hcoe : (coeAlgHom (halfSerreGradedPiece D q)).comp (halfSerreDecompose D q) =
      AlgHom.id K _ := by
    ext i; simp [halfSerreDecompose, coeAlgHom_of]
  have hf (i : I) : halfSerreDecompose D q (halfSerreGenerator D q i) ∈
      summand K (fun ν => ↥(halfSerreGradedPiece D q ν)) (Finsupp.single i 1) := by
    simp only [halfSerreDecompose, halfSerreLift_generator]
    exact of_mem_summand (R := K) _ _
  let := GradedAlgebra.ofAlgHom (halfSerreGradedPiece D q) (halfSerreDecompose D q) hcoe
    fun _ x => TauCeti.GradedAlgebra.algHom_apply_of_mem_wordSpan (halfSerreDecompose D q)
      (AlgHom.congr_fun hcoe) hf ((halfSerreGradedPiece_def D q _) ▸ x.property)
  exact Decomposition.isInternal (halfSerreGradedPiece D q)

/-- `T / I_S` is graded by `Q⁺ = I →₀ ℕ`. -/
instance : GradedAlgebra (halfSerreGradedPiece D q) :=
  (isInternal_halfSerreGradedPiece D q).gradedAlgebra

end DirectSum

end TauCeti
