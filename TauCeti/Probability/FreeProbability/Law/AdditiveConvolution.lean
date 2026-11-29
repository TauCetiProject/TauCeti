/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Support
public import TauCeti.Probability.FreeProbability.Law.Realization
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.FreeProbability.Law.Independence

/-!
# Free additive convolution of compactly supported measures

For compactly supported probability measures `μ` and `ν` on `ℝ`, the **free additive
convolution** `μ ⊞ ν` is the law of `a + b`, where `a` and `b` are freely independent selfadjoint
elements of a C⋆-algebra with a state, with laws `μ` and `ν`. Such elements exist, as the
coordinate functions in a reduced free product of commutative C⋆-algebras, and the law of
`a + b` depends only on `μ` and `ν`, because freeness determines the joint distribution of `a` and
`b` from their individual moments.

This file defines `μ ⊞ ν` as `MeasureTheory.Measure.freeConv μ ν` and proves the basic laws of
the operation: it is again a compactly supported probability measure, with support in
`[α + γ, β + δ]` when `μ` and `ν` are supported in `[α, β]` and `[γ, δ]`; it is commutative and
associative; the point mass `δ_c` acts as the translation by `c`, so that `δ₀` is the identity;
and it commutes with simultaneous affine maps, dilations, reflections, and translations. The
characterizing theorems `TauCeti.IsFreelyIndependentElements.law_add`,
`TauCeti.IsFreelyIndependent.law_add`, and
`TauCeti.IsFreelyIndependentElements.law_smul_add_algebraMap_add` compute the law of a sum of two
free selfadjoint elements (and their affine transforms) in any C⋆-probability space.

## Main declarations

* `MeasureTheory.Measure.freeConv`: the free additive convolution `μ ⊞ ν`.
* `TauCeti.IsFreelyIndependentElements.law_add`,
  `TauCeti.IsFreelyIndependent.law_add`: `μ_{a + b} = μ_a ⊞ μ_b` for free selfadjoint `a` and `b`.
* `TauCeti.IsFreelyIndependentElements.law_smul_add_algebraMap_add`: law of the sum of affine
  transforms of two free selfadjoint elements.
* `MeasureTheory.Measure.isZeroOrProbabilityMeasure_freeConv`,
  `MeasureTheory.Measure.isProbabilityMeasure_freeConv_iff`,
  `MeasureTheory.Measure.freeConv_eq_zero_iff`: totalization and zero/probability iff lemmas.
* `MeasureTheory.Measure.freeConv_comm`, `MeasureTheory.Measure.freeConv_assoc`: commutativity
  and associativity (with `Std.Commutative` and `Std.Associative` instances).
* `MeasureTheory.Measure.freeConv_dirac`: `μ ⊞ δ_c` is the translate of `μ` by `c`.
* `MeasureTheory.Measure.exists_isFreelyIndependentElements_law_eq_pair`: binary realization of
  two compactly supported probability laws with spectra equal to their supports.
* `MeasureTheory.Measure.freeConv_map_affine`,
  `MeasureTheory.Measure.freeConv_map_affine_of_ne_zero`,
  `MeasureTheory.Measure.freeConv_map_add`,
  `MeasureTheory.Measure.freeConv_map_mul`,
  `MeasureTheory.Measure.freeConv_map_mul_of_ne_zero`,
  `MeasureTheory.Measure.neg_freeConv_neg`:
  compatibility with simultaneous affine pushforwards, translations, dilations, and reflection.
* `MeasureTheory.Measure.support_freeConv_subset_Icc`: the support bound.

## Implementation notes

`freeConv μ ν` is chosen among the laws of `a + b` over free realizations of `μ` and `ν` on
C⋆-algebras in `Type`. When `μ` or `ν` is not a compactly supported probability measure there is
no such realization, and `freeConv μ ν = 0` by convention (`freeConv_of_not`, with the one-sided
forms `freeConv_of_not_left` and `freeConv_of_not_right`). No notation is introduced, since `⊞`
already denotes biproducts in Mathlib.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12.
* D. V. Voiculescu, K. J. Dykema, A. Nica, *Free Random Variables*, §3.1.
-/

public section

noncomputable section

open MeasureTheory TauCeti PositiveLinearMap
open scoped ComplexOrder

namespace MeasureTheory.Measure

open Classical in
/-- The **free additive convolution** `μ ⊞ ν` of compactly supported probability measures `μ`
and `ν` on `ℝ`: the law `μ_{a + b}` of the sum of freely independent selfadjoint elements `a` and
`b` of a C⋆-algebra with a state, with laws `μ_a = μ` and `μ_b = ν`. Such elements exist
(`TauCeti.exists_isFreelyIndependentElements_law_eq`), and `μ_{a + b}` does not depend on their
choice (`TauCeti.IsFreelyIndependentElements.law_add`). If `μ` or `ν` is not a compactly
supported probability measure, `freeConv μ ν = 0` (`freeConv_of_not`). -/
def freeConv (μ ν : Measure ℝ) : Measure ℝ :=
  if h : ∃ ρ : Measure ℝ, ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A)
      (_ : StarOrderedRing A) (φ : A →ₚ[ℂ] ℂ) (a : Fin 2 → A), φ 1 = 1 ∧
        (∀ i, IsSelfAdjoint (a i)) ∧ IsFreelyIndependentElements φ.toLinearMap a ∧
          law φ (a 0) = μ ∧ law φ (a 1) = ν ∧ law φ (a 0 + a 1) = ρ then
    h.choose
  else 0

/-- The law of the sum of a free pair of selfadjoint elements is the free convolution of their
laws. This is `TauCeti.IsFreelyIndependentElements.law_add` for the family `a` itself. -/
private theorem freeConv_law_law {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} (hφ : φ 1 = 1) {a : Fin 2 → A}
    (ha : ∀ i, IsSelfAdjoint (a i)) (h : IsFreelyIndependentElements φ.toLinearMap a) :
    (law φ (a 0)).freeConv (law φ (a 1)) = law φ (a 0 + a 1) := by
  have := fun i => isProbabilityMeasure_law φ hφ (ha i)
  obtain ⟨B, _, _, _, ψ, b, hψ, hb, hfb, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq (fun i => law φ (a i))
      fun i => isCompact_support_law φ (a i)
  rw [freeConv]
  split_ifs with hex
  swap
  · exact (hex ⟨_, B, _, _, _, ψ, b, hψ, hb, hfb, hlaw 0, hlaw 1, rfl⟩).elim
  obtain ⟨C, _, _, _, ω, c, hω, hc, hfc, h0, h1, hρ⟩ := hex.choose_spec
  rw [← hρ]
  exact hfc.law_add_eq_of_law_eq h hω hφ Fin.zero_ne_one Fin.zero_ne_one
    (hc 0) (hc 1) (ha 0) (ha 1) h0 h1

end MeasureTheory.Measure

namespace TauCeti.IsFreelyIndependentElements

/-- **The law of a sum of free elements is the free convolution of their laws.** If `c i` and
`c j`, for `i ≠ j`, are selfadjoint members of a freely independent family for a state `φ` on a
C⋆-algebra, then `μ_{c i + c j} = μ_{c i} ⊞ μ_{c j}`. -/
theorem law_add {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {c : ι → A} (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1)
    {i j : ι} (hij : i ≠ j) (hi : IsSelfAdjoint (c i)) (hj : IsSelfAdjoint (c j)) :
    law φ (c i + c j) = (law φ (c i)).freeConv (law φ (c j)) := by
  have he : Function.Injective ![i, j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [hij.symm]
  have ha (k : Fin 2) : IsSelfAdjoint ((c ∘ ![i, j]) k) := by
    fin_cases k
    · exact hi
    · exact hj
  simpa using (Measure.freeConv_law_law hφ ha (h.comp he)).symm

/-- Affine transforms `r₁ • c i + c₁` and `r₂ • c j + c₂` of distinct freely independent
selfadjoint elements `c i` and `c j` (`i ≠ j`) remain freely independent, so the law of their
sum is the free convolution of the pushforward laws. -/
theorem law_smul_add_algebraMap_add {ι A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} {c : ι → A}
    (h : IsFreelyIndependentElements φ.toLinearMap c) (hφ : φ 1 = 1)
    {i j : ι} (hij : i ≠ j) (hi : IsSelfAdjoint (c i)) (hj : IsSelfAdjoint (c j))
    (r₁ c₁ r₂ c₂ : ℝ) :
    law φ ((r₁ • c i + algebraMap ℝ A c₁) + (r₂ • c j + algebraMap ℝ A c₂)) =
      ((law φ (c i)).map fun x => r₁ * x + c₁).freeConv
        ((law φ (c j)).map fun x => r₂ * x + c₂) := by
  let b : Bool → A := fun k => cond k (r₁ • c i + algebraMap ℝ A c₁) (r₂ • c j + algebraMap ℝ A c₂)
  have hfree : IsFreelyIndependentElements φ.toLinearMap b :=
    ((isFreelyIndependentElements_iff.mp h).comp
      ((Bool.injective_iff (f := (cond · i j))).mpr hij.symm)).isFreelyIndependentElements_of_mem
        fun k => by
          cases k
          · exact add_mem (((Algebra.adjoin ℂ {c j}).restrictScalars ℝ).smul_mem
                (Algebra.self_mem_adjoin_singleton ℂ (c j)) r₂)
              (((Algebra.adjoin ℂ {c j}).restrictScalars ℝ).algebraMap_mem c₂)
          · exact add_mem (((Algebra.adjoin ℂ {c i}).restrictScalars ℝ).smul_mem
                (Algebra.self_mem_adjoin_singleton ℂ (c i)) r₁)
              (((Algebra.adjoin ℂ {c i}).restrictScalars ℝ).algebraMap_mem c₁)
  have h1 : IsSelfAdjoint (b true) :=
    ((IsSelfAdjoint.all r₁).smul hi).add (IsSelfAdjoint.algebraMap A (.all c₁))
  have h2 : IsSelfAdjoint (b false) :=
    ((IsSelfAdjoint.all r₂).smul hj).add (IsSelfAdjoint.algebraMap A (.all c₂))
  simpa [b, law_smul_add_algebraMap φ hi r₁ c₁, law_smul_add_algebraMap φ hj r₂ c₂] using
    hfree.law_add hφ Bool.false_ne_true.symm h1 h2

end TauCeti.IsFreelyIndependentElements

namespace TauCeti.IsFreelyIndependent

/-- **Realization-independence of free additive convolution (subalgebras).** -/
theorem law_add {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {B : ι → Subalgebra ℂ A} (hB : IsFreelyIndependent φ.toLinearMap B)
    (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j) {x y : A} (hxB : x ∈ B i) (hyB : y ∈ B j)
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    φ.law (x + y) = (φ.law x).freeConv (φ.law y) :=
  ((hB.comp ((Bool.injective_iff (f := (cond · i j))).mpr
      hij.symm)).isFreelyIndependentElements_of_mem
    (a := (cond · x y)) fun b => by cases b <;> assumption).law_add hφ Bool.false_ne_true.symm
    hx hy

end TauCeti.IsFreelyIndependent

namespace MeasureTheory.Measure

/-- A free pair of selfadjoint elements realizing `μ` and `ν`, with spectra equal to their
supports. -/
theorem exists_isFreelyIndependentElements_law_eq_pair (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (φ : A →ₚ[ℂ] ℂ) (a : Fin 2 → A), φ 1 = 1 ∧ (∀ i, IsSelfAdjoint (a i)) ∧
        IsFreelyIndependentElements φ.toLinearMap a ∧ law φ (a 0) = μ ∧ law φ (a 1) = ν ∧
          spectrum ℝ (a 0) = μ.support ∧ spectrum ℝ (a 1) = ν.support := by
  have : ∀ i, IsProbabilityMeasure (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, hlaw, hspec⟩ :=
    exists_isFreelyIndependentElements_law_eq ![μ, ν] (Fin.forall_fin_two.2 ⟨hμ, hν⟩)
  exact ⟨A, _, _, _, φ, a, hφ, ha, hfree, hlaw 0, hlaw 1,
    (hspec 0).antisymm (hlaw 0 ▸ support_law_subset_spectrum φ (a 0)),
    (hspec 1).antisymm (hlaw 1 ▸ support_law_subset_spectrum φ (a 1))⟩

/-- `freeConv μ ν` is the zero measure unless `μ` and `ν` are both compactly supported
probability measures. -/
theorem freeConv_of_not {μ ν : Measure ℝ}
    (h : ¬μ.IsCompactProbabilityMeasure ∨ ¬ν.IsCompactProbabilityMeasure) :
    μ.freeConv ν = 0 := by
  rw [freeConv, dite_eq_right]
  rintro ⟨ρ, A, _, _, _, φ, a, hφ, ha, -, rfl, rfl, -⟩
  exact h.elim
    (fun hμ => hμ ⟨isProbabilityMeasure_law φ hφ (ha 0), isCompact_support_law φ (a 0)⟩)
    (fun hν => hν ⟨isProbabilityMeasure_law φ hφ (ha 1), isCompact_support_law φ (a 1)⟩)

/-- `freeConv μ ν` is the zero measure unless `μ` is a compactly supported probability
measure. -/
theorem freeConv_of_not_left {μ ν : Measure ℝ}
    (h : ¬μ.IsCompactProbabilityMeasure) : μ.freeConv ν = 0 :=
  freeConv_of_not (Or.inl h)

/-- `freeConv μ ν` is the zero measure unless `ν` is a compactly supported probability
measure. -/
theorem freeConv_of_not_right {μ ν : Measure ℝ}
    (h : ¬ν.IsCompactProbabilityMeasure) : μ.freeConv ν = 0 :=
  freeConv_of_not (Or.inr h)

/-- The free convolution with the zero measure is zero. -/
@[simp]
theorem zero_freeConv (ν : Measure ℝ) : (0 : Measure ℝ).freeConv ν = 0 :=
  freeConv_of_not_left fun h => by simpa using h.1.measure_univ

/-- The free convolution with the zero measure is zero. -/
@[simp]
theorem freeConv_zero (μ : Measure ℝ) : μ.freeConv 0 = 0 :=
  freeConv_of_not_right fun h => by simpa using h.1.measure_univ

/-- The free convolution of compactly supported probability measures is a probability
measure. -/
theorem isProbabilityMeasure_freeConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    IsProbabilityMeasure (μ.freeConv ν) := by
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, -⟩ :=
    exists_isFreelyIndependentElements_law_eq_pair μ ν hμ hν
  rw [freeConv_law_law hφ ha hfree]
  exact isProbabilityMeasure_law φ hφ ((ha 0).add (ha 1))

/-- `μ.freeConv ν` is always either `0` or a probability measure (hence a finite measure). -/
instance isZeroOrProbabilityMeasure_freeConv (μ ν : Measure ℝ) :
    IsZeroOrProbabilityMeasure (μ.freeConv ν) := by
  by_cases h : μ.IsCompactProbabilityMeasure ∧ ν.IsCompactProbabilityMeasure
  · have := h.1.1; have := h.2.1; have := isProbabilityMeasure_freeConv h.1.2 h.2.2; infer_instance
  · rw [freeConv_of_not (not_and_or.mp h)]; infer_instance

/-- `μ.freeConv ν` is a probability measure iff both `μ` and `ν` are compactly supported probability
measures. -/
@[simp] theorem isProbabilityMeasure_freeConv_iff {μ ν : Measure ℝ} :
    IsProbabilityMeasure (μ.freeConv ν) ↔
      μ.IsCompactProbabilityMeasure ∧ ν.IsCompactProbabilityMeasure :=
  ⟨fun hp => by
    by_contra h
    exact not_isProbabilityMeasure_zero (freeConv_of_not (not_and_or.mp h) ▸ hp),
    fun ⟨⟨_, hμc⟩, ⟨_, hνc⟩⟩ => isProbabilityMeasure_freeConv hμc hνc⟩

/-- `μ.freeConv ν` equals `0` iff at least one of `μ` or `ν` is not a compactly supported
probability measure. -/
@[simp] theorem freeConv_eq_zero_iff {μ ν : Measure ℝ} :
    μ.freeConv ν = 0 ↔ ¬μ.IsCompactProbabilityMeasure ∨ ¬ν.IsCompactProbabilityMeasure := by
  rw [eq_zero_iff_not_isProbabilityMeasure, isProbabilityMeasure_freeConv_iff, not_and_or]

/-- The free convolution of two measures has compact support. -/
@[simp]
theorem isCompact_support_freeConv (μ ν : Measure ℝ) : IsCompact (μ.freeConv ν).support := by
  by_cases h : μ.IsCompactProbabilityMeasure ∧ ν.IsCompactProbabilityMeasure
  · obtain ⟨⟨_, hμ⟩, ⟨_, hν⟩⟩ := h
    obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, -⟩ :=
      exists_isFreelyIndependentElements_law_eq_pair μ ν hμ hν
    rw [freeConv_law_law hφ ha hfree]
    exact isCompact_support_law φ _
  · simp [freeConv_of_not (not_and_or.mp h)]

/-- **Support bound.** If `μ` is supported in `[α, β]` and `ν` in `[γ, δ]`, then `μ ⊞ ν` is
supported in `[α + γ, β + δ]`. -/
theorem support_freeConv_subset_Icc {μ ν : Measure ℝ} {α β γ δ : ℝ}
    (hμ : μ.support ⊆ Set.Icc α β) (hν : ν.support ⊆ Set.Icc γ δ) :
    (μ.freeConv ν).support ⊆ Set.Icc (α + γ) (β + δ) := by
  by_cases h : IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν
  swap
  · rcases not_and_or.1 h with h | h
    · simp [freeConv_of_not_left fun h' => h h'.1]
    · simp [freeConv_of_not_right fun h' => h h'.1]
  obtain ⟨_, _⟩ := h
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, h0, h1⟩ :=
    exists_isFreelyIndependentElements_law_eq_pair _ _
      (isCompact_Icc.of_isClosed_subset isClosed_support hμ)
      (isCompact_Icc.of_isClosed_subset isClosed_support hν)
  rw [freeConv_law_law hφ ha hfree]
  exact PositiveLinearMap.support_law_add_subset_Icc φ (ha 0) (ha 1)
    (h0.subset.trans hμ) (h1.subset.trans hν)

/-- Free convolution is commutative. -/
theorem freeConv_comm (μ ν : Measure ℝ) : μ.freeConv ν = ν.freeConv μ := by
  by_cases h : μ.IsCompactProbabilityMeasure ∧ ν.IsCompactProbabilityMeasure
  · obtain ⟨⟨_, hμ⟩, ⟨_, hν⟩⟩ := h
    obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, rfl, rfl, -⟩ :=
      exists_isFreelyIndependentElements_law_eq_pair μ ν hμ hν
    rw [freeConv_law_law hφ ha hfree, ← hfree.law_add hφ one_ne_zero (ha 1) (ha 0), add_comm]
  · rw [freeConv_of_not (not_and_or.mp h),
      freeConv_of_not (not_and_or.mp fun ⟨h1, h2⟩ => h ⟨h2, h1⟩)]

/-- Free convolution is associative. -/
theorem freeConv_assoc (μ ν ρ : Measure ℝ) :
    (μ.freeConv ν).freeConv ρ = μ.freeConv (ν.freeConv ρ) := by
  by_cases hμ : IsProbabilityMeasure μ ∧ IsCompact μ.support
  swap
  · rw [freeConv_of_not_left (ν := ν) hμ, zero_freeConv, freeConv_of_not_left hμ]
  by_cases hν : IsProbabilityMeasure ν ∧ IsCompact ν.support
  swap
  · rw [freeConv_of_not_right (μ := μ) hν, zero_freeConv, freeConv_of_not_left (ν := ρ) hν,
      freeConv_zero]
  by_cases hρ : IsProbabilityMeasure ρ ∧ IsCompact ρ.support
  swap
  · rw [freeConv_of_not_right hρ, freeConv_of_not_right (μ := ν) hρ, freeConv_zero]
  obtain ⟨_, hμ⟩ := hμ
  obtain ⟨_, hν⟩ := hν
  obtain ⟨_, hρ⟩ := hρ
  have : ∀ i, IsProbabilityMeasure (![μ, ν, ρ] i) := by
    intro i
    fin_cases i <;> assumption
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq ![μ, ν, ρ] (by intro i; fin_cases i <;> assumption)
  -- Grouping the three free elements as `{0, 1}, {2}` and as `{0}, {1, 2}` gives free pairs.
  have hmem (g : Fin 3 → Fin 2) (i : Fin 3) : a i ∈ Algebra.adjoin ℂ (a '' (g ⁻¹' {g i})) :=
    Algebra.subset_adjoin ⟨i, rfl, rfl⟩
  have hl : IsFreelyIndependentElements φ.toLinearMap ![a 0 + a 1, a 2] := by
    refine hfree.of_mem_adjoin_image_fiber hφ ![0, 0, 1] fun k => ?_
    fin_cases k
    · exact add_mem (hmem ![0, 0, 1] 0) (hmem ![0, 0, 1] 1)
    · exact hmem ![0, 0, 1] 2
  have hr : IsFreelyIndependentElements φ.toLinearMap ![a 0, a 1 + a 2] := by
    refine hfree.of_mem_adjoin_image_fiber hφ ![0, 1, 1] fun k => ?_
    fin_cases k
    · exact hmem ![0, 1, 1] 0
    · exact add_mem (hmem ![0, 1, 1] 1) (hmem ![0, 1, 1] 2)
  have h01 := hfree.law_add hφ (by decide : (0 : Fin 3) ≠ 1) (ha 0) (ha 1)
  have h12 := hfree.law_add hφ (by decide : (1 : Fin 3) ≠ 2) (ha 1) (ha 2)
  have hl' := hl.law_add hφ (by decide : (0 : Fin 2) ≠ 1) ((ha 0).add (ha 1)) (ha 2)
  have hr' := hr.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (ha 0) ((ha 1).add (ha 2))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl' hr'
  have h0 : law φ (a 0) = μ := hlaw 0
  have h1 : law φ (a 1) = ν := hlaw 1
  have h2 : law φ (a 2) = ρ := hlaw 2
  rw [← h0, ← h1, ← h2, ← h01, ← h12, ← hl', ← hr', add_assoc]

instance : Std.Commutative (α := Measure ℝ) freeConv := ⟨freeConv_comm⟩

instance : Std.Associative (α := Measure ℝ) freeConv := ⟨freeConv_assoc⟩

/-- The free convolution with a point mass `δ_c` is the translation by `c`. -/
theorem freeConv_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (c : ℝ) : μ.freeConv (dirac c) = μ.map (· + c) := by
  obtain ⟨A, _, _, _, φ, a, hφ, ha, -, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq (fun _ : Unit => μ) fun _ => hμ
  have hc : IsSelfAdjoint (algebraMap ℝ A c) := IsSelfAdjoint.algebraMap A (IsSelfAdjoint.all c)
  -- A scalar is free from any element.
  have hfree : IsFreelyIndependentElements φ.toLinearMap ![a (), algebraMap ℝ A c] := by
    refine (isFreelyIndependentElements_domRestrict_iff (s := {0}) hφ fun i hi => ?_).1
      (isFreelyIndependentElements_of_subsingleton _ _)
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨c, by simp [IsScalarTower.algebraMap_apply ℝ ℂ A, Complex.coe_algebraMap]⟩
  have hdirac : law φ (algebraMap ℝ A c) = dirac c := by
    simpa [map_const, hlaw] using law_smul_add_algebraMap φ (ha ()) 0 c
  have htrans : law φ (a () + algebraMap ℝ A c) = μ.map (· + c) := by
    simpa [hlaw] using law_smul_add_algebraMap φ (ha ()) 1 c
  simpa [hlaw, hdirac, htrans] using
    (hfree.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (ha ()) hc).symm

/-- The free convolution of a point mass `δ_c` with `μ` is the translation of `μ` by `c`. -/
theorem dirac_freeConv (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) : (dirac c).freeConv μ = μ.map (c + ·) := by
  rw [freeConv_comm, freeConv_dirac μ hμ c]
  simp_rw [add_comm _ c]

/-- `δ₀` is a right identity for free convolution of compactly supported probability
measures. -/
@[simp]
theorem freeConv_dirac_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    μ.freeConv (dirac 0) = μ := by
  simp [freeConv_dirac μ hμ 0]

/-- `δ₀` is a left identity for free convolution of compactly supported probability measures. -/
@[simp]
theorem dirac_zero_freeConv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    (dirac 0).freeConv μ = μ := by
  rw [freeConv_comm, freeConv_dirac_zero μ hμ]

/-- The free convolution of two point masses is the point mass at the sum. -/
@[simp]
theorem dirac_freeConv_dirac (x y : ℝ) : (dirac x).freeConv (dirac y) = dirac (x + y) := by
  have hx : IsCompact (dirac x).support := by
    rw [support_dirac, closure_singleton]
    exact isCompact_singleton
  rw [freeConv_dirac _ hx y, map_dirac' (measurable_add_const y)]

/-- **Affine equivariance of free additive convolution** (valid for all real slopes `b`, including
`b = 0` and `b < 0`). -/
theorem freeConv_map_affine {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (a c b : ℝ) :
    (μ.map fun x => a + b * x).freeConv (ν.map fun x => c + b * x) =
      (μ.freeConv ν).map fun x => a + c + b * x := by
  obtain ⟨A, _, _, _, φ, g, hφ, hg, hfree, rfl, rfl, -⟩ :=
    exists_isFreelyIndependentElements_law_eq_pair μ ν hμ hν
  have halg : (b • g 0 + algebraMap ℝ _ a) + (b • g 1 + algebraMap ℝ _ c) =
      b • (g 0 + g 1) + algebraMap ℝ _ (a + c) := by
    simp only [smul_add, map_add]
    rw [add_add_add_comm]
  have hL := hfree.law_smul_add_algebraMap_add hφ (by decide : (0 : Fin 2) ≠ 1) (hg 0) (hg 1)
    b a b c
  have hR := law_smul_add_algebraMap φ ((hg 0).add (hg 1)) b (a + c)
  rw [halg, hR, hfree.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (hg 0) (hg 1)] at hL
  simpa [add_comm (b * _)] using hL.symm

/-- **Affine equivariance of free additive convolution** for arbitrary measures on `ℝ` when the
slope `b` is nonzero. -/
theorem freeConv_map_affine_of_ne_zero (μ ν : Measure ℝ) (a c : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (μ.map fun x => a + b * x).freeConv (ν.map fun x => c + b * x) =
      (μ.freeConv ν).map fun x => a + c + b * x := by
  have hcp (σ : Measure ℝ) (d : ℝ) :
      (σ.map fun x => d + b * x).IsCompactProbabilityMeasure ↔ σ.IsCompactProbabilityMeasure :=
    σ.isCompactProbabilityMeasure_map_homeomorph_iff
      ((Homeomorph.mulLeft₀ b hb).trans (Homeomorph.addLeft d))
  by_cases h : μ.IsCompactProbabilityMeasure ∧ ν.IsCompactProbabilityMeasure
  · have := h.1.1; have := h.2.1; exact freeConv_map_affine h.1.2 h.2.2 a c b
  · rw [freeConv_of_not ((not_and_or.mp h).imp (mt (hcp μ a).mp) (mt (hcp ν c).mp)),
      freeConv_of_not (not_and_or.mp h), Measure.map_zero]

/-- Free convolution commutes with dilations:
`(μ ∘ (b ·)⁻¹) ⊞ (ν ∘ (b ·)⁻¹) = (μ ⊞ ν) ∘ (b ·)⁻¹`. -/
theorem freeConv_map_mul (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (b : ℝ) :
    (μ.map (b * ·)).freeConv (ν.map (b * ·)) = (μ.freeConv ν).map (b * ·) := by
  simpa using freeConv_map_affine hμ hν 0 0 b

/-- Free convolution commutes with nonzero dilations unconditionally for all measures on `ℝ`. -/
theorem freeConv_map_mul_of_ne_zero (μ ν : Measure ℝ) {b : ℝ} (hb : b ≠ 0) :
    (μ.map (b * ·)).freeConv (ν.map (b * ·)) = (μ.freeConv ν).map (b * ·) := by
  simpa using freeConv_map_affine_of_ne_zero μ ν 0 0 hb

/-- Translating `μ` by `a` and `ν` by `b` translates `μ.freeConv ν` by `a + b`, unconditionally. -/
theorem freeConv_map_add (μ ν : Measure ℝ) (a b : ℝ) :
    (μ.map (a + ·)).freeConv (ν.map (b + ·)) = (μ.freeConv ν).map (a + b + ·) := by
  simpa using freeConv_map_affine_of_ne_zero μ ν a b one_ne_zero

/-- Free additive convolution commutes with `Measure.neg` for all measures on `ℝ`. -/
theorem neg_freeConv_neg (μ ν : Measure ℝ) : μ.neg.freeConv ν.neg = (μ.freeConv ν).neg := by
  simpa [Measure.neg_def] using freeConv_map_affine_of_ne_zero μ ν 0 0 (by norm_num : (-1 : ℝ) ≠ 0)

end MeasureTheory.Measure
