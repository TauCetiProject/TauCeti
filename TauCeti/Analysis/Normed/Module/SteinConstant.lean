/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Stein constants of families of vectors

Let `x : ι → E` be a family of vectors in a normed group with a module structure over `𝕜`,
for instance a normed space. A Stein test selects finitely many distinct indices
`i₀, …, iₙ₋₁`, in any order, essentially bounded scalar functions `a₀, …, aₙ₋₁` on a
probability space, and an increasing filtration `(Fₖ)`. A constant `C` is a Stein bound for the
family when every test satisfies

`‖∑ⱼ 𝔼[aⱼ | Fⱼ] • x iⱼ‖_{L¹} ≤ C * ‖∑ⱼ aⱼ • x iⱼ‖_{L∞}`.

The Stein constant `TauCeti.steinConstant` is the least Stein bound in `ℝ≥0∞`, with value `∞`
when there is no finite bound. This happens for instance when two indices carry the same
nonzero vector: opposite coefficients cancel before conditioning but not after.

Stein's inequality bounds the Stein constant of a 1-unconditional family by the upper randomized
UMD constant of the ambient space (`TauCeti.UMD.steinConstant_le_betaRandom`). Explicit tests
bound it from below; on the first block of Qiu's iterated mixed norms this shows that the upper
randomized UMD constant exceeds one when `p ≠ q`.

Sample spaces range over `Type`. This includes every finite probability model.

## Main definitions

* `TauCeti.SteinBound`: a constant bounds every Stein test of a family.
* `TauCeti.steinConstant`: the least Stein bound. It does not increase on reindexed subfamilies
  (`TauCeti.steinConstant_comp_embedding_le`).

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Definition 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 315–317.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable (𝕜 : Type*) {ι E : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E]

/-- `SteinBound 𝕜 x C` says that conditioning the scalar coefficients of the family `x` costs at
most the factor `C`, from `L∞` to `L¹`. The test uses distinct indices in any order, essentially
bounded `𝕜`-valued coefficients and an increasing filtration on a probability space; the `j`th
coefficient is conditioned on the `j`th σ-algebra. -/
def SteinBound (x : ι → E) (C : ℝ≥0∞) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (n : ℕ) (i : Fin n ↪ ι)
    (a : Fin n → Ω → 𝕜), (∀ j, MemLp (a j) ∞ μ) →
    eLpNorm (fun ω ↦ ∑ j : Fin n, μ[a j | F j.val] ω • x (i j)) 1 μ ≤
      C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ

/-- The Stein constant of a family: the least Stein bound, and `∞` if there is none. -/
def steinConstant (x : ι → E) : ℝ≥0∞ :=
  sInf {C | SteinBound 𝕜 x C}

variable {𝕜} {x : ι → E} {C D : ℝ≥0∞}

/-- Unfolding of a Stein bound. -/
theorem steinBound_iff : SteinBound 𝕜 x C ↔
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (n : ℕ) (i : Fin n ↪ ι)
      (a : Fin n → Ω → 𝕜), (∀ j, MemLp (a j) ∞ μ) →
      eLpNorm (fun ω ↦ ∑ j : Fin n, μ[a j | F j.val] ω • x (i j)) 1 μ ≤
        C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ := Iff.rfl

/-- The Stein constant is the infimum of the Stein bounds. -/
theorem steinConstant_def : steinConstant 𝕜 x = sInf {C | SteinBound 𝕜 x C} := (rfl)

/-- Increasing the constant preserves a Stein bound. -/
theorem SteinBound.mono (h : SteinBound 𝕜 x C) (hCD : C ≤ D) : SteinBound 𝕜 x D :=
  fun Ω _ μ _ F n i a ha ↦ (h Ω μ F n i a ha).trans (mul_le_mul_left hCD _)

/-- Every Stein bound dominates the Stein constant. -/
theorem SteinBound.steinConstant_le (h : SteinBound 𝕜 x C) : steinConstant 𝕜 x ≤ C :=
  sInf_le h

/-- A lower bound for the Stein constant is a lower bound for every Stein bound. -/
theorem le_steinConstant_iff {b : ℝ≥0∞} :
    b ≤ steinConstant 𝕜 x ↔ ∀ C, SteinBound 𝕜 x C → b ≤ C :=
  le_sInf_iff

/-- A Stein bound of a family is a Stein bound of every reindexed subfamily. -/
theorem SteinBound.comp_embedding {κ : Type*} (h : SteinBound 𝕜 x C) (f : κ ↪ ι) :
    SteinBound 𝕜 (x ∘ f) C :=
  fun Ω _ μ _ F n i a ha ↦ h Ω μ F n (i.trans f) a ha

/-- Passing to a reindexed subfamily does not increase the Stein constant. -/
theorem steinConstant_comp_embedding_le {κ : Type*} (f : κ ↪ ι) :
    steinConstant 𝕜 (x ∘ f) ≤ steinConstant 𝕜 x :=
  le_steinConstant_iff.2 fun _ hC ↦ (hC.comp_embedding f).steinConstant_le

/-- Reindexing a family along an equivalence does not change its Stein constant. -/
@[simp] theorem steinConstant_comp_equiv {κ : Type*} (e : κ ≃ ι) :
    steinConstant 𝕜 (x ∘ e) = steinConstant 𝕜 x := by
  refine le_antisymm (steinConstant_comp_embedding_le e.toEmbedding) ?_
  simpa [Function.comp_assoc] using steinConstant_comp_embedding_le (x := x ∘ e) e.symm.toEmbedding

variable [IsBoundedSMul 𝕜 E]

/-- A finite Stein constant is itself a Stein bound. -/
theorem steinBound_steinConstant (h : steinConstant 𝕜 x ≠ ∞) :
    SteinBound 𝕜 x (steinConstant 𝕜 x) := by
  obtain ⟨C₀, hC₀⟩ : {C | SteinBound 𝕜 x C}.Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun he ↦ h (by rw [steinConstant_def, he, sInf_empty])
  intro Ω _ μ _ F n i a ha
  set R := eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ
  have hR : R ≠ ∞ :=
    (memLp_finsetSum _ fun j _ ↦ (ha j).smul (memLp_top_const (x (i j)))).eLpNorm_ne_top
  rcases eq_or_ne R 0 with hR₀ | hR₀
  · calc _ ≤ C₀ * R := hC₀ Ω μ F n i a ha
      _ = _ := by simp [hR₀]
  have : Nonempty {C | SteinBound 𝕜 x C} := ⟨⟨C₀, hC₀⟩⟩
  rw [steinConstant_def, sInf_eq_iInf', ENNReal.iInf_mul_of_ne hR₀ hR]
  exact le_iInf fun C ↦ C.property Ω μ F n i a ha

/-- A finite constant is a Stein bound exactly when it dominates the Stein constant. -/
theorem steinBound_iff_steinConstant_le (hC : C ≠ ∞) :
    SteinBound 𝕜 x C ↔ steinConstant 𝕜 x ≤ C :=
  ⟨SteinBound.steinConstant_le, fun h ↦
    (steinBound_steinConstant (ne_top_of_le_ne_top hC h)).mono h⟩

end TauCeti
