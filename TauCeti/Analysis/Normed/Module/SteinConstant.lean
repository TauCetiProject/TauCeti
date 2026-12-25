/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Process.Filtration.TruncTop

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
nonzero vector: opposite coefficients cancel before conditioning but not after
(`TauCeti.steinConstant_eq_top_of_eq`). A family with a nonzero vector has Stein constant at
least one (`TauCeti.one_le_steinConstant`).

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

/-- A family with a nonzero vector has no Stein bound below one: test that vector alone, with
the constant coefficient one on a one-point space. -/
theorem SteinBound.one_le (h : SteinBound 𝕜 x C) {k : ι} (hk : x k ≠ 0) : 1 ≤ C := by
  let μ : Measure (Fin 1) := Measure.dirac 0
  have htest := h (Fin 1) μ (Filtration.const ℕ ⊤ le_rfl) 1
    ⟨fun _ ↦ k, Function.injective_of_subsingleton _⟩ (fun _ _ ↦ 1) fun _ ↦ memLp_top_const 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Function.Embedding.coeFn_mk, condExp_const (Filtration.le _ _), one_smul] at htest
  rw [eLpNorm_const _ one_ne_zero (NeZero.ne μ),
    eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne μ)] at htest
  have hle : 1 * ‖x k‖ₑ ≤ C * ‖x k‖ₑ := by simpa [μ] using htest
  exact (ENNReal.mul_le_mul_iff_left (eNorm_ne_zero.mpr hk) eNorm_ne_top).mp hle

/-- A family with a nonzero vector has Stein constant at least one. -/
theorem one_le_steinConstant {k : ι} (hk : x k ≠ 0) : 1 ≤ steinConstant 𝕜 x :=
  le_steinConstant_iff.mpr fun _ h ↦ h.one_le hk

/-- Two distinct indices carrying the same nonzero vector admit no Stein bound, not even `∞`.
With opposite coefficients the unconditioned sum vanishes, while conditioning only the first
coefficient on the trivial σ-algebra leaves a nonzero sum. -/
theorem not_steinBound_of_eq {k l : ι} (hkl : k ≠ l) (hx : x k = x l) (hk : x k ≠ 0) :
    ¬ SteinBound 𝕜 x C := by
  intro h
  let μ : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
  -- The first selected coordinate sees no information, the second sees everything.
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    (⊥ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2))).truncTop 1
  let i : Fin 2 ↪ ι := ⟨![k, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have hi0 : i 0 = k := rfl
  have hi1 : i 1 = l := rfl
  let g : Fin 2 → 𝕜 := fun ω ↦ if ω = 0 then 1 else 0
  have htest := h (Fin 2) μ F 2 i ![g, -g] fun _ ↦ .of_discrete
  have hzero : (fun ω ↦ ∑ j, ![g, -g] j ω • x (i j)) = 0 := by
    funext ω
    simp [Fin.sum_univ_two, hi0, hi1, ← hx]
  -- Conditioning on the trivial σ-algebra gives a constant `c`.
  obtain ⟨c, hc⟩ : ∃ c : 𝕜, μ[g | F 0] = fun _ ↦ c := by
    have hF : F 0 = ⊥ := (Filtration.truncTop_of_lt zero_lt_one).trans (Filtration.const_apply 0)
    rw [← stronglyMeasurable_bot_iff, ← hF]
    exact stronglyMeasurable_condExp
  have hcond (ω : Fin 2) : ∑ j, μ[![g, -g] j | F j.val] ω • x (i j) = (c - g ω) • x k := by
    have h1 : μ[-g | F 1] = -g := by
      have hF : F 1 = (inferInstance : MeasurableSpace (Fin 2)) := Filtration.truncTop_of_le le_rfl
      rw [hF]
      exact condExp_of_stronglyMeasurable le_rfl .of_discrete (Set.integrable_uniformOn _ _)
    simp [Fin.sum_univ_two, hi0, hi1, hc, h1, ← hx, sub_smul, ← sub_eq_add_neg]
  rw [hzero, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff one_ne_zero, Filter.EventuallyEq, ae_iff] at htest
  -- The conditioned sum vanishes at some point carrying positive mass, which is impossible.
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2, c - g ω ≠ 0 := by
    by_cases hc : c = 1
    · exact ⟨1, by simp [g, hc]⟩
    · exact ⟨0, by simpa [g, sub_eq_zero] using hc⟩
  refine Probability.uniformOn_univ_singleton_ne_zero ω (measure_mono_null ?_ htest)
  rintro _ rfl
  simp only [Set.mem_ofPred_eq, hcond, Pi.zero_apply, smul_eq_zero, hk, or_false]
  exact hω

/-- Two distinct indices carrying the same nonzero vector force an infinite Stein constant. -/
theorem steinConstant_eq_top_of_eq {k l : ι} (hkl : k ≠ l) (hx : x k = x l) (hk : x k ≠ 0) :
    steinConstant 𝕜 x = ∞ :=
  sInf_eq_top.mpr fun _ hC ↦ (not_steinBound_of_eq hkl hx hk hC).elim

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
