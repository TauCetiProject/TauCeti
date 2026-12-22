/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Endpoints
import TauCeti.Analysis.Normed.Module.TypeCotype.Independent
import TauCeti.Data.Set.Finite
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Unions of operator families through type and cotype

The bound `TauCeti.RBounded.familyBound` of a union of operator families is in general not
controlled by the bounds of the families: countably many families with bound one may have an
unbounded union. Type and cotype of the two spaces give such control, through an `ℓʳ` norm of the
sequence of family bounds.

Let `u` be a probability law concentrated on the scalars of norm one, such as the law of
uniform signs or phases, and let `g` be a field-symmetric probability law, such as a unit
probability law or a standard Gaussian law. The cotype estimate also needs `u` to be invariant
under negation. A unit law (`MeasureTheory.Measure.IsUnitLaw`) gives concentration on the unit
scalars through `MeasureTheory.Measure.IsUnitLaw.ae_norm_eq_one` and negation invariance through
`TauCeti.SymmetricLaw.isNegInvariant`; being a probability law is a separate assumption. For
moments `1 ≤ p ≤ q ≤ ∞` and `1 / p = 1 / r + 1 / q`, the union of families `F j`, indexed by any
measurable space, with `g`-bounds `R(F j)` at moment `p` satisfies

`familyBound g p q (⋃ j, F j) ≤ τ * c * ‖(R(F j))ⱼ‖`,

where `τ` is the type-`p` constant of the target space, `c` is the cotype-`q` constant of the
source space, both for the law `u`, and `‖(R(F j))ⱼ‖` is the `Lʳ` seminorm of the family bounds
for the counting measure on the index type
(`TauCeti.RBounded.familyBound_iUnion_le_tau_mul_cot_mul_eLpNorm`). The output moment is `p` and
the input moment is `q`. For `q = ∞` this is improved by
`TauCeti.RBounded.familyBound_iUnion_le_tau_mul_eLpNorm`: the input moment can be taken to be `p`
and the cotype factor dropped.

The proof sorts the operators of a finite test into blocks, one for each family, and gives each
block an independent unit coefficient. Type `p` of the target applies to the block sums, each
family bound to its own block, and Hölder's inequality to the resulting sequence. Cotype `q` of
the source, or contraction for `q = ∞`, recombines the input blocks.

The counting-measure seminorm `MeasureTheory.eLpNorm (fun j ↦ R(F j)) r Measure.count` depends
on the measurable structure of the index type. When singletons are measurable, for instance for
the discrete measurable structure, it is the usual `ℓʳ` sequence norm of the family bounds; for a
coarser structure it need not be.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.1.20, pp. 179–180.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- Each block of a finite test sorted by a map `σ`, with the operators of block `j` lying in a
family `G j`, is a finite test for its own family. -/
private theorem lawNorm_ite_le_familyBound_mul (hg : SymmetricLaw 𝕜 id g) [Fact (1 ≤ p)]
    {k m : ℕ} (σ : Fin k → Fin m) {G : Fin m → Set (X →L[𝕜] Y)} {T : Fin k → X →L[𝕜] Y}
    (hT : ∀ i, T i ∈ G (σ i)) {x : Fin k → X} (hx : lawNorm g p x ≠ ∞) (j : Fin m) :
    lawNorm g p (fun i ↦ if σ i = j then T i (x i) else 0) ≤
      familyBound g p p (G j) * lawNorm g p (fun i ↦ if σ i = j then x i else 0) := by
  classical
  have hp : 1 ≤ p := Fact.out
  have : g.IsNegInvariant := hg.isNegInvariant
  have hTx : (fun i ↦ T i (if σ i = j then x i else 0)) =
      fun i ↦ if σ i = j then T i (x i) else 0 := funext fun i ↦ by split_ifs <;> simp
  rw [← hTx]
  rcases eq_or_ne (lawNorm g p (fun i ↦ if σ i = j then x i else 0)) 0 with h0 | h0
  · rw [h0, mul_zero, nonpos_iff_eq_zero]
    rcases eq_or_ne (eLpNorm id p g) 0 with hg0 | hg0
    · -- Almost surely vanishing coefficients give every tuple random norm zero.
      have hz := Measure.ae_eq_pi (μ := fun _ : Fin k ↦ g) fun _ ↦
        (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').1 hg0
      rw [lawNorm_def, eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne']
      filter_upwards [hz] with z hz
      simp [show z = 0 from hz]
    · -- Otherwise only the zero block has random norm zero.
      simp only [congrFun ((lawNorm_eq_zero_iff hg0).1 h0), Pi.zero_apply, map_zero]
      exact lawNorm_zero
  -- Keeping one block does not increase the random norm.
  have hind : (σ ⁻¹' {j}).indicator x = fun i ↦ if σ i = j then x i else 0 := by
    ext i
    simp [Set.indicator_apply]
  have hfin := ne_top_of_le_ne_top hx (hind ▸ lawNorm_indicator_le hp _ x)
  refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl hfin)).1
    (div_le_familyBound_of_ne_zero fun i hi ↦ ?_)
  by_cases h : σ i = j
  · exact h ▸ hT i
  · simp [h] at hi

/-- Sort a finite test into blocks by a map `σ`, the operators of block `j` lying in a family
`G j`. Then the output random sum is at most the type constant of the target times the `ℓᵖ` norm
of the products of the block family bounds with the block input norms. -/
private theorem lawNorm_le_tau_mul_eLpNorm_blocks (hg : SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ z ∂u, ‖z‖ = 1) [Fact (1 ≤ p)] {k m : ℕ} (σ : Fin k → Fin m)
    {G : Fin m → Set (X →L[𝕜] Y)} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ G (σ i)) {x : Fin k → X}
    (hx : lawNorm g p x ≠ ∞) :
    lawNorm g p (fun i ↦ T i (x i)) ≤ TypeCotype.tau Y u p p *
      eLpNorm (fun j ↦ familyBound g p p (G j) *
        lawNorm g p (fun i ↦ if σ i = j then x i else 0)) p Measure.count := by
  classical
  set P := Measure.pi fun _ : Fin k ↦ g
  -- Each block is a finite test for its own family.
  have hblock (j : Fin m) : eLpNorm (fun z : Fin k → 𝕜 ↦ ∑ i with σ i = j, z i • T i (x i)) p P ≤
      familyBound g p p (G j) * lawNorm g p (fun i ↦ if σ i = j then x i else 0) := by
    rw [← lawNorm_ite_eq_eLpNorm_sum_fiber σ (fun i ↦ T i (x i)) j]
    exact lawNorm_ite_le_familyBound_mul hg σ hT hx j
  -- Condition on the coefficients, giving one independent unit to each block, and apply type.
  have hmeas : AEStronglyMeasurable (fun z : Fin k → 𝕜 ↦
      lawNorm u p (fun j ↦ ∑ i with σ i = j, z i • T i (x i))) P :=
    ((lowerSemicontinuous_lawNorm u p).comp (g := fun z : Fin k → 𝕜 ↦
      fun j ↦ ∑ i with σ i = j, z i • T i (x i)) (by fun_prop)).measurable.aestronglyMeasurable
  rw [lawNorm_eq_eLpNorm_lawNorm_sum_fiber hg hu σ]
  calc
    _ ≤ TypeCotype.tau Y u p p * eLpNorm (fun z : Fin k → 𝕜 ↦
          WithLp.toLp p (fun j ↦ ∑ i with σ i = j, z i • T i (x i))) p P :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hmeas (.of_forall fun z ↦ by
        rw [eNorm_eq_self, ← ofReal_norm]
        exact TypeCotype.lawNorm_le_tau_mul _)
    _ = TypeCotype.tau Y u p p * eLpNorm (fun j ↦ eLpNorm (fun z : Fin k → 𝕜 ↦
          ∑ i with σ i = j, z i • T i (x i)) p P) p Measure.count := by
      rw [← eLpNorm_count_eLpNorm_eval_piLp]
    _ ≤ _ := by
      gcongr
      exact eLpNorm_mono_eNorm .of_discrete fun j ↦ by
        simpa only [eNorm_eq_self] using hblock j

variable {ι : Type*} [MeasurableSpace ι]

/-- Sort a finite test of a union of families into blocks, one for each family met by the test.
For `1 / p = 1 / r + 1 / s`, the output random sum is at most the type constant of the target
times the `ℓʳ` norm of the family bounds times the `ℓˢ` norm of the input blocks. -/
private theorem exists_lawNorm_le_tau_mul_eLpNorm_mul_eLpNorm (hg : SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ z ∂u, ‖z‖ = 1) [Fact (1 ≤ p)] {r s : ℝ≥0∞} [ENNReal.HolderTriple r s p]
    {F : ι → Set (X →L[𝕜] Y)} {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ ⋃ j, F j)
    {x : Fin k → X} (hx : lawNorm g p x ≠ ∞) :
    ∃ (m : ℕ) (σ : Fin k → Fin m), lawNorm g p (fun i ↦ T i (x i)) ≤ TypeCotype.tau Y u p p *
      (eLpNorm (fun j ↦ familyBound g p p (F j)) r Measure.count *
        eLpNorm (fun j ↦ lawNorm g p (fun i ↦ if σ i = j then x i else 0)) s Measure.count) := by
  classical
  choose c hc using fun i ↦ Set.mem_iUnion.1 (hT i)
  -- Enumerate the families met by the test.
  obtain ⟨m, φ, σ, hφ, -⟩ := TauCeti.exists_embedding_fin_comp_eq c
  have hσ (i : Fin k) : T i ∈ F (φ (σ i)) := by
    have := hc i
    rwa [← congrFun hφ i] at this
  refine ⟨_, σ, (lawNorm_le_tau_mul_eLpNorm_blocks hg hu σ (G := fun j ↦ F (φ j)) hσ hx).trans ?_⟩
  gcongr
  calc
    _ ≤ eLpNorm (fun j ↦ familyBound g p p (F (φ j))) r Measure.count *
          eLpNorm (fun j ↦ lawNorm g p (fun i ↦ if σ i = j then x i else 0)) s Measure.count :=
      eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (zero_lt_one.trans_le Fact.out)
    _ ≤ _ := by
      gcongr
      -- The enumeration pushes the counting measure forward to at most the counting measure.
      have hm : Measurable φ := measurable_of_countable φ
      simpa [Function.comp_def] using eLpNorm_comp_le_of_map_le_smul (C := 1)
        (g := fun j ↦ familyBound g p p (F j)) hm.aemeasurable
        (by simpa using φ.injective.map_count_le hm) r

/-- **Unions of families through type and cotype.** Let `u` be a sign-symmetric probability
law concentrated on the scalars of norm one, such as a unit probability law, and `g` a
field-symmetric probability law. For `1 ≤ p` and `1 / p = 1 / r + 1 / q`, the family bound with
output moment `p` and input moment `q` of a union of operator families is at most the
type-`p` constant of the target times the cotype-`q` constant of the source, both for `u`, times
the counting-measure `Lʳ` seminorm of the equal-moment family bounds at `p`. With measurable
singletons on the index type, this seminorm is the usual `ℓʳ` sequence norm. -/
theorem familyBound_iUnion_le_tau_mul_cot_mul_eLpNorm [u.IsNegInvariant]
    (hg : SymmetricLaw 𝕜 id g) (hu : ∀ᵐ z ∂u, ‖z‖ = 1) {q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderTriple r q p]
    (F : ι → Set (X →L[𝕜] Y)) :
    familyBound g p q (⋃ j, F j) ≤ TypeCotype.tau Y u p p * TypeCotype.cot X u q q *
      eLpNorm (fun j ↦ familyBound g p p (F j)) r Measure.count := by
  have hpq : p ≤ q := ENNReal.HolderTriple.le q r p
  have : Fact (1 ≤ q) := ⟨(Fact.out : 1 ≤ p).trans hpq⟩
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  rcases eq_or_ne (lawNorm g q x) ∞ with hx | hx
  · rw [hx, ENNReal.div_top]
    exact zero_le
  refine ENNReal.div_le_of_le_mul ?_
  obtain ⟨m, σ, h⟩ := exists_lawNorm_le_tau_mul_eLpNorm_mul_eLpNorm (r := r) (s := q) hg hu hT
    (ne_top_of_le_ne_top hx (lawNorm_mono_exponent hpq x))
  calc
    _ ≤ _ := h
    _ ≤ TypeCotype.tau Y u p p * (eLpNorm (fun j ↦ familyBound g p p (F j)) r Measure.count *
          (TypeCotype.cot X u q q * lawNorm g q x)) := by
      gcongr
      refine (eLpNorm_mono_eNorm .of_discrete fun j ↦ ?_).trans
        (TypeCotype.eLpNorm_lawNorm_ite_le_cot_mul hg hu σ x)
      simpa only [eNorm_eq_self] using lawNorm_mono_exponent hpq _
    _ = _ := by ring

/-- **Unions of families through type alone.** Let `u` be a probability law concentrated on the
scalars of norm one, such as a unit probability law, and `g` a field-symmetric probability law.
For `1 ≤ p`, the equal-moment family bound at `p` of a union of operator families is at most the
type-`p` constant of the target for `u` times the counting-measure `Lᵖ` seminorm of the family
bounds. With measurable singletons on the index type, this seminorm is the usual `ℓᵖ` sequence
norm. This is the endpoint `q = ∞` of
`TauCeti.RBounded.familyBound_iUnion_le_tau_mul_cot_mul_eLpNorm`, with the input moment improved
from `∞` to `p` and without a cotype factor. -/
theorem familyBound_iUnion_le_tau_mul_eLpNorm (hg : SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ z ∂u, ‖z‖ = 1) [Fact (1 ≤ p)] (F : ι → Set (X →L[𝕜] Y)) :
    familyBound g p p (⋃ j, F j) ≤
      TypeCotype.tau Y u p p * eLpNorm (fun j ↦ familyBound g p p (F j)) p Measure.count := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  rcases eq_or_ne (lawNorm g p x) ∞ with hx | hx
  · rw [hx, ENNReal.div_top]
    exact zero_le
  refine ENNReal.div_le_of_le_mul ?_
  obtain ⟨m, σ, h⟩ := exists_lawNorm_le_tau_mul_eLpNorm_mul_eLpNorm (r := p) (s := ∞) hg hu hT hx
  calc
    _ ≤ _ := h
    _ ≤ TypeCotype.tau Y u p p * (eLpNorm (fun j ↦ familyBound g p p (F j)) p Measure.count *
          lawNorm g p x) := by
      gcongr
      -- By contraction, each input block is bounded by the whole input.
      have : g.IsNegInvariant := hg.isNegInvariant
      rw [eLpNorm_count_top]
      refine iSup_le fun j ↦ ?_
      have hind : (σ ⁻¹' {j}).indicator x = fun i ↦ if σ i = j then x i else 0 := by
        classical
        ext i
        simp [Set.indicator_apply]
      rw [eNorm_eq_self, ← hind]
      exact lawNorm_indicator_le Fact.out _ x
    _ = _ := by ring

end TauCeti.RBounded
