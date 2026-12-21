/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Endpoints
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Unions of operator families through type and cotype

The bound `TauCeti.RBounded.familyBound` of a union of operator families is in general not
controlled by the bounds of the families: countably many families with bound one may have an
unbounded union. Type and cotype of the two spaces give such control, through an `ℓʳ` norm of the
sequence of family bounds.

Let `u` be a unit law, such as uniform signs or phases, and let `g` be a field-symmetric law,
such as `u` itself or a standard Gaussian law. For moments `1 ≤ p ≤ q ≤ ∞` and
`1 / p = 1 / r + 1 / q`, the union of families `F j` with `g`-bounds `R(F j)` at moment `p`
satisfies

`familyBound g p q (⋃ j, F j) ≤ τ * c * ‖(R(F j))ⱼ‖_{ℓʳ}`,

where `τ` is the type-`p` constant of the target space and `c` is the cotype-`q` constant of the
source space, both for the law `u`
(`TauCeti.RBounded.familyBound_iUnion_le_tau_mul_cot_mul_eLpNorm`). The output moment is `p` and
the input moment is `q`. For `q = ∞` this is improved by
`TauCeti.RBounded.familyBound_iUnion_le_tau_mul_eLpNorm`: the input moment can be taken to be `p`
and the cotype factor dropped.

The proof sorts the operators of a finite test into blocks, one for each family, and gives each
block an independent unit coefficient. Type `p` of the target applies to the block sums, each
family bound to its own block, and Hölder's inequality to the resulting sequence. Cotype `q` of
the source, or contraction for `q = ∞`, recombines the input blocks. The `ℓʳ` norm is
`MeasureTheory.eLpNorm` for the counting measure on a countable index type.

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

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {k m : ℕ}

omit [IsProbabilityMeasure g] in
/-- Keeping the entries of one block of a tuple and replacing the others by zero leaves the
random sum over that block. -/
private theorem lawNorm_ite_eq (σ : Fin k → Fin m) (y : Fin k → E) (j : Fin m) :
    lawNorm g p (fun i ↦ if σ i = j then y i else 0) =
      eLpNorm (fun z : Fin k → 𝕜 ↦ ∑ i with σ i = j, z i • y i) p
        (Measure.pi fun _ ↦ g) := by
  classical
  rw [lawNorm_def]
  congr 1
  funext z
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Keeping only one block of a random sum with field-symmetric coefficients does not increase
its norm. -/
private theorem lawNorm_ite_le (hg : SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u) (hp : 1 ≤ p)
    (σ : Fin k → Fin m) (y : Fin k → E) (j : Fin m) :
    lawNorm g p (fun i ↦ if σ i = j then y i else 0) ≤ lawNorm g p y := by
  have := hu.isNegInvariant
  rw [lawNorm_ite_eq, lawNorm_eq_eLpNorm_lawNorm_sum_fiber hg hu.ae_norm_eq_one σ]
  refine eLpNorm_mono_eNorm (Continuous.aestronglyMeasurable (by fun_prop)) fun z ↦ ?_
  rw [eNorm_eq_self]
  exact eNorm_le_lawNorm_of_ae_norm_eq_one hu.ae_norm_eq_one hp
    (fun j ↦ ∑ i with σ i = j, z i • y i) j

/-- If the random sum of a tuple with field-symmetric coefficients vanishes, so does the random
sum after applying an operator to each entry. -/
private theorem lawNorm_apply_eq_zero (hg : SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u) (hp : 1 ≤ p)
    {T : Fin k → E →L[𝕜] Y} {y : Fin k → E} (hy : lawNorm g p y = 0) :
    lawNorm g p (fun i ↦ T i (y i)) = 0 := by
  have := hu.isNegInvariant
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hg hu.ae_norm_eq_one,
    eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne'] at hy
  rw [lawNorm_def, eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne']
  filter_upwards [hy] with z hz
  -- Every summand `z i • y i` vanishes, hence so does `z i • T i (y i) = T i (z i • y i)`.
  have hzy (i : Fin k) : z i • y i = 0 := by
    have h := eNorm_le_lawNorm_of_ae_norm_eq_one hu.ae_norm_eq_one hp (fun i ↦ z i • y i) i
    rw [hz, Pi.zero_apply, nonpos_iff_eq_zero] at h
    exact eNorm_eq_zero.1 h
  simp [← map_smul, hzy]

end Blocks

/-- Sort a finite test into blocks by a map `σ`, the operators of block `j` lying in a family
`G j`. Then the output random sum is at most the type constant of the target times the `ℓᵖ` norm
of the products of the block family bounds with the block input norms. -/
private theorem lawNorm_le_tau_mul_eLpNorm_blocks (hg : SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u)
    [Fact (1 ≤ p)] {k m : ℕ} (σ : Fin k → Fin m) {G : Fin m → Set (X →L[𝕜] Y)}
    {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ G (σ i)) {x : Fin k → X}
    (hx : lawNorm g p x ≠ ∞) :
    lawNorm g p (fun i ↦ T i (x i)) ≤ TypeCotype.tau Y u p p *
      eLpNorm (fun j ↦ familyBound g p p (G j) *
        lawNorm g p (fun i ↦ if σ i = j then x i else 0)) p Measure.count := by
  classical
  have hp : 1 ≤ p := Fact.out
  set P := Measure.pi fun _ : Fin k ↦ g
  -- Each block is a finite test for its own family.
  have hblock (j : Fin m) : eLpNorm (fun z : Fin k → 𝕜 ↦ ∑ i with σ i = j, z i • T i (x i)) p P ≤
      familyBound g p p (G j) * lawNorm g p (fun i ↦ if σ i = j then x i else 0) := by
    have hTx : (fun i ↦ T i (if σ i = j then x i else 0)) =
        fun i ↦ if σ i = j then T i (x i) else 0 := funext fun i ↦ by split_ifs <;> simp
    rw [← lawNorm_ite_eq σ (fun i ↦ T i (x i)) j, ← hTx]
    rcases eq_or_ne (lawNorm g p (fun i ↦ if σ i = j then x i else 0)) 0 with h0 | h0
    · rw [lawNorm_apply_eq_zero hg hu hp h0]
      exact zero_le
    have hfin := ne_top_of_le_ne_top hx (lawNorm_ite_le hg hu hp σ x j)
    refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl hfin)).1
      (div_le_familyBound_of_ne_zero fun i hi ↦ ?_)
    by_cases h : σ i = j
    · exact h ▸ hT i
    · simp [h] at hi
  -- Condition on the coefficients, giving one independent unit to each block, and apply type.
  have hmeas : AEStronglyMeasurable (fun z : Fin k → 𝕜 ↦
      lawNorm u p (fun j ↦ ∑ i with σ i = j, z i • T i (x i))) P := by
    have hf : AEStronglyMeasurable (fun ω : (Fin k → 𝕜) × (Fin m → 𝕜) ↦
        ∑ j, ω.2 j • ∑ i with σ i = j, ω.1 i • T i (x i))
        (P.prod (Measure.pi fun _ ↦ u)) := by fun_prop
    simpa only [lawNorm_def] using hf.eLpNorm_prod_right (p := p)
  rw [lawNorm_eq_eLpNorm_lawNorm_sum_fiber hg hu.ae_norm_eq_one σ]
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

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- Sort a finite test of a union of families into blocks, one for each family met by the test.
For `1 / p = 1 / r + 1 / s`, the output random sum is at most the type constant of the target
times the `ℓʳ` norm of the family bounds times the `ℓˢ` norm of the input blocks. -/
private theorem exists_lawNorm_le_tau_mul_eLpNorm_mul_eLpNorm (hg : SymmetricLaw 𝕜 id g)
    (hu : IsUnitLaw u) [Fact (1 ≤ p)] {r s : ℝ≥0∞} [ENNReal.HolderTriple r s p]
    {F : ι → Set (X →L[𝕜] Y)} {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ ⋃ j, F j)
    {x : Fin k → X} (hx : lawNorm g p x ≠ ∞) :
    ∃ (m : ℕ) (σ : Fin k → Fin m), lawNorm g p (fun i ↦ T i (x i)) ≤ TypeCotype.tau Y u p p *
      (eLpNorm (fun j ↦ familyBound g p p (F j)) r Measure.count *
        eLpNorm (fun j ↦ lawNorm g p (fun i ↦ if σ i = j then x i else 0)) s Measure.count) := by
  classical
  choose c hc using fun i ↦ Set.mem_iUnion.1 (hT i)
  -- Enumerate the families met by the test.
  let e := Fintype.equivFin (Set.range c)
  let φ : Fin (Fintype.card (Set.range c)) → ι := fun j ↦ e.symm j
  let σ := e ∘ Set.rangeFactorization c
  have hσ (i : Fin k) : T i ∈ F (φ (σ i)) := by simpa [φ, σ, Set.rangeFactorization] using hc i
  refine ⟨_, σ, (lawNorm_le_tau_mul_eLpNorm_blocks hg hu σ (G := fun j ↦ F (φ j)) hσ hx).trans ?_⟩
  gcongr
  calc
    _ ≤ eLpNorm (fun j ↦ familyBound g p p (F (φ j))) r Measure.count *
          eLpNorm (fun j ↦ lawNorm g p (fun i ↦ if σ i = j then x i else 0)) s Measure.count := by
      simpa only [one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos
        (fun a b : ℝ≥0∞ ↦ a * b) 1 (fun _ _ ↦ .of_discrete)
        (.of_forall fun _ ↦ by simp only [eNorm_eq_self, one_mul, le_rfl])
        (zero_lt_one.trans_le Fact.out) (μ := Measure.count) (p := r) (q := s) (r := p)
    _ ≤ _ := by
      gcongr
      exact eLpNorm_comp_count_le_of_injective (Subtype.val_injective.comp e.symm.injective)
        fun j ↦ familyBound g p p (F j)

/-- Cotype `q` of the source recombines the input blocks of a random sum: the `ℓ^q` norm of their
random norms at moment `q` is at most the cotype constant times the random norm of the whole
input. -/
private theorem eLpNorm_lawNorm_ite_le_cot_mul (hg : SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {k m : ℕ} (σ : Fin k → Fin m) (x : Fin k → X) :
    eLpNorm (fun j ↦ lawNorm g q (fun i ↦ if σ i = j then x i else 0)) q Measure.count ≤
      TypeCotype.cot X u q q * lawNorm g q x := by
  classical
  have := hu.isNegInvariant
  simp only [lawNorm_ite_eq]
  have hpi := eLpNorm_count_eLpNorm_eval_piLp (μ := Measure.pi fun _ : Fin k ↦ g) (p := q)
    (fun z : Fin k → 𝕜 ↦ WithLp.toLp q (fun j ↦ ∑ i with σ i = j, z i • x i))
  simp only at hpi
  rw [hpi, lawNorm_eq_eLpNorm_lawNorm_sum_fiber hg hu.ae_norm_eq_one σ x]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q
    ((PiLp.continuous_toLp q _).comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [eNorm_eq_self, ← ofReal_norm]
      exact TypeCotype.ofReal_norm_toLp_le_cot_mul_of_ae_norm_eq_one hu.ae_norm_eq_one Fact.out _)

/-- **Unions of families through type and cotype.** Let `u` be a unit law and `g` a
field-symmetric probability law. For `1 ≤ p` and `1 / p = 1 / r + 1 / q`, the family bound with
output moment `p` and input moment `q` of a countable union of operator families is at most the
type-`p` constant of the target times the cotype-`q` constant of the source, both for `u`, times
the `ℓʳ` norm of the equal-moment family bounds at `p`. -/
theorem familyBound_iUnion_le_tau_mul_cot_mul_eLpNorm (hg : SymmetricLaw 𝕜 id g)
    (hu : IsUnitLaw u) {q r : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderTriple r q p]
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
        (eLpNorm_lawNorm_ite_le_cot_mul hg hu σ x)
      simpa only [eNorm_eq_self] using lawNorm_mono_exponent hpq _
    _ = _ := by ring

/-- **Unions of families through type alone.** Let `u` be a unit law and `g` a field-symmetric
probability law. For `1 ≤ p`, the equal-moment family bound at `p` of a countable union of
operator families is at most the type-`p` constant of the target for `u` times the `ℓᵖ` norm of
the family bounds. This is the endpoint `q = ∞` of
`TauCeti.RBounded.familyBound_iUnion_le_tau_mul_cot_mul_eLpNorm`, with the input moment improved
from `∞` to `p` and without a cotype factor. -/
theorem familyBound_iUnion_le_tau_mul_eLpNorm (hg : SymmetricLaw 𝕜 id g) (hu : IsUnitLaw u)
    [Fact (1 ≤ p)] (F : ι → Set (X →L[𝕜] Y)) :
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
      rw [eLpNorm_count_top]
      exact iSup_le fun j ↦ by
        simpa only [eNorm_eq_self] using lawNorm_ite_le hg hu Fact.out σ x j
    _ = _ := by ring

end TauCeti.RBounded
