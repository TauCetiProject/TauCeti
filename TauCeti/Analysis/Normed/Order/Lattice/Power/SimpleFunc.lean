/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Power.Basic
public import TauCeti.MeasureTheory.Function.Lp.Integral.Disjoint

/-!
# Lattice power means of simple functions

For a simple function `f = ∑ i, 𝟙_{A i} x i` on disjoint cells, the lattice analogue of its
`L^p` norm is the lattice power sum of the values weighted by `μ(A i) ^ (1 / p)`.
It is intrinsically the least upper bound of all vector integrals `∫ g • f` as `g` ranges over
the scalar unit ball of the conjugate space. In particular it depends only on the `L^p` class
and is unchanged by refining the cells. This lets lattice concavity estimates be stated without
choosing representatives.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Appendix F and §7.2, pp. 86–88.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On disjoint measurable cells of finite measure, the weighted lattice power sum is exactly
the least upper bound of the integrals against the conjugate unit ball. Null cells contribute
zero, including when `p = 1`. -/
theorem latticePower_iff_isLUB_integral_smul_sum_indicatorConstLp [PartialOrder E]
    (hp : p ≠ ∞) {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hμ : ∀ i, μ (A i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → E) {u : E} :
    LatticePower p (fun i ↦ μ.real (A i) ^ p.toReal⁻¹ • x i) u ↔
      IsLUB ((fun g : Lp ℝ p.conjExponent μ ↦
        ∫ a, g a • (∑ i, indicatorConstLp p (hA i) (hμ i) (x i)) a ∂μ) '' {g | ‖g‖ ≤ 1}) u := by
  have heq := congrArg (Set.image (fun b : ι → ℝ ↦ ∑ i, b i • x i))
    (image_setIntegral_setOf_norm_le_one (E := ℝ) (q := p.conjExponent) hp hA hμ hd)
  have hcomm (i : ι) (b : ℝ) :
      (μ.real (A i) ^ p.toReal⁻¹ • b) • x i = b • μ.real (A i) ^ p.toReal⁻¹ • x i := by
    rw [smul_assoc, smul_comm]
  simp only [Set.image_image, hcomm] at heq
  have hint (g : Lp ℝ p.conjExponent μ) (i : ι) : IntegrableOn g (A i) μ :=
    integrableOn_Lp_of_measure_ne_top g (ENNReal.HolderConjugate.one_le _ p) (hμ i)
  simp_rw [fun g ↦ integral_smul_sum_indicatorConstLp (p := p) hA hμ x (hint g), heq]
  simp only [latticePower_iff, IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds,
    Set.forall_mem_image, Set.mem_ofPred_eq]

end TauCeti

namespace MeasureTheory.Lp.simpleFunc

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [PosSMulMono ℝ E]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The lattice power mean exists for every simple function in `L^p` of a real Banach
lattice, for `1 ≤ p < ∞`, on an arbitrary measure space. -/
theorem exists_isLUB_integral_smul (f : Lp.simpleFunc E p μ) (hp : p ≠ ∞) :
    ∃ u, IsLUB ((fun g : Lp ℝ p.conjExponent μ ↦
      ∫ a, g a • (f : Lp E p μ) a ∂μ) '' {g | ‖g‖ ≤ 1}) u := by
  classical
  obtain ⟨hμ, hd, hf⟩ := TauCeti.exists_eq_sum_indicatorConstLp_fiber hp
    (toSimpleFunc_eq_toFun f).symm
  rw [hf]
  simp_rw [← TauCeti.latticePower_iff_isLUB_integral_smul_sum_indicatorConstLp hp _ hμ hd]
  have : IsOrderedModule ℝ E := .of_smul_nonneg fun _ ha _ hb ↦ smul_nonneg ha hb
  exact (TauCeti.existsUnique_latticePower _ _).exists

end MeasureTheory.Lp.simpleFunc
