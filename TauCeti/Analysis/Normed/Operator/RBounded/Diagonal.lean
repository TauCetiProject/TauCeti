/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.ProductRandomization
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Family bounds for arrays with product randomization

Let `S` be a family of operators `X →L[𝕜] Y` and let a sign-symmetric unimodular law `u`, such as
real signs or complex phases, randomize finite arrays by products `εᵢ ε'ⱼ` of a row and a column
coefficient from two independent families (`MeasureTheory.Measure.doubleNorm`). Applying an
operator of `S` to each entry of an array costs at most

`αq⁺(X) * αp⁻(Y) * familyBound u p q S`

from a nonzero input moment `q` to the output moment `p` in this product-randomized norm,
independently of the size of the array (`TauCeti.RBounded.doubleNorm_apply_le`). Here `αq⁺(X)`
and `αp⁻(Y)` are the comparison constants `TauCeti.TypeCotype.alphaPlus` and
`TauCeti.TypeCotype.alphaMinus` between independent entries and products of independent families.

Read the column index of an array as the coordinate of a finite random sum and the row index as
the index of a finite test. Then the estimate is the finite test for the family of diagonal
operators `(xⱼ) ↦ (Tⱼ xⱼ)` with entries `Tⱼ ∈ S`, acting on finite random sums, with a bound
uniform in their length.

If the operator depends only on the row index, no comparison constants are needed: conditioning on
the column coefficients leaves the finite test of the family, and the cost is
`familyBound ν p p S` for every sign-symmetric probability law `ν` with a finite moment
(`MeasureTheory.MemLp.doubleNorm_apply_fst_le`).

The proof of the general estimate passes to independent entries on the input, applies the finite
test of the family to the flattened array, and returns to products of independent families on the
output.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 8.1.17–8.1.18, pp. 177–178.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.RBounded

section RowOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SecondCountableTopology 𝕜] [NeZero (2 : 𝕜)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} [ν.IsNegInvariant] [IsProbabilityMeasure ν] {p : ℝ≥0∞}
  {S : Set (X →L[𝕜] Y)} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Operators depending only on the row.** Applying one operator `T i ∈ S` to all entries of the
`i`-th row of an array costs at most `familyBound ν p p S` in the double random norm, without
comparison constants of the spaces. This holds for a sign-symmetric probability coefficient law
with a finite scalar moment of order `p`, over a field in which `2 ≠ 0`. -/
theorem _root_.MeasureTheory.MemLp.doubleNorm_apply_fst_le (hν : MemLp id p ν)
    {T : ι → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) (x : ι × κ → X) :
    doubleNorm ν p (fun ij ↦ T ij.1 (x ij)) ≤ familyBound ν p p S * doubleNorm ν p x := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [doubleNorm_eq_eLpNorm_lawNorm_left, doubleNorm_eq_eLpNorm_lawNorm_left]
  rcases eq_or_ne (eLpNorm id p ν) 0 with h0 | h0
  · -- If the scalar moment vanishes, then so do all random norms.
    simp [lawNorm_eq_zero_of_eLpNorm_eq_zero hp h0]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_lawNorm_apply fun i ↦
    (by fun_prop : Continuous fun w : κ → 𝕜 ↦ ∑ j, w j • T i (x (i, j))).stronglyMeasurable
    ).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  -- For fixed column coefficients this is the finite test of the family.
  let e := (Fintype.equivFin ι).symm
  have h := lawNorm_le_familyBound_mul_of_memLp (p := p) hν h0 (fun k ↦ hT (e k))
    fun k ↦ ∑ j, w j • x (e k, j)
  simpa only [eNorm_eq_self, _root_.map_sum, map_smul, Function.comp_def] using
    ((lawNorm_comp_equiv e fun i ↦ T i (∑ j, w j • x (i, j))).symm.trans_le h).trans_eq
      (congrArg _ (lawNorm_comp_equiv e fun i ↦ ∑ j, w j • x (i, j)))

end RowOperators

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {u : Measure 𝕜} [IsProbabilityMeasure u] [u.IsNegInvariant] {p q : ℝ≥0∞}
  {S : Set (X →L[𝕜] Y)} {m n : ℕ}

/-- **Diagonal operators on arrays with product randomization.** For a sign-symmetric unimodular
law `u` and a family `S` of operators, applying operators `F (i, j) ∈ S` entrywise to an array
bounds the output random norm at moment `p`, with products of independent row and column
coefficients, by `αq⁺(X) * αp⁻(Y) * familyBound u p q S` times the input random norm at moment `q`.
This holds at all moments, including infinity, provided the input moment `q` is nonzero, and for
arrays of every size. -/
theorem doubleNorm_apply_le (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (hq : q ≠ 0)
    {F : Fin m × Fin n → X →L[𝕜] Y} (hF : ∀ ij, F ij ∈ S) (x : Fin m × Fin n → X) :
    doubleNorm u p (fun ij ↦ F ij (x ij)) ≤
      TypeCotype.alphaPlus X u q * TypeCotype.alphaMinus Y u p * familyBound u p q S *
        doubleNorm u q x := by
  rcases eq_or_ne (lawNorm u q x) 0 with hx | hx
  · -- A vanishing input random norm forces the array to vanish.
    rw [lawNorm_def, eLpNorm_eq_zero_iff hq] at hx
    have hx0 : x = 0 := eq_zero_of_ae_sum_smul_eq_zero hu hx
    have hFx : (fun ij ↦ F ij (x ij)) = 0 := funext fun ij ↦ by simp [hx0]
    rw [hFx, doubleNorm_zero]
    exact zero_le
  have htop : lawNorm u q x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lawNorm_le_sum_norm_of_ae_norm_le_one (hu.mono fun _ hz ↦ hz.le) x)
  -- Pass to independent entries on the output, apply the flattened test, and return to products
  -- of independent families on the input.
  calc
    doubleNorm u p (fun ij ↦ F ij (x ij)) ≤
        TypeCotype.alphaMinus Y u p * lawNorm u p (fun ij ↦ F ij (x ij)) :=
      TypeCotype.doubleNorm_le_alphaMinus_mul hu _
    _ ≤ TypeCotype.alphaMinus Y u p * (familyBound u p q S * lawNorm u q x) := by
      gcongr
      exact (ENNReal.div_le_iff_le_mul (.inl hx) (.inl htop)).1
        (div_le_familyBound_of_fintype hF x)
    _ ≤ TypeCotype.alphaMinus Y u p *
        (familyBound u p q S * (TypeCotype.alphaPlus X u q * doubleNorm u q x)) := by
      gcongr
      exact TypeCotype.lawNorm_le_alphaPlus_mul hu x
    _ = _ := by ring

end TauCeti.RBounded
