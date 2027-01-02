/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Holder

/-!
# Coordinate operators with operator coefficients

Let `a i ∈ Lʳ(ν)` be finitely many scalar coordinates and let `b i ∈ L^q(μ)` be scalar tests, with
`q` conjugate to `p`. For bounded operators `T i : E → G` between Banach spaces, the *diagonal
coordinate operator* `F ↦ ∑ i, a i ⊗ T i (∫ conj (b i) • F)` maps `Lᵖ(μ; E)` to `Lʳ(ν; G)`. It takes
the moments of `F` against the tests, applies `T i` to the `i`-th moment, and synthesizes with the
coordinates.

If `b` is biorthogonal to scalar coordinates `c i ∈ Lᵖ(μ)`, then the operator sends the coefficient
sum `∑ i, c i ⊗ x i` to `∑ i, a i ⊗ T i (x i)`
(`TauCeti.diagonalCoordinateOperator_sum_toSpanSingleton_compLp`). So it extends the diagonal action
of the operators `T i` from coefficient sums to the whole space `Lᵖ(μ; E)`. This is what
interpolation of estimates for diagonal actions needs, because interpolation applies to operators on
`Lᵖ(μ; E)` and not directly to operators on its subspace of coefficient sums.

If the sums `∑ i, a i ⊗ T i (x i)` are bounded by `M` times the sums `∑ i, c i ⊗ x i`, then the
operator is bounded by `M` times the coordinate operator into the `c` coordinates
(`TauCeti.eNorm_diagonalCoordinateOperator_le_mul_of_forall_sum_le`). Thus an estimate between
coefficient sums extends to the whole space at the cost of one projection norm.

For `T i = id` the operator is `TauCeti.finiteCoordinateOperator`
(`TauCeti.diagonalCoordinateOperator_id`). Diagonal coordinate operators with values in different
spaces are compatible if their coefficients are (`TauCeti.ae_map_diagonalCoordinateOperator_eq`).
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω Ω' ι 𝕜 E G : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G] [CompleteSpace G]
  {μ : Measure Ω} {ν : Measure Ω'} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderConjugate q p]

/-- The diagonal coordinate operator `F ↦ ∑ i, a i ⊗ T i (∫ conj (b i) • F)` from `Lᵖ(μ; E)` to
`Lʳ(ν; G)`, for scalar coordinates `a i`, conjugate-exponent tests `b i` and bounded operators
`T i : E → G`. The formula is `diagonalCoordinateOperator_apply`. -/
def diagonalCoordinateOperator (a : ι → Lp 𝕜 r ν) (b : ι → Lp 𝕜 q μ) (T : ι → E →L[𝕜] G) :
    Lp E p μ →L[𝕜] Lp G r ν :=
  ∑ i, (finiteCoordinateOperator (fun _ : Unit ↦ a i) fun _ ↦ b i).comp ((T i).compLpL p μ)

variable (a : ι → Lp 𝕜 r ν) (b : ι → Lp 𝕜 q μ) (T : ι → E →L[𝕜] G)

/-- The diagonal coordinate operator is a sum of coordinate operators with a single coordinate,
applied to the functions `T i ∘ F`. -/
private theorem diagonalCoordinateOperator_eq_sum (F : Lp E p μ) :
    diagonalCoordinateOperator a b T F =
      ∑ i, finiteCoordinateOperator (fun _ : Unit ↦ a i) (fun _ ↦ b i) ((T i).compLp F) := by
  simp only [diagonalCoordinateOperator, sum_apply, comp_apply, compLpL_apply]

/-- The diagonal coordinate operator is the sum of the coordinates `a i` times the images under
`T i` of the vector moments against `b i`. -/
theorem diagonalCoordinateOperator_apply [NormedSpace ℝ E] [CompleteSpace E] (F : Lp E p μ) :
    diagonalCoordinateOperator a b T F =
      ∑ i, (toSpanSingleton 𝕜 (T i (∫ ω, conj (b i ω) • F ω ∂μ))).compLp (a i) := by
  rw [diagonalCoordinateOperator_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint : Integrable (fun ω ↦ conj (b i ω) • F ω) μ :=
    (Lp.memLp (b i)).star.integrable_smul (Lp.memLp F)
  rw [finiteCoordinateOperator_apply, Fintype.sum_unique, ← (T i).integral_comp_comm hint]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [(T i).coeFn_compLp F] with ω hω
  simp only [hω, map_smul]

/-- A samplewise representative of the diagonal coordinate operator. -/
theorem coeFn_diagonalCoordinateOperator [NormedSpace ℝ E] [CompleteSpace E] (F : Lp E p μ) :
    diagonalCoordinateOperator a b T F =ᵐ[ν]
      fun ω ↦ ∑ i, a i ω • T i (∫ η, conj (b i η) • F η ∂μ) := by
  rw [diagonalCoordinateOperator_apply]
  exact Lp.coeFn_sum_toSpanSingleton_compLp Finset.univ a _

/-- With identity coefficients, the diagonal coordinate operator is the finite coordinate
operator. -/
@[simp]
theorem diagonalCoordinateOperator_id :
    (diagonalCoordinateOperator a b fun _ ↦ .id 𝕜 G : Lp G p μ →L[𝕜] Lp G r ν) =
      finiteCoordinateOperator a b := by
  ext1 F
  simp only [diagonalCoordinateOperator_apply, finiteCoordinateOperator_apply, id_apply]

/-- For tests `b` biorthogonal to `c`, the diagonal coordinate operator sends the coefficient sum
`∑ i, c i ⊗ x i` to `∑ i, a i ⊗ T i (x i)`. -/
theorem diagonalCoordinateOperator_sum_toSpanSingleton_compLp [NormedSpace ℝ E] [CompleteSpace E]
    [DecidableEq ι] {c : ι → Lp 𝕜 p μ}
    (hcb : ∀ i j, (∫ ω, c i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (x : ι → E) :
    diagonalCoordinateOperator a b T (∑ i, (toSpanSingleton 𝕜 (x i)).compLp (c i)) =
      ∑ i, (toSpanSingleton 𝕜 (T i (x i))).compLp (a i) := by
  simp only [diagonalCoordinateOperator_apply,
    integral_conj_smul_sum_toSpanSingleton_compLp c b hcb]

variable {a b T}

/-- If the sums `∑ i, a i ⊗ T i (x i)` are bounded by `M` times the coefficient sums
`∑ i, c i ⊗ x i`, then the diagonal coordinate operator with coordinates `a` and coefficients `T` is
bounded by `M` times the coordinate operator into the `c` coordinates, for any tests. -/
theorem eNorm_diagonalCoordinateOperator_le_mul_of_forall_sum_le [NormedSpace ℝ E] [CompleteSpace E]
    {Ω'' : Type*} [MeasurableSpace Ω''] {ρ : Measure Ω''} {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {c : ι → Lp 𝕜 s ρ} {M : ℝ≥0∞} (h : ∀ x : ι → E,
      ‖∑ i, (toSpanSingleton 𝕜 (T i (x i))).compLp (a i)‖ₑ ≤
        M * ‖∑ i, (toSpanSingleton 𝕜 (x i)).compLp (c i)‖ₑ) :
    ‖(diagonalCoordinateOperator a b T : Lp E p μ →L[𝕜] Lp G r ν)‖ₑ ≤
      M * ‖(finiteCoordinateOperator c b : Lp E p μ →L[𝕜] Lp E s ρ)‖ₑ := by
  refine opENorm_le_bound _ fun F ↦ ?_
  rw [mul_assoc, diagonalCoordinateOperator_apply]
  refine (h _).trans ?_
  rw [← finiteCoordinateOperator_apply]
  gcongr
  exact le_opENorm _ F

/-- **Compatibility of diagonal coordinate operators.** Suppose the coordinates and the tests of two
diagonal coordinate operators agree almost everywhere, and let `L` and `L'` be bounded operators
from their target spaces into one Banach space. If `L ∘ T i ∘ F = L' ∘ T' i ∘ F'` almost everywhere
for every `i`, then the images of `F` and `F'` agree almost everywhere after applying `L` and `L'`.
The exponents of the two operators may differ. -/
theorem ae_map_diagonalCoordinateOperator_eq {E' G' H : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedSpace 𝕜 G']
    [CompleteSpace G'] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace 𝕜 H] [CompleteSpace H]
    {p' q' r' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ r')] [ENNReal.HolderConjugate q' p']
    {a' : ι → Lp 𝕜 r' ν} {b' : ι → Lp 𝕜 q' μ} {T' : ι → E' →L[𝕜] G'}
    (ha : ∀ i, a i =ᵐ[ν] a' i) (hb : ∀ i, b i =ᵐ[μ] b' i)
    (L : G →L[𝕜] H) (L' : G' →L[𝕜] H) {F : Lp E p μ} {F' : Lp E' p' μ}
    (h : ∀ i, ∀ᵐ ω ∂μ, L (T i (F ω)) = L' (T' i (F' ω))) :
    ∀ᵐ ω ∂ν, L (diagonalCoordinateOperator a b T F ω) =
      L' (diagonalCoordinateOperator a' b' T' F' ω) := by
  have hi (i : ι) := ae_map_finiteCoordinateOperator_eq (a := fun _ : Unit ↦ a i)
    (b := fun _ ↦ b i) (a' := fun _ ↦ a' i) (b' := fun _ ↦ b' i) (fun _ ↦ ha i) (fun _ ↦ hb i) L L'
    (F := (T i).compLp F) (F' := (T' i).compLp F') (by
      filter_upwards [h i, (T i).coeFn_compLp F, (T' i).coeFn_compLp F'] with ω h₁ h₂ h₃
      rw [h₂, h₃, h₁])
  simp only [diagonalCoordinateOperator_eq_sum]
  filter_upwards [ae_all_iff.2 hi, Lp.coeFn_finsetSum Finset.univ fun i ↦
      finiteCoordinateOperator (fun _ : Unit ↦ a i) (fun _ ↦ b i) ((T i).compLp F),
    Lp.coeFn_finsetSum Finset.univ fun i ↦
      finiteCoordinateOperator (fun _ : Unit ↦ a' i) (fun _ ↦ b' i) ((T' i).compLp F')]
    with ω h₁ h₂ h₃
  simp only [h₂, h₃, Finset.sum_apply, map_sum, h₁]

end TauCeti
