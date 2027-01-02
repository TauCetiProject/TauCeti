/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Integral
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Diagonal
public import TauCeti.Probability.RandomSums.FirstChaos.Couple
import Mathlib.Order.Filter.AtTopBot.Finset
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic

/-!
# Truncations of coefficient sums

Let `a` be a family of scalar coordinates in `Lᵖ(μ)` with biorthogonal tests `b`. For a finite set
`t` of indices, the truncation `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) f` is a continuous linear map from
`Lᵖ(μ; E)` into the closed span `firstChaos a E` of the coefficient sums,
`TauCeti.BiorthogonalAt.truncation`. As an operator on `Lᵖ(μ; E)` it is the finite biorthogonal
projection of the coordinates in `t` (`TauCeti.BiorthogonalAt.subtypeL_comp_truncation`), and it has
the same norm (`TauCeti.BiorthogonalAt.norm_truncation`). It keeps the terms `a i ⊗ x` with `i ∈ t`
and deletes the others.

Let `T i : E → G` be bounded operators and let `γ i` be scalar functions in `Lʳ(ν)`. If the sums
`∑ i ∈ t, γ i • T i (x i)` are bounded by `M` times the coefficient sums `∑ i ∈ t, a i • x i`, then
the diagonal coordinate operator with these coefficients is an operator on the whole space
`Lᵖ(μ; E)` with norm at most `M` times the norm of the truncation
(`TauCeti.BiorthogonalAt.eNorm_diagonalCoordinateOperator_le_eNorm_truncation_mul`). In this form
estimates between coefficient sums can be interpolated
(`TauCeti.BiorthogonalAt.eLpNorm_sum_smul_le_of_norm_diagonalCoordinateOperator_le`).

Truncations commute with bounded operators between the coefficient spaces
(`TauCeti.BiorthogonalAt.compLp_truncation`). Hence their norms on `Lᵖ(μ; E)` are controlled by
their norms on `Lᵖ(μ; F)` if `E` embeds isomorphically into `F`
(`TauCeti.BiorthogonalAt.norm_truncation_le_of_antilipschitzWith`).

If arbitrarily large truncations are bounded by one constant on the closed span, then they
approximate each of its elements (`TauCeti.BiorthogonalAt.eventually_dist_truncation_lt`). The
truncations of two functions that agree almost everywhere in the ambient space of a compatible
couple `(X₀, X₁)` have coefficients in `X₀ ∩ X₁`. Hence, if arbitrarily large truncations are
uniformly bounded on both spans, the finite sums `∑ i, a i ⊗ w i` with `w i ∈ X₀ ∩ X₁` are dense
in the intersection of the two spans (`TauCeti.CompatibleCouple.dense_iSup_range_chaosTermInter`).

These facts identify spaces interpolated between the two spans. Let `T` be a continuous linear map
from such a space, in which the intersection of the spans is dense, into `Lᵖ(μ; W)`, and suppose
that `T` sends `a i ⊗ w` with `w ∈ X₀ ∩ X₁` to `a i ⊗ k w`, for a map `k` from `X₀ ∩ X₁` to `W`.
Then `T` takes its values in the closed span `firstChaos a W`
(`TauCeti.CompatibleCouple.mem_firstChaos_of_apply_chaosTermInter`). It is onto this span if
its domain is complete, `T` is bounded below and `k` has dense range
(`TauCeti.CompatibleCouple.range_eq_firstChaos_of_apply_chaosTermInter`). Lower bounds follow by
interpolating truncations: if arbitrarily large truncations are uniformly bounded on the two Bochner
spaces, then the elements fixed by such a map from the Bochner couple to the couple of spans are
dense in the intersection
(`TauCeti.CompatibleCouple.dense_setOf_exists_bochnerCouple_map_fixing`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and 7.4.15–7.4.17, pp. 29–33 and 118–121.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

/-- A diagonal coordinate operator takes its values in the closed span of the coefficient sums of
its coordinates. -/
theorem diagonalCoordinateOperator_mem_firstChaos {Ω Ω' ι 𝕜 E G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    [CompleteSpace G] {μ : Measure Ω} {ν : Measure Ω'} {p q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] [ENNReal.HolderConjugate q p] (a : ι → Lp 𝕜 r ν) (b : ι → Lp 𝕜 q μ)
    (T : ι → E →L[𝕜] G) (F : Lp E p μ) :
    diagonalCoordinateOperator a b T F ∈ firstChaos a G := by
  rw [diagonalCoordinateOperator_apply]
  exact Submodule.sum_mem _ fun i _ ↦ compLp_toSpanSingleton_mem_firstChaos a i _

section Truncation

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}

namespace BiorthogonalAt

variable (h : BiorthogonalAt a b p μ) (t : Finset ι)

variable (E) in
/-- The truncation `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) f` of `Lᵖ(μ; E)` to a finite set `t` of
coordinates, with values in the closed span of the coefficient sums. It is the finite biorthogonal
projection of the coordinates in `t`. -/
def truncation : Lp E p μ →L[𝕜] firstChaos h.coord E :=
  (finiteCoordinateOperator (fun i : t ↦ h.coord i)
    (fun i : t ↦ (h.memLp_right i).toLp (b i))).codRestrict _ fun f ↦ by
      rw [finiteCoordinateOperator_apply]
      exact Submodule.sum_mem _ fun i _ ↦ compLp_toSpanSingleton_mem_firstChaos h.coord i _

/-- As an operator on `Lᵖ(μ; E)`, the truncation to `t` is the finite biorthogonal projection of the
coordinates in `t`. Hence bounds for such projections, as
`TauCeti.norm_finiteCoordinateOperator_le`, apply to truncations. -/
@[simp]
theorem subtypeL_comp_truncation :
    (firstChaos h.coord E).subtypeL.comp (h.truncation E t) =
      finiteCoordinateOperator (fun i : t ↦ h.coord i)
        (fun i : t ↦ (h.memLp_right i).toLp (b i)) := by
  ext1 f
  rw [comp_apply, Submodule.subtypeL_apply, truncation, coe_codRestrict_apply]

/-- The truncation to `t` has the norm of the finite biorthogonal projection of the coordinates in
`t`. -/
theorem norm_truncation :
    ‖h.truncation E t‖ = ‖(finiteCoordinateOperator (fun i : t ↦ h.coord i)
      (fun i : t ↦ (h.memLp_right i).toLp (b i)) : Lp E p μ →L[𝕜] Lp E p μ)‖ := by
  rw [← h.subtypeL_comp_truncation t]
  exact ((firstChaos h.coord E).subtypeₗᵢ.norm_toContinuousLinearMap_comp).symm

/-- An estimate for a diagonal action on coefficient sums extends to the whole Bochner space through
the projection onto the coordinates: if `‖∑ i ∈ t, γ i • T i (x i)‖ ≤ M * ‖∑ i ∈ t, a i • x i‖` for
all `x`, then the diagonal coordinate operator with coordinates `γ i`, tests `b i` and coefficients
`T i` has norm at most `M` times the norm of the truncation. -/
theorem eNorm_diagonalCoordinateOperator_le_eNorm_truncation_mul {Ω' G : Type*}
    [MeasurableSpace Ω'] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    [CompleteSpace G] {ν : Measure Ω'} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {γ : ι → Ω' → 𝕜} {t : Finset ι} (hγ : ∀ i : t, MemLp (γ i) r ν) {T : ι → E →L[𝕜] G} {M : ℝ≥0∞}
    (hM : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T i (x i)) r ν ≤
      M * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) p μ) :
    ‖(diagonalCoordinateOperator (fun i : t ↦ (hγ i).toLp (γ i))
        (fun i : t ↦ (h.memLp_right i).toLp (b i)) (fun i : t ↦ T i) :
          Lp E p μ →L[𝕜] Lp G r ν)‖ₑ ≤ ‖h.truncation E t‖ₑ * M := by
  rw [mul_comm, ← ofReal_norm (h.truncation E t), h.norm_truncation, ofReal_norm]
  refine eNorm_diagonalCoordinateOperator_le_mul_of_forall_sum_le fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Subtype.val_injective.surjective_comp_right x
  simp only [BiorthogonalAt.coord_def, Function.comp_apply]
  rw [enorm_sum_toSpanSingleton_compLp_toLp hγ fun i ↦ T i (x i),
    enorm_sum_toSpanSingleton_compLp_toLp (fun i : t ↦ h.memLp_left i) x]
  exact hM x

/-- A geometric mean bound for a diagonal coordinate operator transfers endpoint estimates
`‖∑ i, γ i • Tₖ i (x i)‖ ≤ Mₖ * ‖∑ i, a i • x i‖` between coefficient sums to the spaces `E` and
`G`. At each endpoint the norm bound `Kₖ` for the truncation accounts for extending the estimate
from sums to the entire Bochner space. The input and output exponents may differ. -/
theorem eLpNorm_sum_smul_le_of_norm_diagonalCoordinateOperator_le
    {Ω' G X₀ Y₀ X₁ Y₁ : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G] [CompleteSpace G]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
    {p₀ p₁ r₀ r₁ r : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
    [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r)]
    (h₀ : BiorthogonalAt a b p₀ μ) (h₁ : BiorthogonalAt a b p₁ μ)
    {γ : ι → Ω' → 𝕜} {t : Finset ι} (hγ : ∀ i : t, MemLp (γ i) r ν)
    (hγ₀ : ∀ i : t, MemLp (γ i) r₀ ν) (hγ₁ : ∀ i : t, MemLp (γ i) r₁ ν)
    {T : ι → E →L[𝕜] G} {T₀ : ι → X₀ →L[𝕜] Y₀} {T₁ : ι → X₁ →L[𝕜] Y₁}
    {K₀ K₁ M₀ M₁ : ℝ≥0∞} (hK₀ : ‖h₀.truncation X₀ t‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ t‖ₑ ≤ K₁)
    (hM₀ : ∀ x : ι → X₀, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T₀ i (x i)) r₀ ν ≤
      M₀ * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) p₀ μ)
    (hM₁ : ∀ x : ι → X₁, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T₁ i (x i)) r₁ ν ≤
      M₁ * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) p₁ μ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hT : ‖(diagonalCoordinateOperator (fun i : t ↦ (hγ i).toLp (γ i))
        (fun i : t ↦ (h.memLp_right i).toLp (b i)) (fun i : t ↦ T i) :
          Lp E p μ →L[𝕜] Lp G r ν)‖ ≤
      ‖(diagonalCoordinateOperator (fun i : t ↦ (hγ₀ i).toLp (γ i))
        (fun i : t ↦ (h₀.memLp_right i).toLp (b i)) (fun i : t ↦ T₀ i) :
          Lp X₀ p₀ μ →L[𝕜] Lp Y₀ r₀ ν)‖ ^ (1 - θ) *
      ‖(diagonalCoordinateOperator (fun i : t ↦ (hγ₁ i).toLp (γ i))
        (fun i : t ↦ (h₁.memLp_right i).toLp (b i)) (fun i : t ↦ T₁ i) :
          Lp X₁ p₁ μ →L[𝕜] Lp Y₁ r₁ ν)‖ ^ θ)
    (y : ι → E) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T i (y i)) r ν ≤
      (K₀ * M₀) ^ (1 - θ) * (K₁ * M₁) ^ θ * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • y i) p μ := by
  classical
  have heq := diagonalCoordinateOperator_sum_toSpanSingleton_compLp
    (fun i : t ↦ (hγ i).toLp (γ i)) _ (fun i : t ↦ T i) (fun i j : t ↦ by
      simpa only [Subtype.ext_iff] using h.integral_toLp_mul_conj (i : ι) j) fun i : t ↦ y i
  rw [← enorm_sum_toSpanSingleton_compLp_toLp hγ fun i ↦ T i (y i),
    ← enorm_sum_toSpanSingleton_compLp_toLp (fun i : t ↦ h.memLp_left i) y, ← heq]
  refine ContinuousLinearMap.le_of_opENorm_le _ ?_ _
  refine ((enorm_le_ofReal_mul_rpow_mul_rpow_iff zero_le_one hθ).2
    (hT.trans_eq (one_mul _).symm)).trans ?_
  rw [ENNReal.ofReal_one, one_mul]
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  gcongr
  · exact (h₀.eNorm_diagonalCoordinateOperator_le_eNorm_truncation_mul hγ₀ hM₀).trans
      (mul_le_mul_left hK₀ _)
  · exact hθ.1
  · exact (h₁.eNorm_diagonalCoordinateOperator_le_eNorm_truncation_mul hγ₁ hM₁).trans
      (mul_le_mul_left hK₁ _)

/-- The truncation is the sum of the terms `a i ⊗ ∫ conj (b i) f` for `i ∈ t`. -/
theorem truncation_apply (f : Lp E p μ) :
    h.truncation E t f = ∑ i ∈ t, chaosTerm h.coord i (∫ ω, conj (b i ω) • f ω ∂μ) := by
  ext1
  rw [truncation, coe_codRestrict_apply, finiteCoordinateOperator_apply,
    ← Finset.sum_coe_sort t, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_chaosTerm]
  congr 2
  exact integral_congr_ae ((h.memLp_right i).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

/-- The truncation as an element of `Lᵖ(μ; E)`. -/
theorem coe_truncation_apply (f : Lp E p μ) :
    (h.truncation E t f : Lp E p μ) =
      ∑ i ∈ t, (toSpanSingleton 𝕜 (∫ ω, conj (b i ω) • f ω ∂μ)).compLp (h.coord i) := by
  rw [truncation_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ coe_chaosTerm h.coord i _

/-- Almost everywhere, a finite truncation is the sum of the original scalar coordinates
weighted by the corresponding vector moments of the input. -/
theorem coeFn_truncation (f : Lp E p μ) :
    ⇑(h.truncation E t f : Lp E p μ) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ t, a i ω • ∫ η, conj (b i η) • f η ∂μ := by
  rw [h.coe_truncation_apply]
  refine (Lp.coeFn_sum_toSpanSingleton_compLp t h.coord _).trans ?_
  filter_upwards [t.eventually_all.2 fun i _ ↦ h.coeFn_coord i] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]

/-- The norm of the truncation of `f` to `t` is the `Lᵖ` norm of the sum `∑ i ∈ t, a i • x i` with
the coefficients `x i = ∫ conj (b i) • f` of `f`. -/
theorem enorm_truncation_apply_eq_eLpNorm (f : Lp E p μ) :
    ‖h.truncation E t f‖ₑ =
      eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • ∫ ω', conj (b i ω') • f ω' ∂μ) p μ := by
  rw [← ofReal_norm (h.truncation E t f), ← Submodule.norm_coe, ofReal_norm,
    h.coe_truncation_apply, ← Finset.sum_coe_sort t]
  simp only [h.coord_def]
  exact enorm_sum_toSpanSingleton_compLp_toLp (fun i : t ↦ h.memLp_left i)
    fun i : ι ↦ ∫ ω, conj (b i ω) • f ω ∂μ

/-- A truncation keeps the terms with index in `t` and deletes the others. -/
@[simp]
theorem truncation_toSpanSingleton_compLp [DecidableEq ι] (j : ι) (x : E) :
    h.truncation E t ((toSpanSingleton 𝕜 x).compLp (h.coord j)) =
      if j ∈ t then chaosTerm h.coord j x else 0 := by
  rw [truncation_apply]
  simp only [h.integral_conj_smul_toSpanSingleton_compLp]
  rw [← Finset.sum_ite_eq t j fun i ↦ chaosTerm h.coord i x]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- A finite truncation acts on the scalar factor of an elementary tensor. -/
theorem coe_truncation_toSpanSingleton_compLp (φ : Lp 𝕜 p μ) (x : E) :
    (h.truncation E t ((toSpanSingleton 𝕜 x).compLp φ) : Lp E p μ) =
      (toSpanSingleton 𝕜 x).compLpL p μ
        (∑ i ∈ t, (∫ ω, φ ω * conj (b i ω) ∂μ) • h.coord i) := by
  rw [h.truncation_apply, Submodule.coe_sum, map_sum]
  simp only [coe_chaosTerm, Lp.integral_smul_toSpanSingleton_compLp, map_smul,
    SetLike.val_smul, compLpL_apply]

/-- A truncation to a set containing an index fixes the terms with this index, so its norm is at
least one if `E` is nontrivial. -/
theorem one_le_eNorm_truncation [Nontrivial E] {i : ι} (hi : i ∈ t) :
    1 ≤ ‖h.truncation E t‖ₑ := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hle := (h.truncation E t).le_opNorm ((toSpanSingleton 𝕜 x).compLp (h.coord i))
  rw [h.truncation_toSpanSingleton_compLp, ite_eq_left hi, ← Submodule.norm_coe,
    coe_chaosTerm] at hle
  rw [← ofReal_norm, ENNReal.one_le_ofReal]
  refine le_of_mul_le_mul_right ((one_mul _).trans_le hle) (norm_pos_iff.2 fun h0 ↦ hx ?_)
  have hx' := h.integral_conj_smul_toSpanSingleton_compLp i i x
  rw [h0, ite_eq_left rfl] at hx'
  rw [← hx']
  exact integral_eq_zero_of_ae ((Lp.coeFn_zero E p μ).mono fun ω hω ↦ by
    simp only [hω, Pi.zero_apply, smul_zero])

/-- Sufficiently large truncations fix a given finite coefficient sum. -/
theorem eventually_truncation_synthesis_eq (c : ι →₀ E) :
    ∀ᶠ t in atTop, h.truncation E t (firstChaos.synthesis h.coord c : Lp E p μ) =
      firstChaos.synthesis h.coord c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    filter_upwards [hc, hd] with t h₁ h₂
    rw [map_add, Submodule.coe_add, map_add, h₁, h₂]
  | single i x =>
    filter_upwards [eventually_finset_mem_atTop i] with t hi
    rw [firstChaos.synthesis_single, coe_chaosTerm, h.truncation_toSpanSingleton_compLp,
      ite_eq_left hi]

/-- **Approximation by truncations.** For an element `f` of the closed span and `ε > 0`, every
sufficiently large truncation that is bounded by `M` on the closed span moves `f` by less than
`ε`. -/
theorem eventually_dist_truncation_lt (f : firstChaos h.coord E) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, (∀ g : firstChaos h.coord E, ‖h.truncation E t (g : Lp E p μ)‖ ≤ M * ‖g‖) →
      dist (h.truncation E t (f : Lp E p μ)) f < ε := by
  have hlim := tendsto_apply_of_dense (firstChaos.denseRange_synthesis h.coord)
    (l := atTop ⊓ 𝓟 {t | ∀ g : firstChaos h.coord E, ‖h.truncation E t (g : Lp E p μ)‖ ≤ M * ‖g‖})
    (f := fun t ↦ (h.truncation E t).comp (firstChaos h.coord E).subtypeL)
    (g := .id 𝕜 (firstChaos h.coord E)) (C := |M|) ?_ ?_ f
  · exact eventually_inf_principal.1 (Metric.tendsto_nhds.1 hlim ε hε)
  · exact eventually_inf_principal.2 (.of_forall fun t ht ↦ opNorm_le_bound _ (abs_nonneg M)
      fun g ↦ (ht g).trans (by gcongr; exact le_abs_self M))
  · rintro _ ⟨c, rfl⟩
    exact tendsto_nhds_of_eventually_eq
      ((h.eventually_truncation_synthesis_eq c).filter_mono inf_le_left)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Naturality of truncations.** Truncating commutes with applying a bounded linear map
`T : E →L[𝕜] F` to the values. -/
theorem compLp_truncation (T : E →L[𝕜] F) (f : Lp E p μ) :
    T.compLp (h.truncation E t f : Lp E p μ) = h.truncation F t (T.compLp f) := by
  simpa only [← subtypeL_comp_truncation, comp_apply, Submodule.subtypeL_apply] using
    compLp_finiteCoordinateOperator (fun i : t ↦ h.coord i)
      (fun i : t ↦ (h.memLp_right i).toLp (b i)) T f

/-- Bounds for truncations pass to spaces that embed isomorphically: if `T : E →L[𝕜] F` is bounded
below, with `‖x‖ ≤ B * ‖T x‖`, then the truncation on `Lᵖ(μ; E)` has norm at most `B * ‖T‖` times
the norm of the truncation on `Lᵖ(μ; F)`. -/
theorem norm_truncation_le_of_antilipschitzWith {T : E →L[𝕜] F} {B : ℝ≥0}
    (hT : AntilipschitzWith B T) :
    ‖h.truncation E t‖ ≤ B * ‖h.truncation F t‖ * ‖T‖ := by
  rw [h.norm_truncation, h.norm_truncation]
  exact norm_finiteCoordinateOperator_le_of_antilipschitzWith _ _ hT

end BiorthogonalAt

end Truncation

namespace CompatibleCouple

variable {Ω ι 𝕜 X₀ X₁ V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {μ : Measure Ω} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)]
  [Fact (1 ≤ p₁)] {a b : ι → Ω → 𝕜}
  (h₀ : BiorthogonalAt a b p₀ μ) (h₁ : BiorthogonalAt a b p₁ μ)

/-- If `f` and `g` agree almost everywhere in the ambient space of `(X₀, X₁)`, then their
coefficients lie in `X₀ ∩ X₁`, and their truncations are the two components of one finite sum of
elementary tensors in the intersection of the two spans. -/
theorem exists_truncation_eq_sum_chaosTermInter {f : Lp X₀ p₀ μ} {g : Lp X₁ p₁ μ}
    (hfg : ∀ᵐ ω ∂μ, C.embed₀ (f ω) = C.embed₁ (g ω)) :
    ∃ w : ι → C.inter, ∀ t : Finset ι,
      h₀.truncation X₀ t f =
        (∑ i ∈ t, C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i) (w i)).val.1 ∧
      h₁.truncation X₁ t g =
        (∑ i ∈ t, C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i) (w i)).val.2 := by
  refine ⟨fun i ↦ ⟨(∫ ω, conj (b i ω) • f ω ∂μ, ∫ ω, conj (b i ω) • g ω ∂μ),
    C.mem_inter_iff.2 (C.embed₀_integral_eq_embed₁_integral
      (h₀.integrable_conj_smul i (Lp.memLp f)) (h₁.integrable_conj_smul i (Lp.memLp g)) ?_)⟩,
    fun t ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hfg] with ω hω
    rw [map_smul, map_smul, hω]
  · simp [h₀.truncation_apply, Prod.fst_sum]
  · simp [h₁.truncation_apply, Prod.snd_sum]

/-- The truncations of two functions that agree almost everywhere in the ambient space of
`(X₀, X₁)` represent the same element of the sum of the two spans. -/
theorem fstToSum_truncation_eq_sndToSum_truncation (t : Finset ι) {f : Lp X₀ p₀ μ}
    {g : Lp X₁ p₁ μ} (hfg : ∀ᵐ ω ∂μ, C.embed₀ (f ω) = C.embed₁ (g ω)) :
    (C.firstChaosCouple h₀.coord h₁.coord).fstToSum (h₀.truncation X₀ t f) =
      (C.firstChaosCouple h₀.coord h₁.coord).sndToSum (h₁.truncation X₁ t g) := by
  obtain ⟨w, hw⟩ := C.exists_truncation_eq_sum_chaosTermInter h₀ h₁ hfg
  rw [(hw t).1, (hw t).2, ← interFst_apply, ← interSnd_apply, fstToSum_interFst]

/-- **Density of finite sums in the intersection.** Suppose that arbitrarily large truncations are
bounded by `M₀` on the closed span in `L^{p₀}(μ; X₀)` and by `M₁` on the closed span in
`L^{p₁}(μ; X₁)`. Then the finite sums `∑ i, a i ⊗ w i` with `w i ∈ X₀ ∩ X₁` are dense in the
intersection of the two spans. -/
theorem dense_iSup_range_chaosTermInter {M₀ M₁ : ℝ}
    (hM : ∃ᶠ t in atTop,
      (∀ f : firstChaos h₀.coord X₀, ‖h₀.truncation X₀ t (f : Lp X₀ p₀ μ)‖ ≤ M₀ * ‖f‖) ∧
      ∀ g : firstChaos h₁.coord X₁, ‖h₁.truncation X₁ t (g : Lp X₁ p₁ μ)‖ ≤ M₁ * ‖g‖) :
    Dense ((⨆ i, (C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i)).range :
      Submodule 𝕜 (C.firstChaosCouple h₀.coord h₁.coord).inter) :
        Set (C.firstChaosCouple h₀.coord h₁.coord).inter) := by
  refine fun x ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨w, hw⟩ := C.exists_truncation_eq_sum_chaosTermInter h₀ h₁
    (C.mem_firstChaosCouple_inter_iff.1 x.property)
  obtain ⟨t, ⟨ht₀, ht₁⟩, hf, hg⟩ := (hM.and_eventually
    ((h₀.eventually_dist_truncation_lt x.val.1 M₀ hε).and
      (h₁.eventually_dist_truncation_lt x.val.2 M₁ hε))).exists
  refine ⟨∑ i ∈ t, C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i) (w i),
    Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨w i, rfl⟩, ?_⟩
  rw [dist_comm, Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
  constructor
  · simpa only [(hw t).1] using hf ht₀
  · simpa only [(hw t).2] using hg ht₁

/-- Sufficiently large truncations fix both components of a given finite sum of elementary tensors
in the intersection of the two spans. The two endpoints may use different tests. -/
theorem eventually_truncation_eq_of_mem_iSup_range {b₀ b₁ : ι → Ω → 𝕜}
    (h₀ : BiorthogonalAt a b₀ p₀ μ) (h₁ : BiorthogonalAt a b₁ p₁ μ)
    {x : (C.firstChaosCouple h₀.coord h₁.coord).inter}
    (hx : x ∈ ⨆ i, (C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i)).range) :
    ∀ᶠ t in atTop, h₀.truncation X₀ t (x.val.1 : Lp X₀ p₀ μ) = x.val.1 ∧
      h₁.truncation X₁ t (x.val.2 : Lp X₁ p₁ μ) = x.val.2 := by
  classical
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨w, rfl⟩ := hx
    filter_upwards [eventually_finset_mem_atTop i] with t hi
    simp [hi]
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with t hx hy
    simp [hx, hy]

/-- **Interpolating bounded truncations.** Suppose that arbitrarily large truncations are bounded by
`K₀` on `L^{p₀}(μ; X₀)` and by `K₁` on `L^{p₁}(μ; X₁)`. Then the intersection of the two closed
spans has a dense set of elements that are fixed by some map `(P₀, P₁)` from the Bochner couple to
the couple of the spans with these bounds. The interpolated norm of such an element in the spans
is at most its interpolated Bochner norm times the norm of the induced map. For exact interpolation
of exponent `θ`, the latter factor is at most `K₀ ^ (1 - θ) * K₁ ^ θ`. -/
theorem dense_setOf_exists_bochnerCouple_map_fixing {K₀ K₁ : ℝ}
    (hK : ∃ᶠ t in atTop, ‖h₀.truncation X₀ t‖ ≤ K₀ ∧ ‖h₁.truncation X₁ t‖ ≤ K₁) :
    Dense {x : (C.firstChaosCouple h₀.coord h₁.coord).inter |
      ∃ (P₀ : Lp X₀ p₀ μ →L[𝕜] firstChaos h₀.coord X₀)
        (P₁ : bochnerUpperEndpoint 𝕜 X₁ p₁ μ →L[𝕜] firstChaos h₁.coord X₁),
        (∀ y : (C.bochnerCouple p₀ p₁ μ).inter,
          (C.firstChaosCouple h₀.coord h₁.coord).fstToSum
              (P₀ ((C.bochnerCouple p₀ p₁ μ).interFst y)) =
            (C.firstChaosCouple h₀.coord h₁.coord).sndToSum
              (P₁ ((C.bochnerCouple p₀ p₁ μ).interSnd y))) ∧
        (∀ f, ‖P₀ f‖ ≤ K₀ * ‖f‖) ∧ (∀ g, ‖P₁ g‖ ≤ K₁ * ‖g‖) ∧
        P₀ (x.val.1 : Lp X₀ p₀ μ) = x.val.1} := by
  refine (C.dense_iSup_range_chaosTermInter h₀ h₁ (hK.mono fun _ ht ↦
    ⟨fun f ↦ le_of_opNorm_le _ ht.1 (f : Lp X₀ p₀ μ),
      fun g ↦ le_of_opNorm_le _ ht.2 (g : Lp X₁ p₁ μ)⟩)).mono fun x hx ↦ ?_
  obtain ⟨t, ⟨ht₀, ht₁⟩, hx₀, -⟩ :=
    (hK.and_eventually (C.eventually_truncation_eq_of_mem_iSup_range h₀ h₁ hx)).exists
  exact ⟨h₀.truncation X₀ t, (h₁.truncation X₁ t).comp (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL,
    fun y ↦ C.fstToSum_truncation_eq_sndToSum_truncation h₀ h₁ t
      (by simpa using C.mem_bochnerCouple_inter_iff.1 y.property),
    le_of_opNorm_le _ ht₀, fun g ↦ le_of_opNorm_le _ ht₁ (g : Lp X₁ p₁ μ), hx₀⟩

/-- **Lower bound from bounded truncations.** Let `j` and `k` map the intersections of the spans
and of the Bochner spaces into their respective interpolation spaces, with `j` having dense range.
Suppose `T` preserves the Bochner interpolation norm on the image of the intersection under `j`.
If arbitrarily large truncations satisfy the endpoint bounds and every compatible pair with
these bounds acts with bound `K` between the interpolation spaces, then `‖u‖ ≤ K * ‖T u‖`. -/
theorem norm_le_mul_norm_of_bochnerCouple_map {Z Y W : Type*}
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [Norm Y] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {j : (C.firstChaosCouple h₀.coord h₁.coord).inter →L[𝕜] Z} (hj : DenseRange j)
    (k : (C.bochnerCouple p₀ p₁ μ).inter → Y) {T : Z →L[𝕜] W} {K₀ K₁ K : ℝ}
    (hK : ∃ᶠ t in atTop, ‖h₀.truncation X₀ t‖ ≤ K₀ ∧ ‖h₁.truncation X₁ t‖ ≤ K₁)
    (hS : firstChaos h₁.coord X₁ ≤ bochnerUpperEndpoint 𝕜 X₁ p₁ μ)
    (hT : ∀ x y, (C.bochnerCouple p₀ p₁ μ).interFst y =
      (firstChaos h₀.coord X₀).subtypeL ((C.firstChaosCouple h₀.coord h₁.coord).interFst x) →
      ‖T (j x)‖ = ‖k y‖)
    (hmap : ∀ (P₀ : Lp X₀ p₀ μ →L[𝕜] firstChaos h₀.coord X₀)
        (P₁ : bochnerUpperEndpoint 𝕜 X₁ p₁ μ →L[𝕜] firstChaos h₁.coord X₁),
      (∀ y : (C.bochnerCouple p₀ p₁ μ).inter,
        (C.firstChaosCouple h₀.coord h₁.coord).fstToSum
            (P₀ ((C.bochnerCouple p₀ p₁ μ).interFst y)) =
          (C.firstChaosCouple h₀.coord h₁.coord).sndToSum
            (P₁ ((C.bochnerCouple p₀ p₁ μ).interSnd y))) →
      (∀ f, ‖P₀ f‖ ≤ K₀ * ‖f‖) → (∀ g, ‖P₁ g‖ ≤ K₁ * ‖g‖) →
      ∀ x y, (C.firstChaosCouple h₀.coord h₁.coord).interFst x =
        P₀ ((C.bochnerCouple p₀ p₁ μ).interFst y) → ‖j x‖ ≤ K * ‖k y‖)
    (u : Z) : ‖u‖ ≤ K * ‖T u‖ := by
  refine le_on_closure (g := fun z ↦ K * ‖T z‖) ?_ continuous_norm.continuousOn
    (continuous_const.mul T.continuous.norm).continuousOn
    (hj.dense_image j.continuous (C.dense_setOf_exists_bochnerCouple_map_fixing h₀ h₁ hK) u)
  rintro _ ⟨x, ⟨P₀, P₁, hP, hP₀, hP₁, hx⟩, rfl⟩
  let y := (C.firstChaosCouple h₀.coord h₁.coord).interMap _ _
    (C.fstToSum_subtypeL_eq_sndToSum_inclusionL h₀.coord hS) x
  rw [hT x y (by simp [y])]
  exact hmap P₀ P₁ hP hP₀ hP₁ x y (by simpa [y] using hx.symm)

section Target

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {j : (C.firstChaosCouple h₀.coord h₁.coord).inter →L[𝕜] Z} (hj : DenseRange j) {M₀ M₁ : ℝ}
  (hM : ∃ᶠ t in atTop,
    (∀ f : firstChaos h₀.coord X₀, ‖h₀.truncation X₀ t (f : Lp X₀ p₀ μ)‖ ≤ M₀ * ‖f‖) ∧
    ∀ g : firstChaos h₁.coord X₁, ‖h₁.truncation X₁ t (g : Lp X₁ p₁ μ)‖ ≤ M₁ * ‖g‖)
  {T : Z →L[𝕜] Lp W p μ} {k : C.inter → W} {c : ι → Lp 𝕜 p μ}
  (hT : ∀ i w, T (j (C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i) w)) =
    (toSpanSingleton 𝕜 (k w)).compLp (c i))

include hj hM hT in
/-- Let the intersection of the two closed spans be mapped continuously onto a dense subspace of
`Z`, and let `T : Z → Lᵖ(μ; W)` send the elements `a i ⊗ w` with `w ∈ X₀ ∩ X₁` to `c i ⊗ k w`. If
arbitrarily large truncations are uniformly bounded on both spans, then `T` takes its values in the
closed span of the coefficient sums `∑ i, c i ⊗ x i` with `x i ∈ W`. -/
theorem mem_firstChaos_of_apply_chaosTermInter (u : Z) : T u ∈ firstChaos c W := by
  refine ((isClosed_firstChaos (E := W) c).preimage T.continuous).closure_subset_iff.2 ?_
    (hj.dense_image j.continuous (C.dense_iSup_range_chaosTermInter h₀ h₁ hM) u)
  rintro _ ⟨x, hx, rfl⟩
  have hle : ⨆ i, (C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i)).range ≤
      (firstChaos c W).comap (T.comp j).toLinearMap := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_comap]
    exact (hT i w).symm ▸ compLp_toSpanSingleton_mem_firstChaos c i _
  exact hle hx

include hj hM hT in
/-- In the situation of `mem_firstChaos_of_apply_chaosTermInter`, suppose moreover that `Z` is
complete, that `T` is bounded below and that `k` has dense range. Then the range of `T` is the
closed span of the coefficient sums `∑ i, c i ⊗ x i` with `x i ∈ W`. -/
theorem range_eq_firstChaos_of_apply_chaosTermInter [CompleteSpace Z] (hk : DenseRange k) {K : ℝ}
    (hK : ∀ u, ‖u‖ ≤ K * ‖T u‖) : T.range = firstChaos c W := by
  have hR : IsClosed (T.range : Set (Lp W p μ)) :=
    (AddMonoidHomClass.antilipschitz_of_bound T (K := K.toNNReal) fun u ↦
      (hK u).trans (by gcongr; exact Real.le_coe_toNNReal K)).isClosed_range T.uniformContinuous
  refine le_antisymm ?_ ((firstChaos_le_iff c _ hR).2 fun i y ↦ ?_)
  · rintro _ ⟨u, rfl⟩
    exact C.mem_firstChaos_of_apply_chaosTermInter h₀ h₁ hj hM hT u
  · refine hk.induction_on (p := fun y ↦ (toSpanSingleton 𝕜 y).compLp (c i) ∈ T.range) y ?_
      fun w ↦ ⟨_, hT i w⟩
    simpa only [Set.preimage, Function.comp_apply, coe_chaosTerm, SetLike.mem_coe] using
      hR.preimage (continuous_subtypeVal.comp (chaosTerm c i).continuous)

end Target

end CompatibleCouple

end TauCeti
