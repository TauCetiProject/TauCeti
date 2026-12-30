/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Product
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.Independence.FinsetProd

/-!
# Truncating coefficient sums of products of independent coordinates

Let `z` be a family of independent scalar random variables, let `A i` be finite sets of indices, and
let the coordinates `a i = ∏ q ∈ A i, z q` have biorthogonal tests at an exponent `1 ≤ p ≤ ∞`. Sets
`A i` with one element give the coordinates `z q` themselves. By
`ProbabilityTheory.iIndepFun.biorthogonalAt_finsetProd`, the coordinates are their own tests when
the sets `A i` are distinct and the `z q` are centered, have second absolute moment one, and lie in
`Lᵖ` and in the conjugate space. For random signs and uniform complex phases this holds at every
exponent.

Let `S` be a set of indices, finite or infinite, such that `A i ⊆ S` for only finitely many `i`.
Consider the truncation of a coefficient sum `∑ i, a i ⊗ x i`, with `x i` in a Banach space, to the
products with `A i ⊆ S`. Suppose that the factors `z q` are integrable, and that every deleted
product has at least one centered factor with index outside `S`. If the `z q` are also measurable,
then this truncation is the conditional expectation given the `z q` with `q ∈ S`
(`ProbabilityTheory.iIndepFun.condExp_finsetProd_smul`), so it does not increase norms. The norm
inequality needs no measurability of the `z q` beyond integrability, since they can be replaced by
measurable representatives. It extends to the closed span of the coefficient sums
(`TauCeti.BiorthogonalAt.norm_truncation_le_of_ae_eq_finsetProd`), and no geometric property of the
Banach space is needed.

The sets `A i` are distinct (`TauCeti.BiorthogonalAt.injective_of_ae_eq`), so the finite sets of
indices `{i | A i ⊆ S}`, for finite `S`, are always arbitrarily large. The truncations to them need
not be contractive, since for given factors there may be no finite `S` that satisfies the centering
condition above. If every factor is centered, then every finite `S` satisfies it, and arbitrarily
large truncations are contractive.

For two families on two s-finite measure spaces, the products `a i ⊗ c j` have the products of the
tests as biorthogonal tests on the product space. There the truncation to a finite rectangle `t × u`
is bounded on the whole Bochner space by the product of the norms of the truncations to `t` and to
`u` (`TauCeti.BiorthogonalAt.norm_truncation_prod_le`), without independence or centering.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1 and 7.4.15–7.4.17, pp. 26–27 and 118–121.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal

namespace TauCeti

variable {Ω ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω} {z : κ → Ω → 𝕜}
  {A : ι → Finset κ}

/-- **Contractive truncations.** Let the coordinates `a i` have biorthogonal tests at `p`, and let
them be products over finite sets `A i` of independent integrable random variables `z q`. If every
product with `A i ⊄ S` has at least one centered factor with index outside `S`, then the truncation
to the products with `A i ⊆ S` does not increase norms on the closed span of the coefficient sums
with vectors in a Banach space. The set `S` may be infinite, as long as only finitely many of the
sets `A i` are contained in it. -/
theorem BiorthogonalAt.norm_truncation_le_of_ae_eq_finsetProd [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] {a b : ι → Ω → 𝕜} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (h : BiorthogonalAt a b p μ) (hi : iIndepFun z μ)
    (hz : ∀ i, ∀ q ∈ A i, Integrable (z q) μ) (ha : ∀ i, a i =ᵐ[μ] fun ω ↦ ∏ q ∈ A i, z q ω)
    {S : Set κ} (h0 : ∀ i, ¬↑(A i) ⊆ S → ∃ q ∈ A i, q ∉ S ∧ ∫ ω, z q ω ∂μ = 0) {t : Finset ι}
    (ht : ∀ i, i ∈ t ↔ ↑(A i) ⊆ S) (f : firstChaos h.coord E) :
    ‖h.truncation E t (f : Lp E p μ)‖ ≤ ‖f‖ := by
  classical
  refine (firstChaos.denseRange_synthesis h.coord).induction_on f
    (isClosed_le (by fun_prop) continuous_norm) fun c ↦ ?_
  have hcoe (s : Finset ι) :
      (∑ i ∈ s, (toSpanSingleton 𝕜 (c i)).compLp (h.coord i) : Lp E p μ) =ᵐ[μ]
        fun ω ↦ ∑ i ∈ s, (∏ q ∈ A i, z q ω) • c i := by
    filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp s h.coord c,
      s.eventually_all.2 fun i _ ↦ (h.coeFn_coord i).trans (ha i)] with ω h₁ h₂
    rw [h₁]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h₂ i hi]
  have htr : (h.truncation E t (firstChaos.synthesis h.coord c : Lp E p μ) : Lp E p μ) =
      ∑ i ∈ c.support with ↑(A i) ⊆ S, (toSpanSingleton 𝕜 (c i)).compLp (h.coord i) := by
    rw [firstChaos.coe_synthesis, Finsupp.sum, map_sum, Submodule.coe_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h.truncation_toSpanSingleton_compLp]
    simp only [ht]
    split_ifs <;> simp
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, htr, firstChaos.coe_synthesis, Finsupp.sum,
    Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (hcoe _), eLpNorm_congr_ae (hcoe _)]
  exact hi.eLpNorm_finsetSum_finsetProd_smul_le S A c.support (fun i _ ↦ hz i)
    (fun i _ ↦ h0 i) c Fact.out

/-- **Truncating to a rectangle of products.** On a product measure space, the truncation to the
products `a i ⊗ c j` with `i ∈ t` and `j ∈ u` has norm at most the product of the norms of the
truncations to `t` and to `u`, on the whole Bochner space. -/
theorem BiorthogonalAt.norm_truncation_prod_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [SFinite μ] [SFinite ν] {a b : ι → Ω → 𝕜} {c d : κ → S → 𝕜} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : BiorthogonalAt a b p μ) (h' : BiorthogonalAt c d p ν) (t : Finset ι) (u : Finset κ) :
    ‖(h.prod h').truncation E (t ×ˢ u)‖ ≤ ‖h.truncation E t‖ * ‖h'.truncation E u‖ := by
  -- The truncation is the coordinate operator of the products, indexed by `t × u`.
  have heq : (firstChaos (h.prod h').coord E).subtypeL.comp ((h.prod h').truncation E (t ×ˢ u)) =
      finiteCoordinateOperator
        (fun k : t × u ↦ Lp.prodMul (h.coord k.1) (h'.coord k.2))
        (fun k : t × u ↦ Lp.prodMul ((h.memLp_right k.1).toLp (b k.1))
          ((h'.memLp_right k.2).toLp (d k.2))) := by
    ext1 f
    refine ((h.prod h').coe_truncation_apply (t ×ˢ u) f).trans ?_
    rw [Finset.sum_product, finiteCoordinateOperator_apply, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h.coord_prod h']
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_prodMul ((h.memLp_right i).toLp (b i)) ((h'.memLp_right j).toLp (d j)),
      ae_of_ae_fst (ν := ν) (h.memLp_right i).coeFn_toLp,
      ae_of_ae_snd (μ := μ) (h'.memLp_right j).coeFn_toLp] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [h.norm_truncation, h'.norm_truncation,
    ← (firstChaos (h.prod h').coord E).subtypeₗᵢ.norm_toContinuousLinearMap_comp]
  exact (congrArg norm heq).trans_le (norm_finiteCoordinateOperator_prodMul_le
    (fun i : t ↦ h.coord i) (fun i : t ↦ (h.memLp_right i).toLp (b i))
    (fun j : u ↦ h'.coord j) (fun j : u ↦ (h'.memLp_right j).toLp (d j)))

/-- The norm of the finite projection for double random sums is at most the square of the norm for
single random sums. -/
theorem BiorthogonalAt.enorm_truncation_prod_univ_le [Fintype ι] [SFinite μ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜} (h : BiorthogonalAt a b p μ) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] {K : ℝ≥0∞}
    (hK : ‖h.truncation E Finset.univ‖ₑ ≤ K) :
    ‖(h.prod h).truncation E Finset.univ‖ₑ ≤ K ^ 2 := by
  have hle := h.norm_truncation_prod_le h (E := E) Finset.univ Finset.univ
  rw [Finset.univ_product_univ] at hle
  calc ‖(h.prod h).truncation E Finset.univ‖ₑ
      = ENNReal.ofReal ‖(h.prod h).truncation E Finset.univ‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖h.truncation E Finset.univ‖ * ‖h.truncation E Finset.univ‖) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ‖h.truncation E Finset.univ‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (norm_nonneg (h.truncation E Finset.univ)), ofReal_norm, sq]
    _ ≤ K ^ 2 := by gcongr

end TauCeti
