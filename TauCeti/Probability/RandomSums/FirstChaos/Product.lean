/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.FinsetProd
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation

/-!
# Coefficient sums of products of independent coordinates

Let `z` be a family of independent centered scalar random variables of modulus one, such as random
signs or uniform complex phases. The products `∏ q ∈ A i, z q` over distinct finite sets `A i` of
indices are biorthogonal to themselves at every exponent
(`ProbabilityTheory.iIndepFun.biorthogonalAt_finsetProd`). Sets `A i` with one element give the
coordinates themselves, and all finite sets of random signs give the Walsh functions. If the
coordinates `z (j, k)` form finitely many families, with `j` in a finite type, then the products
`∏ j, z (j, i j)` of one coordinate from each family are also of this form
(`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_prod_apply`).

For a finite set `S` of indices, the truncation of a coefficient sum to the products with `A i ⊆ S`
is the conditional expectation given the coordinates `z q` with `q ∈ S`. Hence it does not increase
norms on the closed span of the coefficient sums
(`TauCeti.BiorthogonalAt.norm_truncation_le_of_ae_eq_finsetProd`). No property of the target space
is needed. This holds for arbitrary independent centered coordinates. The sets of indices of these
truncations are arbitrarily large (`Function.Injective.frequently_forall_mem_iff_subset`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1 and 7.4.15–7.4.17, pp. 26–27 and 118–121.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω} {z : κ → Ω → 𝕜}
  {A : ι → Finset κ}

/-- Products of independent centered coordinates of modulus one over distinct finite sets of
indices are biorthogonal to themselves at every exponent. -/
theorem _root_.ProbabilityTheory.iIndepFun.biorthogonalAt_finsetProd (hi : iIndepFun z μ)
    (hz : ∀ q, AEMeasurable (z q) μ) (hnorm₁ : ∀ q, ∀ᵐ ω ∂μ, ‖z q ω‖ = 1)
    (h0 : ∀ q, ∫ ω, z q ω ∂μ = 0) (hA : Function.Injective A) (p : ℝ≥0∞) :
    BiorthogonalAt (fun i ω ↦ ∏ q ∈ A i, z q ω) (fun i ω ↦ ∏ q ∈ A i, z q ω) p μ := by
  classical
  have := hi.isProbabilityMeasure
  have hnorm (i : ι) : ∀ᵐ ω ∂μ, ‖∏ q ∈ A i, z q ω‖ = 1 := by
    filter_upwards [(A i).eventually_all.2 fun q _ ↦ hnorm₁ q] with ω hω
    rw [norm_prod, Finset.prod_eq_one hω]
  have hmem (i : ι) (r : ℝ≥0∞) : MemLp (fun ω ↦ ∏ q ∈ A i, z q ω) r μ :=
    (memLp_top_of_bound (Finset.aemeasurable_fun_prod _ fun q _ ↦ hz q).aestronglyMeasurable 1
      ((hnorm i).mono fun _ h ↦ h.le)).mono_exponent le_top
  refine ⟨fun i ↦ hmem i p, fun i ↦ hmem i _, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have h : (fun ω ↦ (∏ q ∈ A i, z q ω) * conj (∏ q ∈ A i, z q ω)) =ᵐ[μ] fun _ ↦ 1 :=
      (hnorm i).mono fun ω hω ↦ by simp only [RCLike.mul_conj, hω]; simp
    rw [integral_congr_ae h]
    simp
  · -- Some coordinate is a factor of only one of the two products, and it is centered.
    let e : A i ⊕ A j → κ := Sum.elim (↑) (↑)
    let g : A i ⊕ A j → 𝕜 → 𝕜 := Sum.elim (fun _ ↦ id) fun _ ↦ conj
    have hg (s) : Measurable (g s) := by
      rcases s with _ | _
      exacts [measurable_id, RCLike.continuous_conj.measurable]
    have hprod (ω : Ω) : (∏ q ∈ A i, z q ω) * conj (∏ q ∈ A j, z q ω) =
        ∏ s, g s (z (e s) ω) := by
      rw [Fintype.prod_sum_type, map_prod, ← Finset.prod_coe_sort (A i),
        ← Finset.prod_coe_sort (A j)]
      rfl
    simp only [hprod]
    obtain ⟨q, hq⟩ : ∃ q, ¬(q ∈ A i ↔ q ∈ A j) := by
      by_contra! h
      exact hij (hA (Finset.ext h))
    by_cases hqi : q ∈ A i
    · refine hi.integral_fun_prod_comp_eq_zero hz hg (t := .inl ⟨q, hqi⟩) ?_ (h0 q)
      rintro (s | s) hs
      · exact congrArg _ (Subtype.ext hs)
      · have hs' : (s : κ) = q := hs
        exact absurd ⟨fun _ ↦ hs' ▸ s.property, fun _ ↦ hqi⟩ hq
    · have hqj : q ∈ A j := by tauto
      refine hi.integral_fun_prod_comp_eq_zero hz hg (t := .inr ⟨q, hqj⟩) ?_ ?_
      · rintro (s | s) hs
        · have hs' : (s : κ) = q := hs
          exact absurd (hs' ▸ s.property) hqi
        · exact congrArg _ (Subtype.ext hs)
      · exact integral_conj.trans ((congrArg conj (h0 q)).trans (map_zero _))

/-- Products of independent coordinates with a common unit law over distinct finite sets of indices
are biorthogonal to themselves at every exponent. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_finsetProd {ν : Measure 𝕜}
    (hν : ν.IsUnitLaw) (hi : iIndepFun z μ) (hz : ∀ q, HasLaw (z q) ν μ)
    (hA : Function.Injective A) (p : ℝ≥0∞) :
    BiorthogonalAt (fun i ω ↦ ∏ q ∈ A i, z q ω) (fun i ω ↦ ∏ q ∈ A i, z q ω) p μ :=
  hi.biorthogonalAt_finsetProd (fun q ↦ (hz q).aemeasurable)
    (fun q ↦ ((hz q).ae_iff (by fun_prop)).2 hν.ae_norm_eq_one)
    (fun q ↦ (hz q).integral_eq.trans hν.integral_id) hA p

/-- If the members of a family with biorthogonal tests are the products of the coordinates in finite
sets `A i`, then these sets are distinct. -/
theorem BiorthogonalAt.injective_of_ae_eq_finsetProd {a b : ι → Ω → 𝕜} {p : ℝ≥0∞}
    (h : BiorthogonalAt a b p μ) (ha : ∀ i, a i =ᵐ[μ] fun ω ↦ ∏ q ∈ A i, z q ω) :
    Function.Injective A := by
  intro i j hij
  by_contra hne
  have hae : a i =ᵐ[μ] a j := (ha i).trans (hij ▸ (ha j).symm)
  have h1 := h.integral_mul_conj_self j
  rw [← integral_congr_ae (hae.mono fun ω hω ↦ congrArg (· * conj (b j ω)) hω),
    h.integral_mul_conj_of_ne hne] at h1
  exact zero_ne_one h1

/-- The finite sets of all indices `i` with `A i ⊆ S`, for finite sets `S` of coordinates, are
arbitrarily large when the finite sets `A i` are distinct. -/
theorem _root_.Function.Injective.frequently_forall_mem_iff_subset (hA : Function.Injective A) :
    ∃ᶠ t : Finset ι in atTop, ∃ S : Finset κ, ∀ i, i ∈ t ↔ A i ⊆ S := by
  classical
  refine frequently_atTop.2 fun s ↦ ?_
  have hfin : {i | A i ⊆ s.biUnion A}.Finite :=
    ((s.biUnion A).powerset.finite_toSet.preimage hA.injOn).subset
      fun _ hi ↦ Finset.mem_coe.2 (Finset.mem_powerset.2 hi)
  refine ⟨hfin.toFinset, fun i hi ↦ ?_, s.biUnion A, fun i ↦ by simp⟩
  simpa using Finset.subset_biUnion_of_mem A hi

/-- **Contractive truncations.** Let `a i` be products of independent centered coordinates, over
finite sets `A i` of indices. The truncation to the products with `A i ⊆ S` does not increase
norms on the closed span of the coefficient sums. -/
theorem BiorthogonalAt.norm_truncation_le_of_ae_eq_finsetProd [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] {a b : ι → Ω → 𝕜} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (h : BiorthogonalAt a b p μ) (hi : iIndepFun z μ)
    (hz : ∀ q, Integrable (z q) μ) (h0 : ∀ q, ∫ ω, z q ω ∂μ = 0)
    (ha : ∀ i, a i =ᵐ[μ] fun ω ↦ ∏ q ∈ A i, z q ω) {S : Finset κ} {t : Finset ι}
    (ht : ∀ i, i ∈ t ↔ A i ⊆ S) (f : firstChaos h.coord E) :
    ‖h.truncation E t (f : Lp E p μ)‖ ≤ ‖f‖ := by
  classical
  refine (firstChaos.denseRange_synthesis h.coord).induction_on f
    (isClosed_le (by fun_prop) continuous_norm) fun c ↦ ?_
  have hcoe (s : Finset ι) :
      (∑ i ∈ s, (toSpanSingleton 𝕜 (c i)).compLp (h.coord i) : Lp E p μ) =ᵐ[μ]
        fun ω ↦ ∑ i ∈ s, (∏ q ∈ A i, z q ω) • c i := by
    filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp s h.coord c,
      s.eventually_all.2 fun i _ ↦ (h.memLp_left i).coeFn_toLp.trans (ha i)] with ω h₁ h₂
    rw [h₁]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h₂ i hi]
  have htr : (h.truncation E t (firstChaos.synthesis h.coord c : Lp E p μ) : Lp E p μ) =
      ∑ i ∈ c.support with ↑(A i) ⊆ (S : Set κ),
        (toSpanSingleton 𝕜 (c i)).compLp (h.coord i) := by
    rw [firstChaos.coe_synthesis, Finsupp.sum, map_sum, Submodule.coe_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h.truncation_toSpanSingleton_compLp]
    simp only [ht, Finset.coe_subset]
    split_ifs <;> simp
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, htr, firstChaos.coe_synthesis, Finsupp.sum,
    Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (hcoe _), eLpNorm_congr_ae (hcoe _)]
  exact hi.eLpNorm_finsetSum_finsetProd_smul_le hz S A c.support (fun _ _ q _ _ ↦ h0 q) c Fact.out

section CoordinateProducts

variable [Fintype κ]

/-- The finite set of the pairs `(j, i j)`. A product of one coordinate from each of finitely many
families is the product of the coordinates in such a set. -/
def tupleGraph (i : κ → ι) : Finset (κ × ι) :=
  Finset.univ.map ⟨fun j ↦ (j, i j), fun _ _ h ↦ congrArg Prod.fst h⟩

@[simp]
theorem mem_tupleGraph {i : κ → ι} {q : κ × ι} : q ∈ tupleGraph i ↔ i q.1 = q.2 :=
  Finset.mem_map.trans
    ⟨by rintro ⟨j, -, rfl⟩; rfl, fun h ↦ ⟨q.1, Finset.mem_univ _, Prod.ext rfl h⟩⟩

theorem tupleGraph_injective : Function.Injective (tupleGraph : (κ → ι) → Finset (κ × ι)) :=
  fun i i' h ↦ funext fun j ↦ (mem_tupleGraph.1 (h ▸ mem_tupleGraph.2 rfl :
    (j, i j) ∈ tupleGraph i')).symm

/-- The product over the pairs `(j, i j)` is the product over `j`. -/
@[simp]
theorem prod_tupleGraph {M : Type*} [CommMonoid M] (i : κ → ι) (f : κ × ι → M) :
    ∏ q ∈ tupleGraph i, f q = ∏ j, f (j, i j) :=
  Finset.prod_map _ _ _

/-- The products of one coordinate from each of finitely many families are biorthogonal to
themselves at every exponent, when all coordinates are independent with a common unit law. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_prod_apply {z : κ × ι → Ω → 𝕜}
    {ν : Measure 𝕜} (hν : ν.IsUnitLaw) (hi : iIndepFun z μ) (hz : ∀ q, HasLaw (z q) ν μ)
    (p : ℝ≥0∞) :
    BiorthogonalAt (fun (i : κ → ι) ω ↦ ∏ j, z (j, i j) ω) (fun i ω ↦ ∏ j, z (j, i j) ω) p μ := by
  simpa only [prod_tupleGraph] using hν.biorthogonalAt_finsetProd hi hz tupleGraph_injective p

end CoordinateProducts

end TauCeti
