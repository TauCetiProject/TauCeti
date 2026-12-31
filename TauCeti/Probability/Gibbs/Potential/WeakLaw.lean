/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Gibbs.Potential.SingleSite
import TauCeti.Probability.Moments.Variance

/-!
# The conditional weak law on coding sets and properly coloured sets

Throughout this file the set of sites is countable. Let `Φ` be a potential admissible for an
a priori measure `ρ` on the spin space, let `G` be a graph on the sites, and let `μ` be a Gibbs
measure of the specification of `Φ`
(`TauCeti.Potential.gibbsSpecificationWith`). On a finite independent set `Λ` of `G` (a *coding
set*), take for each site `i` an a.e. bounded, a.e. measurable function `h i` of the
spin at `i` and of the spins at its neighbours, centred under the single-site laws:
`∫ h_i(y ω_{-i}) π_i(dy | ω) = 0` for `μ`-almost every `ω`. Then the sum
`∑_{i ∈ Λ} h i` is at most of order `√#Λ` in probability, uniformly over the Gibbs probability
measures:

`μ {t ≤ |∑_{i ∈ Λ} h i|} ≤ #Λ M² / t²`,

where `M` bounds the `h i` a.e. (`TauCeti.Potential.measure_le_abs_sum_le_of_isGibbs`). So along
coding sets of growing size, the averages `#Λ⁻¹ ∑_{i ∈ Λ} h i` tend to `0` in probability
under every finite Gibbs measure (`TauCeti.Potential.tendstoInMeasure_codingAverage`). No uniqueness
of the Gibbs measure or ergodicity is needed. For nearest-neighbour potentials, bounded centred
single-site log-likelihood ratios are such functions `h i`. Their averages converge to zero.

The sets `Λ` need not be independent: if finitely many colours, `K` say, suffice to colour `Λ` so
that adjacent sites get different colours, each colour class is a coding set. A union bound over the
classes gives the estimate with the additional factor `K²`
(`TauCeti.Potential.measure_le_abs_sum_le_of_isGibbs_of_coloring`).
This covers the sums over all sites of a window that appear in the pseudolikelihood.

Orthogonality holds within each independent set `Λ`. For distinct `i, j ∈ Λ`, the sites are
nonadjacent, so `h j` does not depend on the spin at `i`. The Gibbs distribution `γ_Λ(· | ω)`
does not change when the spin at `i` is resampled from its single-site law
(`TauCeti.Potential.integral_integral_update_singleSiteLaw`), and `h i` has mean zero under this
law, so `h i` and `h i * h j` have mean zero under `γ_Λ(· | ω)`. Chebyshev's inequality bounds the
conditional probability `γ_Λ({t ≤ |∑_{i ∈ Λ} h i|} | ω)` by `#Λ M² / t²` for `μ`-almost every `ω`
(`TauCeti.Potential.gibbsDistributionWith_le_abs_sum_le_of_integral_eq_zero`), and the DLR equations
integrate this uniform bound against `μ`.

The interactions of `Φ` need not respect the graph `G` here. They do, that is, `Φ` is a
nearest-neighbour potential (`TauCeti.Potential.IsNearestNeighbour`), in two places: then it is
enough that the `h i` are centred for the one boundary condition `ω`
(`TauCeti.Potential.gibbsDistributionWith_le_abs_sum_le`), and subtracting from a function of the
spins at `i` and its neighbours its conditional mean gives a function of the same spins
(`TauCeti.Potential.tendstoInMeasure_average_sub_integral_singleSiteLaw`).

## Main statements

* `TauCeti.Potential.gibbsDistributionWith_le_abs_sum_le_of_integral_eq_zero`: Chebyshev's
  inequality for the sum over a coding set under the Gibbs distribution with any boundary condition.
* `TauCeti.Potential.gibbsDistributionWith_le_abs_sum_le`: its form for nearest-neighbour
  potentials, where the functions are centred for one boundary condition only.
* `TauCeti.Potential.measure_le_abs_sum_le_of_isGibbs`: the same bound under a Gibbs measure.
* `TauCeti.Potential.measure_le_abs_sum_le_of_isGibbs_of_coloring`: the bound for a set of sites
  with a proper colouring.
* `TauCeti.Potential.tendstoInMeasure_average_of_coloring`: the conditional weak law, for sets
  `Λ_n` with `#Λ_n → ∞` properly coloured by finitely many colours.
* `TauCeti.Potential.tendstoInMeasure_average_sub_integral_singleSiteLaw`: its form for functions
  that are not centred, from which the conditional means are subtracted.
* `TauCeti.Potential.tendstoInMeasure_codingAverage`: the conditional weak law for coding sets
  `Λ_n` with `#Λ_n → ∞`.
* `TauCeti.Potential.tendstoInMeasure_codingAverage_inter`: its form for the sites of one coding
  set `C` in growing windows `D_n`, the averages over `C ∩ D_n`.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), §5.4.3, pp. 194–195,
  and Appendix C.
* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1, p. 211.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped ENNReal Finset

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] [Countable I] {Φ : Potential I E}
  (ρ : Measure E) {G : SimpleGraph I} {Λ : Finset I}
  {h : I → (I → E) → ℝ} {M t : ℝ}

/-- **Chebyshev's inequality for conditionally centred functions.** Let `Φ` be an admissible
potential and `Λ` a finite independent set of the graph `G`. Suppose the functions `h i`
depend only on the spin at `i` and its neighbours. Under the Gibbs distribution `γ_Λ(· | ω)`,
assume they are a.e. measurable, bounded a.e. by `M` and centred under the single-site laws
for almost every configuration. Then `|∑_{i ∈ Λ} h i| ≥ t > 0` has probability at most
`#Λ M² / t²`. The interactions of `Φ` need not respect the graph. -/
theorem gibbsDistributionWith_le_abs_sum_le_of_integral_eq_zero (hΦ : Φ.IsAdmissible ρ)
    (hΛ : G.IsIndepSet (Λ : Set I)) {ω : I → E}
    (hmeas : ∀ i ∈ Λ, AEMeasurable (h i) (Φ.gibbsDistributionWith ρ Λ ω))
    (hloc : ∀ i ∈ Λ, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ i ∈ Λ, ∀ᵐ x ∂Φ.gibbsDistributionWith ρ Λ ω, |h i x| ≤ M)
    (hmean : ∀ i ∈ Λ, ∀ᵐ x ∂Φ.gibbsDistributionWith ρ Λ ω,
      ∫ y, h i (update x i y) ∂Φ.singleSiteLaw ρ i x = 0) (ht : 0 < t) :
    Φ.gibbsDistributionWith ρ Λ ω {x | t ≤ |∑ i ∈ Λ, h i x|} ≤
      ENNReal.ofReal (#Λ * M ^ 2 / t ^ 2) := by
  set ν := Φ.gibbsDistributionWith ρ Λ ω
  rcases eq_zero_or_isProbabilityMeasure ν with hν | hν
  · simp [hν]
  have hLp (i : I) (hi : i ∈ Λ) : MemLp (h i) 2 ν :=
    memLp_of_bounded ((hbdd i hi).mono fun _ hx ↦ abs_le.1 hx)
      (hmeas i hi).aestronglyMeasurable 2
  -- the functions are centred and pairwise orthogonal
  have hzero (i : I) (hi : i ∈ Λ) : ∫ x, h i x ∂ν = 0 := by
    rw [← integral_integral_update_singleSiteLaw hΦ hi ω ((hLp i hi).integrable one_le_two)]
    exact integral_eq_zero_of_ae (hmean i hi)
  have hcov (i : I) (hi : i ∈ Λ) (j : I) (hj : j ∈ Λ) (hij : j ≠ i) : ν[h i * h j] = 0 := by
    rw [← integral_integral_update_singleSiteLaw hΦ hi ω
      ((hLp i hi).integrable_mul (hLp j hj))]
    refine integral_eq_zero_of_ae ((hmean i hi).mono fun x hx ↦ ?_)
    have hu (y : E) : h j (update x i y) = h j x := hloc j hj fun k hk ↦ update_of_ne (by
      rintro rfl
      rcases mem_insert_iff.1 hk with rfl | hk
      · exact hij rfl
      · exact hΛ hj hi hij hk) _ _
    simp only [Pi.mul_apply, hu, integral_mul_const, hx, zero_mul, Pi.zero_apply]
  have hsum : ∫ x, ∑ i ∈ Λ, h i x ∂ν = 0 := by
    rw [integral_finsetSum _ fun i hi ↦ (hLp i hi).integrable one_le_two]
    exact Finset.sum_eq_zero hzero
  have huncorr : (Λ : Set I).Pairwise fun i j ↦ cov[h i, h j; ν] = 0 := by
    intro i hi j hj hij
    rw [covariance_eq_sub (hLp i hi) (hLp j hj), hcov i hi j hj hij.symm, hzero i hi,
      zero_mul, sub_zero]
  have hcheb := Probability.measure_weighted_coordinate_sum_sub_integral_ge
    (fun _ ↦ 1) hLp huncorr ht
  simp only [one_mul, one_pow, hsum, sub_zero] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg t)))
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
  have := variance_le_sq_of_bounded ((hbdd i hi).mono fun _ hx ↦ abs_le.1 hx) (hmeas i hi)
  rwa [sub_neg_eq_add, add_self_div_two] at this

/-- **Chebyshev's inequality on a coding set.** Let `Φ` be an admissible nearest-neighbour
potential and `Λ` a finite independent set of the graph. For a.e. measurable `h i` of the spin
at `i` and its neighbours, bounded a.e. by `M` and centred under the single-site laws with boundary
condition `ω`, the Gibbs distribution `γ_Λ(· | ω)` gives `|∑_{i ∈ Λ} h i| ≥ t > 0` probability at
most `#Λ M² / t²`. -/
theorem gibbsDistributionWith_le_abs_sum_le (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I))
    {ω : I → E}
    (hmeas : ∀ i ∈ Λ, AEMeasurable (h i) (Φ.gibbsDistributionWith ρ Λ ω))
    (hloc : ∀ i ∈ Λ, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ i ∈ Λ, ∀ᵐ x ∂Φ.gibbsDistributionWith ρ Λ ω, |h i x| ≤ M)
    (hmean : ∀ i ∈ Λ, ∫ y, h i (update ω i y) ∂Φ.singleSiteLaw ρ i ω = 0) (ht : 0 < t) :
    Φ.gibbsDistributionWith ρ Λ ω {x | t ≤ |∑ i ∈ Λ, h i x|} ≤
      ENNReal.ofReal (#Λ * M ^ 2 / t ^ 2) := by
  refine gibbsDistributionWith_le_abs_sum_le_of_integral_eq_zero ρ hΦ hΛ
    hmeas hloc hbdd (fun i hi ↦ ?_) ht
  have hm := hΦ.aestronglyMeasurable_integral_update_singleSiteLaw i
    (ν := Φ.gibbsDistributionWith ρ Λ ω) (f := h i) (by
      rw [gibbsDistributionWith_bind hΦ (Finset.singleton_subset_iff.2 hi)]
      exact (hmeas i hi).aestronglyMeasurable)
  rw [gibbsDistributionWith_def, ← Measure.map_smul (R := ℝ≥0∞) _
    (measurable_updateFinset (X := fun _ : I ↦ E)).aemeasurable]
    at hm ⊢
  rw [ae_iff]
  refine (Measure.map_apply₀ measurable_updateFinset.aemeasurable
    (hm.nullMeasurableSet_eq_fun aestronglyMeasurable_zero).compl).trans ?_
  refine measure_mono_null (fun ζ hζ ↦ False.elim (hζ ?_)) measure_empty
  -- the neighbours of `i` lie off `Λ`, where `ζ ω_{Λᶜ}` agrees with `ω`
  have hnbr (j : I) (hj : j ∈ G.neighborSet i) : updateFinset ω Λ ζ j = ω j :=
    updateFinset_apply_of_notMem fun hjΛ ↦ hΛ hi hjΛ (G.ne_of_adj hj) hj
  rw [mem_ofPred_eq, Pi.zero_apply, singleSiteLaw_eq_of_eqOn_neighborSet ρ hnn i hnbr,
    ← hmean i hi]
  refine integral_congr_ae (ae_of_all _ fun y ↦ hloc i hi fun j hj ↦ ?_)
  rcases mem_insert_iff.1 hj with rfl | hj
  · simp only [update_self]
  · simp only [update_of_ne (G.ne_of_adj hj).symm, hnbr j hj]

variable [SigmaFinite ρ] [NeZero ρ] (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- **Chebyshev's inequality on a coding set, under a Gibbs measure.** Let `Φ` be an admissible
potential and `Λ` a finite independent set of the graph `G`. For a.e. measurable `h i` of the
spin at `i` and its neighbours, bounded by `M` and centred under the single-site laws
`μ`-almost everywhere for a Gibbs measure `μ` of `Φ`, we have
`μ {t ≤ |∑_{i ∈ Λ} h i|} ≤ #Λ M² / t² · μ(univ)` for `t > 0`. -/
theorem measure_le_abs_sum_le_of_isGibbs (hΦ : Φ.IsAdmissible ρ)
    (hΛ : G.IsIndepSet (Λ : Set I))
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hmeas : ∀ i ∈ Λ, AEMeasurable (h i) (μ.map Subtype.val))
    (hloc : ∀ i ∈ Λ, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ i ∈ Λ, ∀ᵐ ω ∂μ, |h i ω.val| ≤ M)
    (hmean : ∀ i ∈ Λ, ∀ᵐ ω ∂μ,
      ∫ y, h i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0)
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (ht : 0 < t) :
    μ {ω | t ≤ |∑ i ∈ Λ, h i ω.val|} ≤ ENNReal.ofReal (#Λ * M ^ 2 / t ^ 2) * μ univ := by
  have hA : NullMeasurableSet {x : I → E | t ≤ |∑ i ∈ Λ, h i x|} (μ.map Subtype.val) :=
    nullMeasurableSet_le aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum Λ hmeas))
  have heq := bind_gibbsDistributionWith_of_isGibbs Γ hμ Λ
  rw [Measure.bind_map measurable_subtypeVal.aemeasurable
    (hΦ.measurable_gibbsDistributionWith Λ).aemeasurable] at heq
  have hk : AEMeasurable (fun ω ↦ Φ.gibbsDistributionWith ρ Λ ω.val) μ :=
    ((hΦ.measurable_gibbsDistributionWith Λ).comp measurable_subtypeVal).aemeasurable
  rw [← preimage_ofPred_eq (p := fun x : I → E ↦ t ≤ |∑ i ∈ Λ, h i x|) (f := Subtype.val),
    ← Measure.map_apply₀ measurable_subtypeVal.aemeasurable hA, ← heq, ← lintegral_const,
    Measure.bind_apply₀ (by rwa [heq]) hk]
  refine lintegral_mono_ae ?_
  filter_upwards [(ae_ball_iff Λ.countable_toSet).2 (fun i hi ↦
      ae_ae_gibbsDistributionWith_of_isGibbs Γ hμ Λ
        (p := fun x ↦ |h i x| ≤ M) (hbdd i hi)),
    (ae_ball_iff Λ.countable_toSet).2 (fun i hi ↦
      ae_ae_gibbsDistributionWith_of_isGibbs Γ hμ Λ
        (p := fun x ↦ ∫ y, h i (update x i y) ∂Φ.singleSiteLaw ρ i x = 0) (hmean i hi)),
    (ae_ball_iff Λ.countable_toSet).2 (fun i hi ↦
      hk.ae_of_bind (g := h i) (by rw [heq]; exact hmeas i hi))]
    with ω hb hm hmeas'
  exact gibbsDistributionWith_le_abs_sum_le_of_integral_eq_zero ρ hΦ hΛ
    hmeas' hloc hb hm ht

/-- **Chebyshev's inequality on a properly coloured set, under a Gibbs measure.** Let `Φ` be an
admissible potential, and let `col` colour the sites with finitely many colours
such that adjacent sites of the finite set `Λ` get different colours. For a.e. measurable `h i`
of the spin at `i` and its neighbours, bounded by `M` and centred under the single-site laws
`μ`-almost everywhere for a Gibbs measure `μ` of `Φ`, we have, with `K` the number of colours,
`μ {t ≤ |∑_{i ∈ Λ} h i|} ≤ K² #Λ M² / t² · μ(univ)` for `t > 0`. -/
theorem measure_le_abs_sum_le_of_isGibbs_of_coloring {κ : Type*} [Fintype κ] (hΦ : Φ.IsAdmissible ρ)
    (col : I → κ) (hcol : ∀ i ∈ Λ, ∀ j ∈ Λ, G.Adj i j → col i ≠ col j)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hmeas : ∀ i ∈ Λ, AEMeasurable (h i) (μ.map Subtype.val))
    (hloc : ∀ i ∈ Λ, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ i ∈ Λ, ∀ᵐ ω ∂μ, |h i ω.val| ≤ M)
    (hmean : ∀ i ∈ Λ, ∀ᵐ ω ∂μ,
      ∫ y, h i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0)
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (ht : 0 < t) :
    μ {ω | t ≤ |∑ i ∈ Λ, h i ω.val|} ≤
      ENNReal.ofReal (Fintype.card κ ^ 2 * #Λ * M ^ 2 / t ^ 2) * μ univ := by
  classical
  set K : ℝ := (Fintype.card κ : ℝ)
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · -- without colours there is no site, and the sum is zero
    have hΛ : Λ = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ hκ.false (col i)
    simp [hΛ, ht.not_ge]
  have hK : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  -- if the sum is at least `t`, the sum over one of the `K` colour classes is at least `t / K`
  have hsub : {ω : (⊤ : Subshift Γ I E) | t ≤ |∑ i ∈ Λ, h i ω.val|} ⊆
      ⋃ k ∈ (Finset.univ : Finset κ),
        {ω : (⊤ : Subshift Γ I E) | t / K ≤ |∑ i ∈ Λ with col i = k, h i ω.val|} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    have hsum : ∑ _k : κ, t / K ≤ ∑ k : κ, |∑ i ∈ Λ with col i = k, h i ω.val| := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hK.ne']
      refine hω.trans ?_
      rw [← Finset.sum_fiberwise Λ col]
      exact Finset.abs_sum_le_sum_abs _ _
    obtain ⟨k, hk, hle⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    exact mem_biUnion hk hle
  have hclass (k : κ) : μ {ω : (⊤ : Subshift Γ I E) |
      t / K ≤ |∑ i ∈ Λ with col i = k, h i ω.val|} ≤
        ENNReal.ofReal (#{i ∈ Λ | col i = k} * M ^ 2 / (t / K) ^ 2) * μ univ := by
    have hmem {i : I} (hi : i ∈ Λ.filter (col · = k)) := Finset.mem_filter.1 hi
    exact measure_le_abs_sum_le_of_isGibbs ρ Γ hΦ
      (fun i hi j hj _ hij ↦ hcol i (hmem hi).1 j (hmem hj).1 hij
        ((hmem hi).2.trans (hmem hj).2.symm))
      (fun i hi ↦ hmeas i (hmem hi).1) (fun i hi ↦ hloc i (hmem hi).1)
      (fun i hi ↦ hbdd i (hmem hi).1) (fun i hi ↦ hmean i (hmem hi).1) hμ (div_pos ht hK)
  have hcount : ∑ k : κ, #{i ∈ Λ | col i = k} = #Λ :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)).symm
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ hclass k).trans_eq ?_))
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hcount]
  field_simp

/-- **The conditional weak law on properly coloured sets.** Let `Φ` be an admissible
potential and `μ` a finite Gibbs measure of `Φ`. Let `Λ_n` be finite sets of sites
with `#Λ_n → ∞`, and let `col n` properly colour each `Λ_n` using a common finite set of
colours. Let `h i` be a.e. measurable functions of the spin at `i` and its
neighbours, bounded by one constant and centred under the single-site laws `μ`-almost
everywhere. Then the averages `#Λ_n⁻¹ ∑_{i ∈ Λ_n} h i` tend to `0` in `μ`-measure. -/
theorem tendstoInMeasure_average_of_coloring {κ : Type*} [Finite κ] (hΦ : Φ.IsAdmissible ρ)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset I} (col : ι → I → κ)
    (hcol : ∀ n, ∀ i ∈ Λ n, ∀ j ∈ Λ n, G.Adj i j → col n i ≠ col n j)
    (hcard : Tendsto (fun n ↦ #(Λ n)) l atTop)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hmeas : ∀ n, ∀ i ∈ Λ n, AEMeasurable (h i) (μ.map Subtype.val))
    (hloc : ∀ n, ∀ i ∈ Λ n, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ n, ∀ i ∈ Λ n, ∀ᵐ ω ∂μ, |h i ω.val| ≤ M)
    (hmean : ∀ n, ∀ i ∈ Λ n, ∀ᵐ ω ∂μ,
      ∫ y, h i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0)
    [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) :
    TendstoInMeasure μ (fun n ω ↦ (#(Λ n) : ℝ)⁻¹ * ∑ i ∈ Λ n, h i ω.val) l 0 := by
  have := Fintype.ofFinite κ
  refine (tendstoInMeasure_iff_dist (μ := μ)).2 fun ε hε ↦ ?_
  have hN : Tendsto (fun n ↦ (#(Λ n) : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hcard
  -- the bound `K² #Λ M² / (ε #Λ)² = K² M² / (ε² #Λ)` of Chebyshev's inequality tends to `0`
  have hlim : Tendsto (fun n ↦
      ENNReal.ofReal (Fintype.card κ ^ 2 * M ^ 2 / ε ^ 2 * (#(Λ n) : ℝ)⁻¹) * μ univ) l (𝓝 0) := by
    have := ENNReal.tendsto_ofReal
      ((tendsto_inv_atTop_zero.comp hN).const_mul (Fintype.card κ ^ 2 * M ^ 2 / ε ^ 2))
    simpa using ENNReal.Tendsto.mul_const this (Or.inr (measure_ne_top μ univ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  have hset : {ω : (⊤ : Subshift Γ I E) |
      ε ≤ dist ((#(Λ n) : ℝ)⁻¹ * ∑ i ∈ Λ n, h i ω.val) ((0 : (⊤ : Subshift Γ I E) → ℝ) ω)} =
      {ω | ε * #(Λ n) ≤ |∑ i ∈ Λ n, h i ω.val|} := by
    ext ω
    simp only [mem_ofPred_eq, Pi.zero_apply, Real.dist_0_eq_abs, abs_mul, abs_inv,
      Nat.abs_cast, le_inv_mul_iff₀ hn, mul_comm]
  rw [hset]
  refine (measure_le_abs_sum_le_of_isGibbs_of_coloring ρ Γ hΦ (col n) (hcol n) (hmeas n) (hloc n)
    (hbdd n) (hmean n) hμ (by positivity)).trans_eq ?_
  congr 2
  field_simp

/-- **The conditional weak law on coding sets.** Let `Φ` be an admissible potential
and `μ` a finite Gibbs measure of `Φ`. Let `h i` be a.e. measurable and uniformly bounded `μ`-a.e.
that depend on the spin at `i` and its neighbours, centred under the single-site laws `μ`-a.e.
Along finite independent sets `Λ_n` of the graph with `#Λ_n → ∞`, the averages
`#Λ_n⁻¹ ∑_{i ∈ Λ_n} h i` tend to `0` in `μ`-measure. -/
theorem tendstoInMeasure_codingAverage (hΦ : Φ.IsAdmissible ρ)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset I} (hΛ : ∀ n, G.IsIndepSet (Λ n : Set I))
    (hcard : Tendsto (fun n ↦ #(Λ n)) l atTop)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hmeas : ∀ n, ∀ i ∈ Λ n, AEMeasurable (h i) (μ.map Subtype.val))
    (hloc : ∀ n, ∀ i ∈ Λ n, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ n, ∀ i ∈ Λ n, ∀ᵐ ω ∂μ, |h i ω.val| ≤ M)
    (hmean : ∀ n, ∀ i ∈ Λ n, ∀ᵐ ω ∂μ,
      ∫ y, h i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0)
    [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) :
    TendstoInMeasure μ (fun n ω ↦ (#(Λ n) : ℝ)⁻¹ * ∑ i ∈ Λ n, h i ω.val) l 0 :=
  tendstoInMeasure_average_of_coloring ρ Γ hΦ (fun _ _ ↦ ())
    (fun n _ hi _ hj hij ↦ absurd hij (hΛ n hi hj hij.ne)) hcard hmeas hloc hbdd hmean hμ

/-- **The conditional weak law for a coding set in growing windows.** Let `Φ` be an admissible
potential, `μ` a finite Gibbs measure of `Φ`, and `C` an independent set of the graph. Let
`h i` be a.e. measurable functions of the spin at `i` and its neighbours, uniformly bounded
`μ`-a.e. and centred under the single-site laws `μ`-a.e. For windows `D_n` with
`#(C ∩ D_n) → ∞`, the
averages of the `h i` over the coding sites `C ∩ D_n` tend to `0` in `μ`-measure. -/
theorem tendstoInMeasure_codingAverage_inter (hΦ : Φ.IsAdmissible ρ) {C : Set I}
    [DecidablePred (· ∈ C)] (hC : G.IsIndepSet C) {ι : Type*} {l : Filter ι} {D : ι → Finset I}
    (hcard : Tendsto (fun n ↦ #{i ∈ D n | i ∈ C}) l atTop)
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hmeas : ∀ i ∈ C, AEMeasurable (h i) (μ.map Subtype.val))
    (hloc : ∀ i ∈ C, DependsOn (h i) (insert i (G.neighborSet i)))
    (hbdd : ∀ i ∈ C, ∀ᵐ ω ∂μ, |h i ω.val| ≤ M)
    (hmean : ∀ i ∈ C, ∀ᵐ ω ∂μ,
      ∫ y, h i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0)
    [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) :
    TendstoInMeasure μ
      (fun n ω ↦ (#{i ∈ D n | i ∈ C} : ℝ)⁻¹ * ∑ i ∈ D n with i ∈ C, h i ω.val) l 0 :=
  tendstoInMeasure_codingAverage ρ Γ hΦ
    (fun _ ↦ hC.mono fun _ hi ↦ (Finset.mem_filter.1 hi).2) hcard
    (fun _ i hi ↦ hmeas i (Finset.mem_filter.1 hi).2)
    (fun _ i hi ↦ hloc i (Finset.mem_filter.1 hi).2)
    (fun _ i hi ↦ hbdd i (Finset.mem_filter.1 hi).2)
    (fun _ i hi ↦ hmean i (Finset.mem_filter.1 hi).2) hμ

/-- **The conditional weak law without centring.** Let `Φ` be an admissible nearest-neighbour
potential and `μ` a finite Gibbs measure of `Φ`. Let `Λ_n` be finite sets of sites with `#Λ_n → ∞`,
properly coloured by `col n` using a finite palette. Let `f i` be a.e. measurable functions
of the spin at `i` and its neighbours, uniformly bounded `μ`-a.e. The averages over `Λ_n` of the
differences between `f i` and its conditional mean `∫ f_i(y ω_{-i}) π_i(dy | ω)` tend to `0` in
`μ`-measure. -/
theorem tendstoInMeasure_average_sub_integral_singleSiteLaw {κ : Type*} [Finite κ]
    (hΦ : Φ.IsAdmissible ρ) (hnn : Φ.IsNearestNeighbour G) {ι : Type*} {l : Filter ι}
    {Λ : ι → Finset I} (col : ι → I → κ)
    (hcol : ∀ n, ∀ i ∈ Λ n, ∀ j ∈ Λ n, G.Adj i j → col n i ≠ col n j)
    (hcard : Tendsto (fun n ↦ #(Λ n)) l atTop) {f : I → (I → E) → ℝ}
    {μ : Measure (⊤ : Subshift Γ I E)}
    (hmeas : ∀ n, ∀ i ∈ Λ n, AEMeasurable (f i) (μ.map Subtype.val))
    (hloc : ∀ n, ∀ i ∈ Λ n, DependsOn (f i) (insert i (G.neighborSet i)))
    (hbdd : ∀ n, ∀ i ∈ Λ n, ∀ᵐ ω ∂μ, |f i ω.val| ≤ M)
    [IsFiniteMeasure μ] (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) :
    TendstoInMeasure μ (fun n ω ↦ (#(Λ n) : ℝ)⁻¹ * ∑ i ∈ Λ n,
      (f i ω.val - ∫ y, f i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val)) l 0 := by
  have hprob (i : I) (ω : I → E) : IsProbabilityMeasure (Φ.singleSiteLaw ρ i ω) :=
    Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero _ _)
      (hΦ.partitionFunctionWith_ne_top _ _)
  have hcond (n) (i) (hi : i ∈ Λ n) :
      ∀ᵐ ω ∂μ, ∀ᵐ y ∂Φ.singleSiteLaw ρ i ω.val, |f i (update ω.val i y)| ≤ M := by
    filter_upwards [ae_ae_gibbsDistributionWith_of_isGibbs Γ hμ {i}
      (p := fun x ↦ |f i x| ≤ M) (hbdd n i hi)] with ω hω
    rw [gibbsDistributionWith_singleton] at hω
    exact ae_of_ae_map (measurable_update ω.val).aemeasurable hω
  have heq (i : I) := bind_gibbsDistributionWith_of_isGibbs Γ hμ {i}
  refine tendstoInMeasure_average_of_coloring ρ Γ hΦ (M := M + M) col hcol hcard
    (h := fun i ω ↦ f i ω - ∫ y, f i (update ω i y) ∂Φ.singleSiteLaw ρ i ω)
    (fun n i hi ↦ (hmeas n i hi).sub
      (hΦ.aestronglyMeasurable_integral_update_singleSiteLaw i (f := f i)
        (by rw [heq]; exact (hmeas n i hi).aestronglyMeasurable)).aemeasurable)
    (fun n i hi ω η h ↦ ?_)
    (fun n i hi ↦ ?_) (fun n i hi ↦ ?_) hμ
  · -- the conditional mean is local because the single-site law and `f i` are
    have hu (y : E) : f i (update ω i y) = f i (update η i y) :=
      hloc n i hi fun j hj ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simp only [update_self]
        · simp only [update_of_ne hji, h j hj]
    simp only [hloc n i hi h, hu,
      singleSiteLaw_eq_of_eqOn_neighborSet ρ hnn i fun j hj ↦ h j (mem_insert_of_mem i hj)]
  · filter_upwards [hbdd n i hi, hcond n i hi] with ⟨ω, _⟩ hb hy
    have hint : |∫ y, f i (update ω i y) ∂Φ.singleSiteLaw ρ i ω| ≤ M := by
      simpa using norm_integral_le_of_norm_le_const (μ := Φ.singleSiteLaw ρ i ω)
        (f := fun y ↦ f i (update ω i y)) hy
    exact (abs_sub _ _).trans (add_le_add hb hint)
  · have hm := (hΦ.measurable_gibbsDistributionWith {i}).aemeasurable
      (μ := μ.map Subtype.val) |>.ae_of_bind (g := f i) (by rw [heq]; exact hmeas n i hi)
    filter_upwards [hcond n i hi, ae_of_ae_map measurable_subtypeVal.aemeasurable hm]
      with ⟨ω, _⟩ hy hf
    rw [gibbsDistributionWith_singleton] at hf
    have hint : Integrable (fun y ↦ f i (update ω i y)) (Φ.singleSiteLaw ρ i ω) :=
      .of_bound (hf.comp_measurable (measurable_update ω)).aestronglyMeasurable M hy
    simp only [update_idem, singleSiteLaw_update_self]
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

end TauCeti.Potential
