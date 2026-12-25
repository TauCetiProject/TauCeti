/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Dirichlet.WeightVector
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic
public import TauCeti.Probability.PolyaUrn.Mixture
public import TauCeti.Probability.PolyaUrn.Predictive
import TauCeti.MeasureTheory.Measure.Mixture.Injective
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.DeFinetti.Theorem
import TauCeti.Probability.Exchangeability.ConditionallyIID.Congr
import TauCeti.Probability.Exchangeability.ConditionallyIID.StrongLaw
import TauCeti.Probability.Exchangeability.MixedIID.Mixture

/-!
# Pólya urns: the Dirichlet limit and the draws given the limit

The vector of colour proportions of a Pólya urn with positive initial weights `a` converges almost
surely to a random point `Θ` of the standard simplex, and `Θ` has the Dirichlet law
`dirichletMeasure a` (Blackwell and MacQueen). Given `Θ`, the draws are i.i.d. with the categorical
law of weights `Θ`; conversely, i.i.d. draws from a Dirichlet distributed `Θ` form a Pólya urn.
Given that the first `n` draws spell a word `w`, the limit `Θ` has the Dirichlet law whose
parameters are the weights `a c + #{i | w i = c}` reached after those draws.

The proofs run through de Finetti's theorem. The draws are exchangeable, so they are conditionally
i.i.d. given some random law on the colours, which is the categorical law of a random simplex point
`Θ`. The conditional strong law of large numbers identifies `Θ` as the almost sure limit of the
colour frequencies, hence of the proportions. The path law of the urn is the Dirichlet mixture
`polyaUrnLaw p₀ a`, and a mixture of i.i.d. laws determines its mixing law, so `Θ` is Dirichlet
distributed. For the posterior law no integral is needed: given the first `n` draws, the later draws
form a Pólya urn started from the weights reached so far (`IsPolyaUrn.cond_prefix`), and its
proportions have the same limit `Θ`.

## Main results

* `TauCeti.Probability.isPolyaUrn_of_mixedIIDWith` and
  `TauCeti.Probability.isPolyaUrn_of_conditionallyIIDWith`: i.i.d. draws from a Dirichlet
  distributed random point of the simplex form a Pólya urn.
* `TauCeti.Probability.IsPolyaUrn.exists_tendsto_dirichletMeasure`: the proportions and the
  frequencies of all colours converge almost surely to a random point of the simplex with law
  `dirichletMeasure a`.
* `TauCeti.Probability.IsPolyaUrn.conditionallyIIDWith_limit`: given the limit `Θ` of the
  proportions, the draws are i.i.d. with the categorical law of `Θ`.
* `TauCeti.Probability.IsPolyaUrn.map_weightVector_limit_eq_dirichletMeasure`: every almost sure
  limit of the proportions has law `dirichletMeasure a`.
* `TauCeti.Probability.IsPolyaUrn.cond_map_weightVector_eq_dirichletMeasure`: the law of the limit
  given the first `n` draws is again a Dirichlet law.

## References

* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.1, Theorem 2.1, §2.2, Lemma 2.5 and the paragraph after it (two colours), and §4.2,
  *Dirichlet distributions*, p. 30 (any finite number of colours).
* D. Blackwell and J. B. MacQueen, *Ferguson distributions via Pólya urn schemes*, Annals of
  Statistics 1 (1973), 353–355.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press,
  2019, §4.3.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Finset Convexity ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}
  {Θ : Ω → StdSimplex ℝ≥0 ι}

/-! ### Mixtures of categorical draws -/

/-- **Categorical draws with a Dirichlet parameter form a Pólya urn.** If the draws `X i` are
measurable and, on blocks, a mixture of i.i.d. draws with the categorical law of a random point `Θ`
of the simplex, and `Θ` has law `dirichletMeasure a` with `a` positive, then `X` is the draw
sequence of a Pólya urn with initial weights `a`. -/
theorem isPolyaUrn_of_mixedIIDWith [Nonempty ι] (ha : ∀ c, 0 < a c) (hX : ∀ i, Measurable (X i))
    (hlaw : μ.map (fun ω => (Θ ω).weightVector) = dirichletMeasure a)
    (h : MixedIIDWith μ X fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩) :
    IsPolyaUrn μ X a := by
  have hν := h.measurable_mixingRepresentative
  have hw : Measurable fun ω => (Θ ω).weightVector :=
    StdSimplex.measurable_weightVector.comp
      (measurable_categoricalMeasure_comp_iff.1 hν.subtypeVal)
  have : IsProbabilityMeasure (μ.map fun ω => (Θ ω).weightVector) :=
    hlaw ▸ isProbabilityMeasure_dirichletMeasure ha
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map hw.aemeasurable
  let p₀ : StdSimplex ℝ≥0 ι := StdSimplex.single (Classical.arbitrary ι)
  rw [isPolyaUrn_iff_pathLaw_eq ha hX p₀, pathLaw_eq_bind_infinitePi_of_mixedIIDWith h,
    polyaUrnLaw_def, ← hlaw,
    Measure.bind_map hν.aemeasurable TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable,
    Measure.bind_map hw.aemeasurable
      (measurable_infinitePi_categoricalMeasure_extendWeights p₀).aemeasurable]
  simp only [StdSimplex.extendWeights_weightVector, ProbabilityMeasure.coe_mk]

/-- **Draws that are conditionally i.i.d. given a Dirichlet parameter form a Pólya urn.** If, given
a random point `Θ` of the simplex with law `dirichletMeasure a`, the measurable draws `X i` are
i.i.d. with the categorical law of `Θ`, then `X` is the draw sequence of a Pólya urn with initial
weights `a`. -/
theorem isPolyaUrn_of_conditionallyIIDWith [Nonempty ι] (ha : ∀ c, 0 < a c)
    (hX : ∀ i, Measurable (X i))
    (hlaw : μ.map (fun ω => (Θ ω).weightVector) = dirichletMeasure a)
    (hc : ConditionallyIIDWith μ X fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩) :
    IsPolyaUrn μ X a :=
  isPolyaUrn_of_mixedIIDWith ha hX hlaw (mixedIIDWith_of_conditionallyIIDWith hc)

/-- If the draws of a Pólya urn with weights `a` are, on blocks, a mixture of i.i.d. draws with the
categorical law of a random point `Θ` of the simplex, then `Θ` has law `dirichletMeasure a`. -/
theorem IsPolyaUrn.map_weightVector_eq_of_mixedIIDWith (h : IsPolyaUrn μ X a)
    (hΘ : MixedIIDWith μ X fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩) :
    μ.map (fun ω => (Θ ω).weightVector) = dirichletMeasure a := by
  have := h.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  -- The categorical law of a simplex point, and the reading of a Euclidean vector as such a point.
  let Q : StdSimplex ℝ≥0 ι → ProbabilityMeasure ι := fun p => ⟨categoricalMeasure p, inferInstance⟩
  let e : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι := fun x =>
    (Θ ω₀).extendWeights fun c => (x c).toNNReal
  have hQe : Measurable fun x => Q (e x) :=
    (measurable_categoricalMeasure.comp
      ((StdSimplex.measurable_extendWeights _).comp (by fun_prop))).subtype_mk
  have hν : Measurable fun ω => Q (Θ ω) := hΘ.measurable_mixingRepresentative
  -- The two mixing laws agree, because a mixture of i.i.d. laws determines its mixing law.
  have hmix : μ.map (fun ω => Q (Θ ω)) = (dirichletMeasure a).map fun x => Q (e x) := by
    have : IsFiniteMeasure (μ.map fun ω => Q (Θ ω)) := Measure.isFiniteMeasure_map _ _
    refine TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq ?_
    rw [← pathLaw_eq_bind_infinitePi_of_mixedIIDWith hΘ, h.pathLaw_eq (Θ ω₀), polyaUrnLaw_def,
      Measure.bind_map hQe.aemeasurable
        TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable]
    simp only [Q, e, ProbabilityMeasure.coe_mk]
  -- Read off the vector of singleton masses.
  let R : ProbabilityMeasure ι → EuclideanSpace ℝ ι := fun P =>
    WithLp.toLp 2 fun c => (P : Measure ι).real {c}
  have hR : Measurable R :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp <| measurable_pi_iff.2 fun c =>
      TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real (measurableSet_singleton c)
  have hRQ (p : StdSimplex ℝ≥0 ι) : R (Q p) = p.weightVector := by
    ext c
    simp [R, Q]
  calc μ.map (fun ω => (Θ ω).weightVector)
      = (μ.map fun ω => Q (Θ ω)).map R := by
        simp only [Measure.map_map hR hν, Function.comp_def, hRQ]
    _ = (dirichletMeasure a).map fun x => (e x).weightVector := by
        rw [hmix, Measure.map_map hR hQe]
        simp only [Function.comp_def, hRQ]
    _ = dirichletMeasure a := by
        rw [Measure.map_congr (ae_weightVector_extendWeights_dirichletMeasure (Θ ω₀) a),
          Measure.map_id']

/-! ### The limit of the proportions -/

/-- The draws of a Pólya urn are conditionally i.i.d. with the categorical law of a random point of
the simplex. -/
private theorem IsPolyaUrn.exists_conditionallyIIDWith (h : IsPolyaUrn μ X a) :
    ∃ Θ : Ω → StdSimplex ℝ≥0 ι, Measurable Θ ∧
      ConditionallyIIDWith μ X fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩ := by
  have := h.isProbabilityMeasure
  obtain ⟨ν, hν⟩ := (conditionallyIID_of_exchangeable h.exchangeable fun i =>
    (h.measurable i).aemeasurable).exists_directing
  obtain ⟨Θ, hΘ, hΘν⟩ := hν.measurable_directing.exists_categoricalMeasure_eq
  refine ⟨Θ, hΘ, ?_⟩
  rwa [show (fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩) = ν from
    funext fun ω => Subtype.ext (hΘν ω)]

/-- If, given a random point `Θ` of the simplex, the draws `X i` are i.i.d. with the categorical
law of `Θ`, then the frequencies of all colours converge almost surely to the weights of `Θ`. -/
theorem ConditionallyIIDWith.ae_tendsto_card_filter_div_weights [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩) :
    ∀ᵐ ω ∂μ, ∀ c, Tendsto (fun n : ℕ => (#{i ∈ range n | X i ω = c} : ℝ) / n) atTop
      (𝓝 ((Θ ω).weights c : ℝ)) := by
  refine ae_all_iff.2 fun c => ?_
  filter_upwards [h.tendsto_card_filter_div_ae (measurableSet_singleton c)] with ω hω
  simpa using hω

/-- **The Dirichlet limit of a Pólya urn** (Blackwell–MacQueen). The proportions and the frequencies
of the colours converge almost surely, jointly in all colours, to a random point `Θ` of the
simplex, and `Θ` has law `dirichletMeasure a`. -/
theorem IsPolyaUrn.exists_tendsto_dirichletMeasure (h : IsPolyaUrn μ X a) :
    ∃ Θ : Ω → StdSimplex ℝ≥0 ι, Measurable Θ ∧
      (∀ᵐ ω ∂μ, ∀ c, Tendsto (fun n => urnProportion a X c n ω) atTop
        (𝓝 ((Θ ω).weights c : ℝ))) ∧
      (∀ᵐ ω ∂μ, ∀ c, Tendsto (fun n : ℕ => (#{i ∈ range n | X i ω = c} : ℝ) / n) atTop
        (𝓝 ((Θ ω).weights c : ℝ))) ∧
      μ.map (fun ω => (Θ ω).weightVector) = dirichletMeasure a := by
  have := h.isProbabilityMeasure
  obtain ⟨Θ, hΘ, hc⟩ := h.exists_conditionallyIIDWith
  have hfreq := hc.ae_tendsto_card_filter_div_weights
  exact ⟨Θ, hΘ, hfreq.mono fun ω hω c => (tendsto_urnProportion_iff a X c ω).2 (hω c), hfreq,
    h.map_weightVector_eq_of_mixedIIDWith (mixedIIDWith_of_conditionallyIIDWith hc)⟩

/-- **The draws of a Pólya urn given the limit of the proportions.** If the proportions of all
colours converge almost surely to the weights of a measurable random point `Θ` of the simplex, then,
given `Θ`, the draws are i.i.d. with the categorical law of `Θ`. The measurability of `Θ` is needed,
since a directing measure is measurable by definition. -/
theorem IsPolyaUrn.conditionallyIIDWith_limit (h : IsPolyaUrn μ X a) (hΘ : Measurable Θ)
    (hlim : ∀ᵐ ω ∂μ, ∀ c, Tendsto (fun n => urnProportion a X c n ω) atTop
      (𝓝 ((Θ ω).weights c : ℝ))) :
    ConditionallyIIDWith μ X fun ω => ⟨categoricalMeasure (Θ ω), inferInstance⟩ := by
  have := h.isProbabilityMeasure
  obtain ⟨Θ', -, hc⟩ := h.exists_conditionallyIIDWith
  refine hc.congr_directing (measurable_categoricalMeasure.comp hΘ).subtype_mk ?_
  filter_upwards [hlim, hc.ae_tendsto_card_filter_div_weights] with ω h₁ h₂
  have : Θ' ω = Θ ω := StdSimplex.ext <| DFunLike.ext _ _ fun c => NNReal.coe_injective <|
    tendsto_nhds_unique (h₂ c) ((tendsto_urnProportion_iff a X c ω).1 (h₁ c))
  exact Subtype.ext (congrArg categoricalMeasure this)

/-- **The law of the limit of the proportions.** If the proportions of all colours of a Pólya urn
with weights `a` converge almost surely to the weights of a random point `Θ` of the simplex, then
`Θ` has law `dirichletMeasure a`. No measurability of `Θ` is assumed. -/
theorem IsPolyaUrn.map_weightVector_limit_eq_dirichletMeasure (h : IsPolyaUrn μ X a)
    (hlim : ∀ᵐ ω ∂μ, ∀ c, Tendsto (fun n => urnProportion a X c n ω) atTop
      (𝓝 ((Θ ω).weights c : ℝ))) :
    μ.map (fun ω => (Θ ω).weightVector) = dirichletMeasure a := by
  obtain ⟨Θ', -, hlim', -, hlaw⟩ := h.exists_tendsto_dirichletMeasure
  rw [← hlaw]
  refine Measure.map_congr ?_
  filter_upwards [hlim, hlim'] with ω h₁ h₂
  ext c
  simpa using tendsto_nhds_unique (h₁ c) (h₂ c)

/-! ### The posterior law of the limit -/

/-- **The posterior of the limit given the draws.** Let the proportions of all colours of a Pólya
urn with weights `a` converge almost surely to the weights of a random point `Θ` of the simplex.
Given that the first `n` draws spell the word `w`, the law of `Θ` is the Dirichlet law with the
parameters `a c + #{i | w i = c}`. For `n = 0` this is the law `dirichletMeasure a` of `Θ`. -/
theorem IsPolyaUrn.cond_map_weightVector_eq_dirichletMeasure (h : IsPolyaUrn μ X a)
    (hlim : ∀ᵐ ω ∂μ, ∀ c, Tendsto (fun n => urnProportion a X c n ω) atTop
      (𝓝 ((Θ ω).weights c : ℝ)))
    {n : ℕ} (w : Fin n → ι) :
    (μ[|{ω | ∀ i : Fin n, X i ω = w i}]).map (fun ω => (Θ ω).weightVector) =
      dirichletMeasure fun c => a c + (#{i | w i = c} : ℕ) := by
  refine (h.cond_prefix w).map_weightVector_limit_eq_dirichletMeasure ?_
  have hE := measurableSet_setOf_forall_fin_eq (fun i : Fin n => h.measurable i) w
  filter_upwards [cond_absolutelyContinuous.ae_le hlim, ae_cond_mem hE]
    with ω hω (hmem : ∀ i : Fin n, X i ω = w i) c
  have hcount : (fun j => a j + (#{i ∈ range n | X i ω = j} : ℕ)) =
      fun j => a j + (#{i | w i = j} : ℕ) := by
    funext j
    rw [card_filter, card_filter,
      ← Fin.sum_univ_eq_sum_range fun i => if X i ω = j then 1 else 0]
    simp only [hmem]
  simpa only [Function.comp_def, add_comm _ n, urnProportion_add, hcount] using
    (hω c).comp (tendsto_add_atTop_nat n)

end TauCeti.Probability
