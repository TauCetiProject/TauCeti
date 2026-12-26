/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PolyaUrn.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Process.PathLaw.Basic
public import Mathlib.Probability.ProductMeasure
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Dirichlet.Measurability
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Process.Cylinder
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Pólya urns: the law of the draws as a Dirichlet mixture

The draws of a Pólya urn with positive initial weights `a` have the law of the following
two-stage experiment: draw a point `x` of the standard simplex from the Dirichlet law
`dirichletMeasure a`, then draw i.i.d. colours with the categorical law of weights `x`. This
mixture is `polyaUrnLaw p₀ a`, a measure on the path space `ℕ → ι`. The Dirichlet law lives on
`EuclideanSpace ℝ ι`, and a point `x` is read as a simplex point through
`p₀.extendWeights fun c => (x c).toNNReal`, which falls back to `p₀` when the nonnegative parts
`(x c).toNNReal` of the coordinates do not sum to `1`. Since Dirichlet-almost every `x` lies in the
simplex, the mixture does not depend on `p₀` (`polyaUrnLaw_eq_polyaUrnLaw`), and for positive
weights it is the path law of every Pólya urn with weights `a`.

The link between the two descriptions is the identity
`∫ ∏ c, x c ^ k_c ∂Dir(a) = Γ(A) / Γ(A + n) ∏ c, Γ(a c + k_c) / Γ(a c) = polyaWordProb a w`
for a word `w` of length `n` with colour counts `k`, where `A = ∑ c, a c`: the mixed moments of
the Dirichlet law are the word probabilities of the urn. For a finite colour space with
measurable singletons and positive weights `a`, a process with measurable draws is the draw
sequence of a Pólya urn exactly when its path law is this mixture; in particular Pólya urns exist,
the coordinate process on `ℕ → ι` under `polyaUrnLaw p₀ a` being one.

## Main definitions

* `TauCeti.Probability.polyaUrnLaw p₀ a`: the Dirichlet mixture of i.i.d. categorical draws.

## Main results

In the results on prefixes and path laws, the colour space is finite with measurable singletons.

* `TauCeti.Probability.polyaUrnLaw_eq_polyaUrnLaw`: the mixture does not depend on the fallback
  point `p₀`.
* `TauCeti.Probability.polyaUrnLaw_eq_zero_of_invalid`: unless every weight is positive, the
  mixture is the zero measure.

* `TauCeti.Probability.polyaWordProb_eq_Gamma`: the word probability in terms of the Gamma
  function.
* `TauCeti.Probability.integral_prod_pow_dirichletMeasure_eq_polyaWordProb`: the mixed moment
  of the Dirichlet law with exponents the colour counts of a word is its word probability.
* `TauCeti.Probability.polyaUrnLaw_setOf_forall_fin_eq`: for positive weights `a`, the probability
  under `polyaUrnLaw p₀ a` that a path begins with the word `w` is `polyaWordProb a w`.
* `TauCeti.Probability.IsPolyaUrn.pathLaw_eq`: the path law of a Pólya urn with weights `a` is
  `polyaUrnLaw p₀ a`.
* `TauCeti.Probability.isPolyaUrn_iff_pathLaw_eq`: a measurable process is the draw sequence of
  a Pólya urn with positive weights `a` if and only if its path law is `polyaUrnLaw p₀ a`.
* `TauCeti.Probability.isPolyaUrn_polyaUrnLaw`: for positive weights `a`, the coordinate
  process under `polyaUrnLaw p₀ a` is a Pólya urn.

## References

* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.2, Lemma 2.5 and the paragraph after it (two colours), and §4.2, *Dirichlet
  distributions*, p. 30 (any finite number of colours).
-/

public section

noncomputable section

open MeasureTheory Finset Convexity
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-! ### The word probabilities as Dirichlet moments -/

section Moments

variable [DecidableEq ι]

/-- With positive weights `a`, the probability of a word `w` of length `n` with colour counts
`k_c = #{i | w i = c}` is `Γ(A) / Γ(A + n) * ∏ c, Γ(a c + k_c) / Γ(a c)`, where
`A = ∑ c, a c`. -/
theorem polyaWordProb_eq_Gamma [Nonempty ι] {a : ι → ℝ} (ha : ∀ c, 0 < a c) {n : ℕ}
    (w : Fin n → ι) :
    polyaWordProb a w = Real.Gamma (∑ c, a c) / Real.Gamma (∑ c, a c + n) *
      ∏ c, Real.Gamma (a c + #{i | w i = c}) / Real.Gamma (a c) := by
  have hA : 0 < ∑ c, a c := sum_pos (fun c _ => ha c) univ_nonempty
  rw [polyaWordProb_eq,
    ← Real.Gamma_add_nat_div_Gamma_eq _ (Real.ne_neg_natCast_of_pos hA),
    Fintype.prod_congr _ _ fun c =>
      (Real.Gamma_add_nat_div_Gamma_eq _ (Real.ne_neg_natCast_of_pos (ha c))).symm,
    div_div_eq_mul_div, mul_div_assoc, mul_comm]

/-- The mixed moment `∫ ∏ c, x c ^ k_c` of the Dirichlet law with positive parameters `a`, whose
exponents `k_c = #{i | w i = c}` are the colour counts of a word `w`, is the probability
`polyaWordProb a w` that a Pólya urn with initial weights `a` draws `w`. -/
theorem integral_prod_pow_dirichletMeasure_eq_polyaWordProb [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ c, 0 < a c) {n : ℕ} (w : Fin n → ι) :
    ∫ x, ∏ c, x c ^ #{i | w i = c} ∂dirichletMeasure a = polyaWordProb a w := by
  have hk : ∑ c, (#{i | w i = c} : ℝ) = n := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun i _ => mem_univ (w i), card_univ,
      Fintype.card_fin]
  refine (integral_prod_pow_dirichletMeasure ha _).trans ?_
  rw [hk, polyaWordProb_eq_Gamma ha]

end Moments

/-! ### The Dirichlet mixture -/

section Mixture

variable [MeasurableSpace ι]

/-- The law of the draws of a Pólya urn with initial weights `a`, as a Dirichlet mixture of
i.i.d. draws: draw `x` from `dirichletMeasure a`, then draw i.i.d. colours with the categorical
law of weights `x`. The point `x` of `EuclideanSpace ℝ ι` is read as a simplex point through
`p₀.extendWeights fun c => (x c).toNNReal`, which is `p₀` when these weights do not sum to `1`;
this happens only on a null set of `dirichletMeasure a`. -/
def polyaUrnLaw (p₀ : StdSimplex ℝ≥0 ι) (a : ι → ℝ) : Measure (ℕ → ι) :=
  (dirichletMeasure a).bind fun x =>
    Measure.infinitePi fun _ : ℕ => categoricalMeasure (p₀.extendWeights fun c => (x c).toNNReal)

/-- The defining formula of `polyaUrnLaw`. -/
theorem polyaUrnLaw_def (p₀ : StdSimplex ℝ≥0 ι) (a : ι → ℝ) :
    polyaUrnLaw p₀ a = (dirichletMeasure a).bind fun x =>
      Measure.infinitePi fun _ : ℕ =>
        categoricalMeasure (p₀.extendWeights fun c => (x c).toNNReal) :=
  (rfl)

/-- The mixing kernel of `polyaUrnLaw` is measurable. -/
theorem measurable_infinitePi_categoricalMeasure_extendWeights (p₀ : StdSimplex ℝ≥0 ι) :
    Measurable fun x : EuclideanSpace ℝ ι => Measure.infinitePi fun _ : ℕ =>
      categoricalMeasure (p₀.extendWeights fun c => (x c).toNNReal) := by
  have hQ : Measurable fun x : EuclideanSpace ℝ ι => (⟨categoricalMeasure
      (p₀.extendWeights fun c => (x c).toNNReal), inferInstance⟩ : ProbabilityMeasure ι) :=
    (measurable_categoricalMeasure.comp
      ((StdSimplex.measurable_extendWeights p₀).comp (by fun_prop))).subtype_mk
  exact TauCeti.MeasureTheory.measurable_infinitePi_const.comp hQ

/-- The Dirichlet mixture does not depend on the fallback point: Dirichlet-almost every `x` lies
in the simplex, where `p₀.extendWeights fun c => (x c).toNNReal` has weights `x` whatever `p₀`
is. -/
theorem polyaUrnLaw_eq_polyaUrnLaw (p₀ p₁ : StdSimplex ℝ≥0 ι) (a : ι → ℝ) :
    polyaUrnLaw p₀ a = polyaUrnLaw p₁ a := by
  rw [polyaUrnLaw_def, polyaUrnLaw_def]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_extendWeights_dirichletMeasure (a := a) p₀,
    ae_extendWeights_dirichletMeasure (a := a) p₁] with x h₀ h₁
  have hp : p₀.extendWeights (fun c => (x c).toNNReal) = p₁.extendWeights fun c => (x c).toNNReal :=
    StdSimplex.ext (DFunLike.ext _ _ fun c => NNReal.coe_injective ((h₀ c).trans (h₁ c).symm))
  rw [hp]

/-- Unless every weight is positive, the Dirichlet law `dirichletMeasure a` is zero, and so is the
Dirichlet mixture. -/
@[simp]
theorem polyaUrnLaw_eq_zero_of_invalid (p₀ : StdSimplex ℝ≥0 ι) {a : ι → ℝ} (ha : ¬ ∀ c, 0 < a c) :
    polyaUrnLaw p₀ a = 0 := by
  rw [polyaUrnLaw_def, dirichletMeasure_eq_zero_of_invalid fun h => ha h.2, Measure.bind_zero_left]

/-- The Dirichlet mixture with positive weights is a probability measure. -/
theorem isProbabilityMeasure_polyaUrnLaw (p₀ : StdSimplex ℝ≥0 ι) {a : ι → ℝ}
    (ha : ∀ c, 0 < a c) : IsProbabilityMeasure (polyaUrnLaw p₀ a) := by
  have : Nonempty ι := p₀.nonempty
  have := isProbabilityMeasure_dirichletMeasure ha
  rw [polyaUrnLaw_def]
  exact isProbabilityMeasure_bind
    (measurable_infinitePi_categoricalMeasure_extendWeights p₀).aemeasurable
    (.of_forall fun _ => inferInstance)

variable [MeasurableSingletonClass ι]

variable [DecidableEq ι]

/-- **The prefix probabilities of the Dirichlet mixture.** Under `polyaUrnLaw p₀ a` with positive
weights `a`, a path begins with the word `w` with probability `polyaWordProb a w`. -/
@[simp]
theorem polyaUrnLaw_setOf_forall_fin_eq (p₀ : StdSimplex ℝ≥0 ι) {a : ι → ℝ} (ha : ∀ c, 0 < a c)
    {n : ℕ} (w : Fin n → ι) :
    polyaUrnLaw p₀ a {x | ∀ i : Fin n, x i = w i} = ENNReal.ofReal (polyaWordProb a w) := by
  have : Nonempty ι := p₀.nonempty
  -- Under the i.i.d. categorical law with weights `q`, a path begins with `w` with probability
  -- `∏ i, q (w i) = ∏ c, q c ^ k_c`.
  have hiid (q : StdSimplex ℝ≥0 ι) :
      Measure.infinitePi (fun _ : ℕ => categoricalMeasure q) {x | ∀ i : Fin n, x i = w i} =
        ((∏ c, q.weights c ^ #{i | w i = c} : ℝ≥0) : ℝ≥0∞) := by
    rw [TauCeti.MeasureTheory.infinitePi_setOf_forall_fin_eq,
      ← TauCeti.prod_pow_card_filter_eq_prod_comp (fun i _ => mem_univ (w i))
        fun c => categoricalMeasure q {c}]
    simp only [categoricalMeasure_singleton]
    norm_cast
  have hC : MeasurableSet {x : ℕ → ι | ∀ i : Fin n, x i = w i} :=
    measurableSet_setOf_forall_fin_eq (X := fun i (x : ℕ → ι) => x i)
      (fun i => measurable_pi_apply _) w
  rw [polyaUrnLaw_def,
    Measure.bind_apply hC (measurable_infinitePi_categoricalMeasure_extendWeights p₀).aemeasurable,
    ← integral_prod_pow_dirichletMeasure_eq_polyaWordProb ha,
    ofReal_integral_eq_lintegral_ofReal (integrable_prod_pow_dirichletMeasure a _)]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_extendWeights_dirichletMeasure (a := a) p₀] with x hx
    rw [hiid, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_prod]
    simp only [NNReal.coe_pow, hx]
  · filter_upwards [ae_pos_dirichletMeasure (a := a)] with x hx
    exact prod_nonneg fun c _ => pow_nonneg (hx c).le _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

/-- **The path law of a Pólya urn.** The path law of the draws of a Pólya urn with weights `a`
is the Dirichlet mixture `polyaUrnLaw p₀ a`, for every fallback point `p₀`. -/
theorem IsPolyaUrn.pathLaw_eq (h : IsPolyaUrn μ X a) (p₀ : StdSimplex ℝ≥0 ι) :
    pathLaw μ X = polyaUrnLaw p₀ a := by
  have := h.isProbabilityMeasure
  have : IsFiniteMeasure (pathLaw μ X) := by rw [pathLaw_def]; infer_instance
  refine measure_eq_of_prefixProj_map_eq fun n => Measure.ext_of_singleton fun w => ?_
  rw [Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton w),
    Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton w),
    preimage_prefixProj_singleton,
    pathLaw_setOf_forall_fin_eq fun i => (h.measurable i).aemeasurable,
    polyaUrnLaw_setOf_forall_fin_eq p₀ h.pos, ← ofReal_measureReal, h.word]

/-- **The law of a Pólya urn.** A process with measurable draws is the draw sequence of a Pólya
urn with positive weights `a` if and only if its path law is the Dirichlet mixture
`polyaUrnLaw p₀ a`, for any fallback point `p₀`. The positivity of `a` is needed: otherwise
`dirichletMeasure a = 0`, so `polyaUrnLaw p₀ a = 0` is the path law of the zero measure, under
which no process is a Pólya urn. -/
theorem isPolyaUrn_iff_pathLaw_eq (ha : ∀ c, 0 < a c) (hX : ∀ i, Measurable (X i))
    (p₀ : StdSimplex ℝ≥0 ι) : IsPolyaUrn μ X a ↔ pathLaw μ X = polyaUrnLaw p₀ a := by
  refine ⟨fun h => h.pathLaw_eq p₀, fun h => ⟨ha, hX, fun n w => ?_⟩⟩
  have hnonneg : 0 ≤ polyaWordProb a w := by
    rw [polyaWordProb_def]
    exact prod_nonneg fun i _ => div_nonneg (add_nonneg (ha _).le (Nat.cast_nonneg _))
      (add_nonneg (sum_nonneg fun c _ => (ha c).le) (Nat.cast_nonneg _))
  rw [measureReal_def, ← pathLaw_setOf_forall_fin_eq fun i => (hX i).aemeasurable, h,
    polyaUrnLaw_setOf_forall_fin_eq p₀ ha, ENNReal.toReal_ofReal hnonneg]

/-- **Pólya urns exist.** Under the Dirichlet mixture `polyaUrnLaw p₀ a` with positive weights
`a`, the coordinate process on `ℕ → ι` is the draw sequence of a Pólya urn with weights `a`. -/
theorem isPolyaUrn_polyaUrnLaw (p₀ : StdSimplex ℝ≥0 ι) (ha : ∀ c, 0 < a c) :
    IsPolyaUrn (polyaUrnLaw p₀ a) (fun i (x : ℕ → ι) => x i) a :=
  (isPolyaUrn_iff_pathLaw_eq ha measurable_pi_apply p₀).2 (pathLaw_coord _)

end Mixture

end TauCeti.Probability
