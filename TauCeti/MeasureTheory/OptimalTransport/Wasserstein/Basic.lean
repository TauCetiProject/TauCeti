/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import TauCeti.MeasureTheory.Function.LpSeminorm.EDist
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Gluing
public import TauCeti.Topology.EMetricSpace.Rpow
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The Wasserstein distance of two measures

For an exponent `p : ℝ≥0∞` the *`p`-Wasserstein distance* of two measures `μ` and `ν` on a common
space carrying an extended distance is

`W_p (μ, ν) = ⨅ π, eLpNorm (fun z ↦ edist z.1 z.2) p π`,

the infimum taken over the couplings `π` of `μ` and `ν`. This file defines
`TauCeti.wassersteinEDist` and proves the identities that make it a distance: it vanishes on the
diagonal, it is symmetric, it is monotone in the exponent, it satisfies the triangle inequality,
and — on a Polish space with a compatible extended pseudometric, where the infimum is attained —
it separates measures.

Writing the objective as an `eLpNorm` rather than as a root of an integral is what makes the
exponent `p = ∞` a case of the definition instead of a separate one: at that endpoint the value is
the infimum of the coupling-wise essential suprema of the ground distance. For `1 ≤ p < ∞` the two
readings agree, and `TauCeti.wassersteinEDist_rpow_eq_transportCost` is the exact bridge to the
primal Kantorovich problem of `TauCeti.transportCost` for the cost `edist ^ p`.

The two-variable transport identities below assume joint measurability of the ground extended
distance, `Measurable fun z : X × X ↦ edist z.1 z.2`. This is not automatic for an abstract
`WeakPseudoEMetricSpace` sitting on an unrelated measurable space, and it is exactly what is needed
to move the objective along the pushforward of an arbitrary coupling. The graph-plan bound
`TauCeti.wassersteinEDist_map_le` moves it only along the graph plan, and asks for almost
everywhere strong measurability for that plan alone. When the topology is induced by the ground
distance, Mathlib's `measurable_edist` supplies joint measurability on a second countable Borel
space. That hypothesis is what makes the objective computable at all, since
`MeasureTheory.eLpNorm` is `∞` for a function that is not almost-everywhere strongly measurable:
that is why the two endpoint readings at `p = 0` and `p = ∞` and the transport-cost bridge ask for
it, even though no pushforward is involved. The pure finite-moment results use only
almost-everywhere strong measurability
of the relevant distance sections, the two-Dirac value needs no measurability at all, and the
vanishing on the diagonal needs only a measurable diagonal, `MeasurableEq`. The algebraic laws
use `WeakPseudoEMetricSpace`, so the ground distance need not induce the ambient topology. The
triangle inequality additionally asks for a standard Borel measurable structure, which is what the
gluing lemma consumes.

## Main definitions

* `TauCeti.wassersteinEDist p μ ν` — the infimum of `eLpNorm (fun z ↦ edist z.1 z.2) p π` over the
  couplings `π` of `μ` and `ν`.
* `TauCeti.HasFiniteMoment p μ` — the `MemLp` finite-moment condition about some basepoint, with
  `TauCeti.hasFiniteMoment_of_ae_mem_finset`, `TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded`,
  `TauCeti.hasFiniteMoment_of_boundedSpace`, and `TauCeti.hasFiniteMoment_dirac` supplying finite
  moments for finite carriers, bounded carriers, bounded spaces, and Dirac laws.

## Main statements

* `TauCeti.wassersteinEDist_le` and `TauCeti.le_wassersteinEDist` — the two halves of the universal
  property of the infimum, with `TauCeti.wassersteinEDist_map_le` providing the graph-plan
  pushforward bound, `TauCeti.wassersteinEDist_lt_iff` its order-theoretic restatement, and
  `TauCeti.wassersteinEDist_eq_top_iff` the characterization of an infinite value;
* `TauCeti.wassersteinEDist_add_smul_dirac_le` — the coupling estimate for moving part of a
  measure to a single point;
* `TauCeti.wassersteinEDist_top` — the `p = ∞` characterization by coupling-wise essential
  suprema;
* `TauCeti.eq_of_pairwise_edist_ge_of_wassersteinEDist_top_lt` — on a uniformly separated
  space, measures at `W_∞` distance below the separation scale agree;
* `TauCeti.wassersteinEDist_self`, `TauCeti.wassersteinEDist_comm` and
  `TauCeti.wassersteinEDist_triangle` — the three axioms of an extended pseudodistance;
* `TauCeti.wassersteinEDist_le_add_edist_add_of_wassersteinEDist_dirac_le` — measures
  within `W_p`-distance `a`, `b` of Diracs at `x₀`, `x₁` are within `a + d(x₀, x₁) + b` of each
  other;
* `TauCeti.wassersteinEDist_mono_exponent` — monotonicity in `p` when the first marginal is a
  probability measure;
* `TauCeti.wassersteinEDist_le_ediam` — for a jointly measurable ground distance, the diameter of
  the space bounds the Wasserstein distance between probability measures, for every exponent;
* `TauCeti.wassersteinEDist_dirac_left`, `TauCeti.wassersteinEDist_dirac_right` and
  `TauCeti.wassersteinEDist_dirac_dirac` — the unique-coupling identity
  `W_p (δ_x, ν) = ‖edist x ·‖_{L^p (ν)}`, its mirror image, and the two-Dirac value `edist x y`;
* `TauCeti.wassersteinEDist_one_dirac_right` and `TauCeti.wassersteinEDist_one_dirac_left` — the
  case `p = 1` as a real integral, `W₁ (μ, δ_y) = ∫ dist x y ∂μ`, for a probability measure `μ` with
  a finite first moment, and its mirror image;
* `TauCeti.eLpNorm_edist_le_wassersteinEDist_dirac_left` and
  `TauCeti.eLpNorm_edist_le_wassersteinEDist_dirac_right` — the lower bounds in that identity and
  its mirror image, for every measure and with no measurability assumption;
* `TauCeti.wassersteinEDist_dirac_left_le_add` and `TauCeti.wassersteinEDist_dirac_left_ne_top` —
  bounds for changing the basepoint, inside a fixed finite-distance component;
* `TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top` and
  `TauCeti.memLp_edist_iff_of_edist_ne_top` — the `MemLp` form of the Dirac identity and
  basepoint independence, with `TauCeti.hasFiniteMoment_iff_memLp_edist` and
  `TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top` testing the finite-moment predicate
  itself at a prescribed basepoint of a pseudometric ground space;
* `TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment` — the same test against
  a general finite-moment anchor, read off from
  `TauCeti.memLp_edist_iff_hasFiniteMoment_of_isCoupling`, which compares displacement and moment
  along a single coupling, and with
  `TauCeti.hasFiniteMoment_iff_forall_hasFiniteMoment_iff_wassersteinEDist_ne_top` recording that
  the finite-moment hypothesis on the anchor cannot be dropped;
* `TauCeti.isProbabilityMeasure_of_sum_mul_wassersteinEDist_rpow_ne_top` — a law of finite
  weighted Wasserstein cost against finitely many laws, one of positive weight a probability law,
  is a probability law;
* `TauCeti.hasFiniteMoment_of_sum_mul_wassersteinEDist_rpow_ne_top` — a law of finite weighted
  Wasserstein cost against finitely many laws, one of positive weight and finite moment, has finite
  moment;
* `TauCeti.exists_notMem_dist_sq_add_dist_sq_le_of_wassersteinEDist_le` — a probability measure
  `W₂`-close to two Dirac laws gives, off any null set, a point `z` with
  `d(x₀, z)² + d(z, x₁)² ≤ 2 R²`;
* `TauCeti.HasFiniteMoment.smul_measure` and `TauCeti.HasFiniteMoment.add_measure` — finite
  moments survive finite scalings and sums of finite measures, hence mixtures;
* `TauCeti.HasFiniteMoment.integrable_of_lipschitzWith` — a Lipschitz real function is integrable
  against a finite measure of finite first moment;
* `TauCeti.HasFiniteMoment.memLp_id` — on a seminormed additive group, a finite measure of finite
  `p`-moment has the identity in `L^p`, and `TauCeti.memLp_of_hasFiniteMoment_map` reads this off
  for a function from its law; `TauCeti.wassersteinEDist_map_ne_top_iff_memLp` — the law of a
  function is at finite `W_p`-distance from a law of finite `p`-moment exactly when the function is
  in `L^p`; `TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment` deduces that the
  quadratic cost is integrable against a coupling of laws of finite second moment, and
  `TauCeti.lintegral_edist_sq_eq_ofReal_integral` rewrites its transport integral as a real one;
* `TauCeti.wassersteinEDist_rpow_eq_transportCost` and
  `TauCeti.wassersteinEDist_eq_transportCost_rpow` — for `0 < p < ∞`, the exact bridge to the
  transport cost `TauCeti.transportCost` of `edist ^ p`, with
  `TauCeti.isOptimalCoupling_edist_rpow_iff` identifying the minimizers,
  `TauCeti.wassersteinEDist_one_eq_transportCost` giving the case `p = 1`, and
  `TauCeti.wassersteinEDist_rpow_le_lintegral` the bound by the transport integral of a single
  coupling, and `TauCeti.transportCost_edist_rpow_eq_top_of_not_hasFiniteMoment` the infinite
  value against a target without finite moment;
* `TauCeti.HasFiniteMoment.transportCost_norm_sub_sq_div_two_ne_top` — probability laws with
  finite second moment have finite quadratic transport cost;
* `TauCeti.edist_rpow_le_mul_edist_rpow_add_mul_edist_rpow` — the split upper bound
  `K * (edist x₀ x ^ r + edist x₀ y ^ r)` for the cost `edist x y ^ r`, with
  `TauCeti.HasFiniteMoment.lintegral_const_mul_edist_rpow_ne_top` its integrability under a finite
  `p`-moment;
* `TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist_of_ne_top` — on a Polish space with a
  compatible extended pseudometric and for a finite exponent, between finite measures that admit a
  coupling, the infimum is attained;
* `TauCeti.wassersteinEDist_eq_zero_iff` — on such a space and for a finite nonzero exponent,
  `W_p (μ, ν) = 0` exactly when `μ = ν` if the source measure is finite, with
  `TauCeti.wassersteinEDist_top_eq_zero_iff` giving the endpoint `p = ∞` under the same
  finiteness hypothesis and `TauCeti.eq_of_wassersteinEDist_eq_zero` packaging the two into a
  single statement.

## Implementation notes

The infimum is an iterated `⨅` over plans and over proofs of `TauCeti.IsCoupling`, matching
`TauCeti.transportCost`: measures with no coupling at all — for instance two finite measures of
different total mass — get the value `∞` with no case split, and `TauCeti.wassersteinEDist_le` is
`iInf₂_le`.

The exponent is unrestricted in the definition. Only `1 ≤ p` makes the triangle inequality true,
and `TauCeti.wassersteinEDist_exponent_zero` records that the value collapses to `0` at `p = 0`
whenever the two measures are coupled at all. A theorem carries `p ≠ 0` exactly when it needs it:
the two-Dirac value, the transport-cost bridge and separation do, while attainment, the
order-theoretic API, the vanishing on the diagonal, symmetry, the one-sided Dirac identities and
`TauCeti.wassersteinEDist_mono_exponent` — monotonicity holds already from `p = 0` — do not.

The measures are raw `MeasureTheory.Measure`s, not bundled probability measures. Monotonicity in
the exponent and the Dirac identities take the `MeasureTheory.IsProbabilityMeasure` instances they
use. Attainment and separation apply to finite equal-mass measures by normalising and rescaling,
while the order-theoretic API, symmetry and the vanishing on the diagonal hold for arbitrary
measures.

The Dirac identities and basepoint-independence lemmas connect finite moments to finite-distance
components. The metric structures on these components and on the finite-moment spaces `P_p (X)`
are built in `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space`.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapter 6, where
  `W_p` is defined by the same infimum and the triangle inequality is proved by the gluing lemma.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, AMS 2003,
  §7.1, Theorem 7.3 (the Wasserstein distances are distances).
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser 2015, §5.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

universe u

variable {X : Type u} [MeasurableSpace X] {p q : ℝ≥0∞} {a : ℝ≥0∞}

section EDist

variable [EDist X] {μ ν : Measure X} {π : Measure (X × X)}

/-- The **`p`-Wasserstein distance** of `μ` and `ν`: the infimum, over the couplings `π` of `μ`
and `ν`, of the `L^p (π)` seminorm of the ground extended distance `fun z ↦ edist z.1 z.2`.

It is `∞` when `μ` and `ν` have no coupling at all. For a jointly measurable ground distance the
objective at `p = ∞` is the `π`-essential supremum. Mathlib's `MeasureTheory.eLpNorm` makes the
objective of a coupling `π` equal to `∞` when the ground distance is not almost everywhere
strongly measurable for `π`. Without joint measurability that depends on `π`: when points are
measurable, every function is almost everywhere constant for a Dirac coupling, and for `p ≠ 0` its
objective is the distance between the two points (`TauCeti.wassersteinEDist_dirac_dirac`, which
assumes no measurability of the distance). -/
def wassersteinEDist (p : ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π

/-- At exponent `∞`, the Wasserstein distance is the infimum of the coupling-wise essential
suprema of a jointly measurable ground distance. -/
theorem wassersteinEDist_top (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X) :
    wassersteinEDist ∞ μ ν =
      ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
        eLpNormEssSup (fun z : X × X ↦ edist z.1 z.2) π := by
  simp only [wassersteinEDist]
  exact iInf_congr fun π ↦ iInf_congr fun _ ↦
    eLpNorm_exponent_top hd.aestronglyMeasurable

/-- Every coupling bounds the Wasserstein distance from above. -/
theorem wassersteinEDist_le (hπ : IsCoupling π μ ν) (p : ℝ≥0∞) :
    wassersteinEDist p μ ν ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
  iInf₂_le π hπ

/-- **The displacement bound.** The Wasserstein distance from a law to its pushforward along a
map is at most the `L^p` seminorm of the displacement `x ↦ edist x (T x)`: the graph plan of `T`
couples the two measures, and its objective is exactly that seminorm. Here `T` is almost
everywhere measurable, and the ground distance is almost everywhere strongly measurable for the
graph plan. -/
theorem wassersteinEDist_map_le {T : X → X}
    (hd : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) (graphPlan T μ))
    (hT : AEMeasurable T μ) (p : ℝ≥0∞) :
    wassersteinEDist p μ (μ.map T) ≤ eLpNorm (fun x ↦ edist x (T x)) p μ := by
  refine (wassersteinEDist_le (isCoupling_graphPlan_map hT) p).trans_eq ?_
  rw [graphPlan_def] at hd ⊢
  rw [eLpNorm_map_measure hd (aemeasurable_prodMk_self hT)]
  exact eLpNorm_congr_ae (.of_forall fun x ↦ by
    simp only [Function.comp_apply])

/-- A bound valid on every coupling bounds the Wasserstein distance from below. -/
theorem le_wassersteinEDist
    (h : ∀ π, IsCoupling π μ ν → a ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π) :
    a ≤ wassersteinEDist p μ ν :=
  le_iInf₂ h

/-- The Wasserstein distance is below a threshold exactly when some coupling is. -/
theorem wassersteinEDist_lt_iff :
    wassersteinEDist p μ ν < a ↔
      ∃ π, IsCoupling π μ ν ∧ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π < a := by
  simp only [wassersteinEDist, iInf_lt_iff, exists_prop]

/-- On a space whose distinct points are at least `r` apart, two measures at
`W_∞` distance strictly less than `r` agree. A coupling below the strict bound cannot move
mass between distinct points. This also applies when the distance is infinite. -/
theorem eq_of_pairwise_edist_ge_of_wassersteinEDist_top_lt
    {Y : Type*} [MeasurableSpace Y] [EDist Y] {μ ν : Measure Y} {r : ℝ≥0∞}
    (hsep : Pairwise fun x y : Y ↦ r ≤ edist x y)
    (h : wassersteinEDist ∞ μ ν < r) : μ = ν := by
  obtain ⟨π, hπ, hπd⟩ := wassersteinEDist_lt_iff.mp h
  have hbound := ae_le_eLpNormEssSup (f := fun z : Y × Y ↦ edist z.1 z.2) (μ := π)
  simp only [eNorm_eq_self] at hbound
  have hπess : eLpNormEssSup (fun z : Y × Y ↦ edist z.1 z.2) π < r :=
    (eLpNormEssSup_le_eLpNorm_top).trans_lt hπd
  have hae : (fun z : Y × Y ↦ z.1) =ᵐ[π] (fun z ↦ z.2) := hbound.mono fun z hz ↦ by
    by_contra hne
    exact (not_lt_of_ge (hsep hne)) (hz.trans_lt hπess)
  calc
    μ = π.fst := hπ.fst_eq.symm
    _ = π.snd := Measure.map_congr hae
    _ = ν := hπ.snd_eq

/-- The Wasserstein distance is infinite exactly when every coupling has an infinite objective.
Measures with no coupling at all satisfy the right-hand side vacuously. -/
@[simp]
theorem wassersteinEDist_eq_top_iff :
    wassersteinEDist p μ ν = ⊤ ↔
      ∀ π, IsCoupling π μ ν → eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = ⊤ := by
  simp only [wassersteinEDist, iInf_eq_top]

/-- Measures with no coupling — by `TauCeti.exists_isCoupling_iff`, a finite measure and a measure
of a different total mass — are at Wasserstein distance `∞`. -/
theorem wassersteinEDist_eq_top_of_not_exists_isCoupling (h : ¬ ∃ π, IsCoupling π μ ν)
    (p : ℝ≥0∞) : wassersteinEDist p μ ν = ⊤ :=
  wassersteinEDist_eq_top_iff.2 fun π hπ ↦ absurd ⟨π, hπ⟩ h

/-- A finite Wasserstein distance is witnessed by a coupling. The converse fails: the value is `∞`
when no coupling has `p`-integrable ground distance. -/
theorem exists_isCoupling_of_wassersteinEDist_ne_top (h : wassersteinEDist p μ ν ≠ ⊤) :
    ∃ π, IsCoupling π μ ν := by
  obtain ⟨π, hπ, -⟩ := wassersteinEDist_lt_iff.1 h.lt_top
  exact ⟨π, hπ⟩

/-- A law at finite Wasserstein distance from a probability law is a probability law. -/
theorem isProbabilityMeasure_right_of_wassersteinEDist_ne_top [IsProbabilityMeasure μ]
    (h : wassersteinEDist p μ ν ≠ ⊤) : IsProbabilityMeasure ν :=
  (exists_isCoupling_of_wassersteinEDist_ne_top h).choose_spec.isProbabilityMeasure_right

/-- A measure of finite weighted Wasserstein cost `∑ j ∈ s, w j * W_p(ν, μ j) ^ q`, for `0 < q`,
is a probability law, provided some law `μ i` with `i ∈ s` of positive weight is a probability law:
the corresponding summand bounds `W_p(ν, μ i)`. -/
theorem isProbabilityMeasure_of_sum_mul_wassersteinEDist_rpow_ne_top {ι : Type*} {s : Finset ι}
    {w : ι → ℝ≥0∞} {μ : ι → Measure X} {i : ι} (hi : i ∈ s) (hwi : w i ≠ 0)
    [IsProbabilityMeasure (μ i)] {q : ℝ} (hq : 0 < q)
    (h : ∑ j ∈ s, w j * wassersteinEDist p ν (μ j) ^ q ≠ ∞) : IsProbabilityMeasure ν := by
  have hW : wassersteinEDist p ν (μ i) ≠ ∞ := fun htop ↦ ENNReal.sum_ne_top.1 h i hi <| by
    rw [htop, ENNReal.top_rpow_of_pos hq, ENNReal.mul_top hwi]
  exact
    (exists_isCoupling_of_wassersteinEDist_ne_top hW).choose_spec.swap.isProbabilityMeasure_right

/-- At the exponent `0` the objective of a jointly measurable ground distance is identically `0`,
so the Wasserstein distance of any two coupled measures vanishes. Thus distance-specific results
below exclude `p = 0`, although monotonicity in the exponent remains valid when its lower exponent
is `0`. -/
theorem wassersteinEDist_exponent_zero (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (h : ∃ π, IsCoupling π μ ν) :
    wassersteinEDist 0 μ ν = 0 := by
  obtain ⟨π, hπ⟩ := h
  exact nonpos_iff_eq_zero.1 ((wassersteinEDist_le hπ 0).trans_eq
    (eLpNorm_exponent_zero hd.aestronglyMeasurable))

/-- Scaling both measures by the same nonzero finite factor scales their Wasserstein distance by
the corresponding `L^p` factor. At `p = ∞` this factor is one. -/
theorem wassersteinEDist_smul (hc₀ : a ≠ 0) (hc_top : a ≠ ∞) :
    wassersteinEDist p (a • μ) (a • ν) =
      a ^ (1 / p).toReal * wassersteinEDist p μ ν := by
  have hc₀' : a ^ (1 / p).toReal ≠ 0 := by
    intro h
    rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact hc₀ ha
    · exact hc_top ha
  have hc_top' : a ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc_top
  apply le_antisymm
  · nth_rewrite 2 [wassersteinEDist]
    rw [ENNReal.mul_iInf_of_ne hc₀' hc_top']
    simp_rw [ENNReal.mul_iInf_of_ne hc₀' hc_top']
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
    calc
      wassersteinEDist p (a • μ) (a • ν)
          ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (a • π) :=
        wassersteinEDist_le (hπ.smul a) p
      _ = a ^ (1 / p).toReal * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
        simpa only [smul_eq_mul] using
          eLpNorm_smul_measure_of_ne_zero hc₀
            (fun z : X × X ↦ edist z.1 z.2) p π
  · refine le_wassersteinEDist fun π hπ ↦ ?_
    have hπ' : IsCoupling (a⁻¹ • π) μ ν := by
      simpa only [smul_smul, ENNReal.inv_mul_cancel hc₀ hc_top, one_smul] using hπ.smul a⁻¹
    calc
      a ^ (1 / p).toReal * wassersteinEDist p μ ν
          ≤ a ^ (1 / p).toReal *
              eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (a⁻¹ • π) :=
        by simpa only [mul_comm] using
          mul_le_mul_left (wassersteinEDist_le hπ' p) (a ^ (1 / p).toReal)
      _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
        simpa only [smul_eq_mul, smul_smul, ENNReal.mul_inv_cancel hc₀ hc_top, one_smul]
          using (eLpNorm_smul_measure_of_ne_zero hc₀
            (fun z : X × X ↦ edist z.1 z.2) p (a⁻¹ • π)).symm

end EDist

section Perturbation

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- **Moving a piece of mass to a single point.** Replacing the part `τ` of the measure `σ + τ`
by the Dirac mass at `x₀` carrying the same total mass costs at most the `L^p (τ)` seminorm of
the distance to `x₀`: the plan that leaves `σ` where it is and sends every point of `τ` to `x₀`
is a coupling of the two measures, and its objective is exactly that seminorm. -/
theorem wassersteinEDist_add_smul_dirac_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) (σ τ : Measure X) (x₀ : X) :
    wassersteinEDist p (σ + τ) (σ + τ univ • Measure.dirac x₀) ≤
      eLpNorm (fun x ↦ edist x x₀) p τ := by
  set f : X × X → ℝ≥0∞ := fun z ↦ edist z.1 z.2 with hf_def
  have hdiag : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  have hpair : Measurable fun x : X ↦ (x, x₀) := measurable_id.prodMk measurable_const
  have hcoupling : IsCoupling (σ.map (fun x ↦ (x, x)) + τ.map (fun x ↦ (x, x₀)))
      (σ + τ) (σ + τ univ • Measure.dirac x₀) := by
    constructor
    · rw [Measure.fst_add, Measure.fst, Measure.fst, Measure.map_map measurable_fst hdiag,
        Measure.map_map measurable_fst hpair]
      simp [Function.comp_def]
    · rw [Measure.snd_add, Measure.snd, Measure.snd, Measure.map_map measurable_snd hdiag,
        Measure.map_map measurable_snd hpair]
      simp [Function.comp_def, Measure.map_const]
  refine (wassersteinEDist_le hcoupling p).trans_eq ?_
  set E : Set (X × X) := {z | f z ≠ 0} with hE_def
  have hE : MeasurableSet E := hd (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hAE : σ.map (fun x ↦ (x, x)) E = 0 := by
    have hpre : (fun x : X ↦ (x, x)) ⁻¹' E = ∅ := by
      ext x
      simp [hE_def, hf_def]
    rw [Measure.map_apply hdiag hE, hpre, measure_empty]
  have hind : E.indicator f = f := by
    funext z
    by_cases hz : f z = 0
    · rw [Set.indicator_of_notMem (by simpa [hE_def] using hz), hz]
    · exact Set.indicator_of_mem hz f
  calc eLpNorm f p (σ.map (fun x ↦ (x, x)) + τ.map (fun x ↦ (x, x₀)))
      = eLpNorm (E.indicator f) p (σ.map (fun x ↦ (x, x)) + τ.map (fun x ↦ (x, x₀))) := by
        rw [hind]
    _ = eLpNorm f p ((σ.map (fun x ↦ (x, x)) + τ.map (fun x ↦ (x, x₀))).restrict E) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet
    _ = eLpNorm f p ((τ.map (fun x ↦ (x, x₀))).restrict E) := by
        rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hAE, zero_add]
    _ = eLpNorm (E.indicator f) p (τ.map (fun x ↦ (x, x₀))) :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet).symm
    _ = eLpNorm f p (τ.map (fun x ↦ (x, x₀))) := by rw [hind]
    _ = eLpNorm (fun x ↦ edist x x₀) p τ :=
        eLpNorm_map_measure hd.aestronglyMeasurable hpair.aemeasurable


end Perturbation

section Measurable

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- The diagonal coupling `graphPlan id μ` has zero displacement, as soon as the ground extended
distance is almost everywhere measurable under it. -/
theorem eLpNorm_edist_graphPlan_id_eq_zero {μ : Measure X}
    (hd : AEMeasurable (fun z : X × X ↦ edist z.1 z.2) (graphPlan id μ)) (p : ℝ≥0∞) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (graphPlan id μ) = 0 := by
  rw [graphPlan_def] at hd ⊢
  rw [eLpNorm_map_measure hd.aestronglyMeasurable (by fun_prop)]
  exact eLpNorm_eq_zero_of_ae_zero (.of_forall fun x ↦ by simp)

/-- The Wasserstein distance from a measure to itself vanishes as soon as the ground extended
distance is almost everywhere measurable under the diagonal coupling `graphPlan id μ`. Both
`TauCeti.wassersteinEDist_self` and `TauCeti.wassersteinEDist_self_of_measurable_edist` are special
cases. -/
theorem wassersteinEDist_self_of_aemeasurable_edist {μ : Measure X}
    (hd : AEMeasurable (fun z : X × X ↦ edist z.1 z.2) (graphPlan id μ)) (p : ℝ≥0∞) :
    wassersteinEDist p μ μ = 0 :=
  nonpos_iff_eq_zero.mp <| (wassersteinEDist_le (isCoupling_graphPlan_id μ) p).trans_eq
    (eLpNorm_edist_graphPlan_id_eq_zero hd p)

/-- The Wasserstein distance from a measure to itself vanishes: the diagonal coupling has zero
displacement almost everywhere.

Some measurability is unavoidable here — for the trivial `σ`-algebra on an unbounded metric space
every coupling has infinite objective at `p = ∞` — but a measurable diagonal is enough, and it is
an instance rather than a side condition, which is what makes this usable as a `simp` lemma. -/
@[simp]
theorem wassersteinEDist_self [MeasurableEq X] (p : ℝ≥0∞) (μ : Measure X) :
    wassersteinEDist p μ μ = 0 := by
  refine wassersteinEDist_self_of_aemeasurable_edist
    ((aemeasurable_const (b := (0 : ℝ≥0∞))).congr ?_) p
  filter_upwards [ae_snd_eq_graphPlan (T := (id : X → X)) (μ := μ) aemeasurable_id] with z hz
  simp [hz]

/-- Wasserstein distance from a measure to itself vanishes when the ground extended distance is
measurable. Unlike `TauCeti.wassersteinEDist_self`, this form does not require a measurable
diagonal, which need not exist on a non-separated pseudometric Borel space. -/
theorem wassersteinEDist_self_of_measurable_edist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) (μ : Measure X) :
    wassersteinEDist p μ μ = 0 :=
  wassersteinEDist_self_of_aemeasurable_edist hd.aemeasurable p

/-- **Symmetry.** Exchanging the two measures does not change their Wasserstein distance. -/
theorem wassersteinEDist_comm (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    (μ ν : Measure X) : wassersteinEDist p μ ν = wassersteinEDist p ν μ := by
  have key : ∀ (μ ν : Measure X), wassersteinEDist p ν μ ≤ wassersteinEDist p μ ν := by
    intro μ ν
    refine le_wassersteinEDist fun π hπ ↦ ?_
    calc wassersteinEDist p ν μ
        ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (π.map Prod.swap) :=
          wassersteinEDist_le (isCoupling_map_swap_iff.2 hπ) p
      _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
          rw [eLpNorm_map_measure hd.aestronglyMeasurable measurable_swap.aemeasurable]
          exact eLpNorm_congr_ae (.of_forall fun z ↦ edist_comm z.2 z.1)
  exact le_antisymm (key ν μ) (key μ ν)

end Measurable

section MeasurableEDist

variable [EDist X]

/-- **Monotonicity in the exponent.** If the first marginal is a probability measure, then the
Wasserstein distance is monotone in `p`. -/
theorem wassersteinEDist_mono_exponent (hpq : p ≤ q) (μ ν : Measure X)
    [IsProbabilityMeasure μ] :
    wassersteinEDist p μ ν ≤ wassersteinEDist q μ ν := by
  refine iInf₂_mono fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

section Dirac

/-- A measure has finite `p`-moment if its extended distance from some basepoint belongs to
`L^p`. On an extended pseudometric space, this condition refers to one finite-distance component;
see `TauCeti.memLp_edist_iff_of_edist_ne_top` for independence within that component. -/
def HasFiniteMoment (p : ℝ≥0∞) (ν : Measure X) : Prop :=
  ∃ x : X, MemLp (fun y ↦ edist x y) p ν

/-- A measure has finite `p`-moment exactly when its distance from some basepoint belongs to
`L^p`. -/
theorem hasFiniteMoment_def :
    HasFiniteMoment p ν ↔ ∃ x : X, MemLp (fun y ↦ edist x y) p ν :=
  Iff.rfl

/-- Scaling a measure by a finite constant preserves finite `p`-moments. -/
theorem HasFiniteMoment.smul_measure {ν : Measure X} (h : HasFiniteMoment p ν) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : HasFiniteMoment p (c • ν) :=
  let ⟨x, hx⟩ := h
  ⟨x, hx.smul_measure hc⟩

/-- The `L^p`-seminorm of the distance to `x` is at most the Wasserstein distance from `δ x`, for
every measure `ν`: a coupling for which the ground distance is not almost everywhere strongly
measurable has infinite cost. -/
theorem eLpNorm_edist_le_wassersteinEDist_dirac_left (p : ℝ≥0∞) (x : X) (ν : Measure X) :
    eLpNorm (fun y ↦ edist x y) p ν ≤ wassersteinEDist p (Measure.dirac x) ν := by
  refine le_wassersteinEDist fun π hπ ↦ ?_
  by_cases hm : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) π
  · exact (hπ.eLpNorm_dirac_left hm p).ge
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]
    exact le_top

/-- The mirror image of `TauCeti.eLpNorm_edist_le_wassersteinEDist_dirac_left`: the
`L^p`-seminorm of the distance to `y` is at most the Wasserstein distance to `δ y`, for every
measure `μ`. -/
theorem eLpNorm_edist_le_wassersteinEDist_dirac_right (p : ℝ≥0∞) (μ : Measure X) (y : X) :
    eLpNorm (fun x ↦ edist x y) p μ ≤ wassersteinEDist p μ (Measure.dirac y) := by
  refine le_wassersteinEDist fun π hπ ↦ ?_
  by_cases hm : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) π
  · have hswap : MeasurePreserving Prod.swap (π.map Prod.swap) π :=
      MeasurableEquiv.prodComm.measurePreserving_symm π
    rw [← eLpNorm_comp_measurePreserving hm hswap]
    exact ((isCoupling_map_swap_iff.2 hπ).eLpNorm_dirac_left
      (hm.comp_measurePreserving hswap) p).ge
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]
    exact le_top

/-- **The unique-coupling identity.** A Dirac source has exactly one coupling with each
probability target, so the Wasserstein distance from `δ x` is the `L^p (ν)` seminorm of the ground
distance to `x`. This is the identity that later identifies the finite-moment space `P_p (X)` with
the finite-distance component of a Dirac law. -/
@[simp]
theorem wassersteinEDist_dirac_left (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    (x : X) (ν : Measure X) [IsProbabilityMeasure ν] :
    wassersteinEDist p (Measure.dirac x) ν = eLpNorm (fun y ↦ edist x y) p ν := by
  have hπ := isCoupling_map_prodMk x ν
  refine le_antisymm ((wassersteinEDist_le hπ p).trans_eq
    (hπ.eLpNorm_dirac_left hd.aestronglyMeasurable p)) ?_
  exact eLpNorm_edist_le_wassersteinEDist_dirac_left p x ν

/-- The finite-moment condition about a specified basepoint is exactly finite Wasserstein distance
from its Dirac measure. -/
theorem memLp_edist_iff_wassersteinEDist_dirac_ne_top
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (x : X) (ν : Measure X)
    [IsProbabilityMeasure ν] :
    MemLp (fun y ↦ edist x y) p ν ↔ wassersteinEDist p (Measure.dirac x) ν ≠ ∞ := by
  rw [wassersteinEDist_dirac_left hd]
  exact ⟨MemLp.eLpNorm_ne_top, fun h ↦ memLp_iff_eLpNorm_of_isFiniteMeasure.2 h.lt_top⟩

/-- The existential finite-moment predicate is equivalently finite Wasserstein distance from some
Dirac measure. -/
theorem hasFiniteMoment_iff_exists_wassersteinEDist_dirac_ne_top
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (ν : Measure X)
    [IsProbabilityMeasure ν] :
    HasFiniteMoment p ν ↔ ∃ x, wassersteinEDist p (Measure.dirac x) ν ≠ ∞ := by
  simp only [HasFiniteMoment, memLp_edist_iff_wassersteinEDist_dirac_ne_top hd]

/-- **The two-Dirac value.** The only coupling of `δ x` with `δ y` is `δ (x, y)`, so the
Wasserstein distance of two Dirac measures is the ground distance of their atoms, for every
nonzero exponent: `W_p (δ_x, δ_y) = d (x, y)`.

Uniqueness of the coupling pins the infimum down without any measurability of the ground
distance, which is also what makes this a usable `simp` lemma: the one-sided Dirac identities
that would otherwise normalise its left-hand side all ask for a jointly measurable ground
distance, so they do not fire here. -/
@[simp]
theorem wassersteinEDist_dirac_dirac [MeasurableSingletonClass X] (hp : p ≠ 0) (x y : X) :
    wassersteinEDist p (Measure.dirac x) (Measure.dirac y) = edist x y := by
  have hdirac : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (Measure.dirac (x, y)) = edist x y := by
    rw [eLpNorm_dirac _ (x, y) hp, eNorm_eq_self]
  refine le_antisymm ?_ (le_wassersteinEDist fun π hπ ↦ ?_)
  · exact hdirac ▸ wassersteinEDist_le (isCoupling_dirac_dirac x y) p
  · rw [hπ.eq_dirac, hdirac]

end Dirac

end MeasurableEDist

section Measurable

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]

section Dirac

/-- The mirror image of `TauCeti.wassersteinEDist_dirac_left`: the Wasserstein distance to a Dirac
target is the `L^p (μ)` seminorm of the ground distance to the atom. -/
@[simp]
theorem wassersteinEDist_dirac_right (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    (μ : Measure X) [IsProbabilityMeasure μ] (y : X) :
    wassersteinEDist p μ (Measure.dirac y) = eLpNorm (fun x ↦ edist x y) p μ := by
  rw [wassersteinEDist_comm hd, wassersteinEDist_dirac_left hd]
  exact eLpNorm_congr_ae (.of_forall fun x ↦ edist_comm y x)

/-- Moving the basepoint of the Dirac source costs at most the ground distance between the
basepoints. The target is any measure: if it is not a probability measure, both distances are
infinite. See `TauCeti.memLp_edist_iff_of_edist_ne_top` for basepoint independence of the
finite-moment condition. -/
theorem wassersteinEDist_dirac_left_le_add (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp : 1 ≤ p) (x₀ x₁ : X) (ν : Measure X) :
    wassersteinEDist p (Measure.dirac x₁) ν
      ≤ edist x₁ x₀ + wassersteinEDist p (Measure.dirac x₀) ν := by
  rcases eq_or_ne (wassersteinEDist p (Measure.dirac x₀) ν) ⊤ with htop | hne
  · simp [htop]
  have := isProbabilityMeasure_right_of_wassersteinEDist_ne_top hne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hconst : eLpNorm (fun _ : X ↦ edist x₁ x₀) p ν = edist x₁ x₀ := by
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero ν)]
    simp
  have hsec : AEStronglyMeasurable (fun y ↦ edist x₁ y) ν :=
    (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [wassersteinEDist_dirac_left hd, wassersteinEDist_dirac_left hd, ← hconst]
  calc eLpNorm (fun y ↦ edist x₁ y) p ν
      ≤ eLpNorm ((fun _ : X ↦ edist x₁ x₀) + fun y ↦ edist x₀ y) p ν :=
        eLpNorm_mono_eNorm hsec fun y ↦ by simpa using edist_triangle x₁ x₀ y
    _ ≤ eLpNorm (fun _ : X ↦ edist x₁ x₀) p ν + eLpNorm (fun y ↦ edist x₀ y) p ν :=
        eLpNorm_add_le hp

/-- **The triangle inequality through a Dirac law.** The Wasserstein distance of a measure to a
Dirac law is at most the distance to any intermediate measure plus the distance from it to the Dirac
law. If one of the two measures is not a probability measure, the right-hand side is infinite.
A Dirac law has a single coupling with each probability measure, so no gluing, and hence no standard
Borel hypothesis, is needed; compare `TauCeti.wassersteinEDist_triangle`. -/
theorem wassersteinEDist_triangle_dirac (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp : 1 ≤ p) (μ ν : Measure X) (y : X) :
    wassersteinEDist p μ (Measure.dirac y) ≤
      wassersteinEDist p μ ν + wassersteinEDist p ν (Measure.dirac y) := by
  rcases eq_or_ne (wassersteinEDist p ν (Measure.dirac y)) ⊤ with htop | hν
  · simp [htop]
  rcases eq_or_ne (wassersteinEDist p μ ν) ⊤ with htop | hμ
  · simp [htop]
  rw [wassersteinEDist_comm hd] at hν hμ
  have := isProbabilityMeasure_right_of_wassersteinEDist_ne_top hν
  have := isProbabilityMeasure_right_of_wassersteinEDist_ne_top hμ
  have hy : Measurable fun x : X ↦ edist x y := hd.comp (measurable_id.prodMk measurable_const)
  rw [wassersteinEDist_dirac_right hd, wassersteinEDist_dirac_right hd, wassersteinEDist]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun π hπ ↦ ?_
  -- Read both distances to the atom on the coupling `π`, then apply Minkowski's inequality.
  rw [← eLpNorm_comp_measurePreserving hy.aestronglyMeasurable hπ.measurePreserving_fst,
    ← eLpNorm_comp_measurePreserving hy.aestronglyMeasurable hπ.measurePreserving_snd]
  refine (eLpNorm_mono_eNorm (hy.comp measurable_fst).aestronglyMeasurable fun z ↦ ?_).trans
    (eLpNorm_add_le hp)
  simpa using edist_triangle z.1 z.2 y

/-- Finite `p`-moment about a basepoint is independent of the basepoint inside a fixed
finite-distance component. On an extended pseudometric space the finite-distance hypothesis cannot
be dropped: basepoints in different components can have unrelated moment conditions. -/
theorem memLp_edist_iff_of_edist_ne_top
    {x₀ x₁ : X} {ν : Measure X}
    (h₀ : AEStronglyMeasurable (fun y ↦ edist x₀ y) ν)
    (h₁ : AEStronglyMeasurable (fun y ↦ edist x₁ y) ν)
    (hx : edist x₁ x₀ ≠ ∞) [IsFiniteMeasure ν] :
    MemLp (fun y ↦ edist x₀ y) p ν ↔ MemLp (fun y ↦ edist x₁ y) p ν := by
  constructor
  · intro h
    exact ((memLp_const_eNorm (μ := ν) (p := p) (c := edist x₁ x₀) hx).add h).of_le_eNorm h₁
      (.of_forall fun y ↦ by
        simpa only [Pi.add_apply, eNorm_eq_self] using edist_triangle x₁ x₀ y)
  · intro h
    have hx' : edist x₀ x₁ ≠ ∞ := edist_comm x₀ x₁ ▸ hx
    exact ((memLp_const_eNorm (μ := ν) (p := p) (c := edist x₀ x₁) hx').add h).of_le_eNorm h₀
      (.of_forall fun y ↦ by
        simpa only [Pi.add_apply, eNorm_eq_self] using edist_triangle x₀ x₁ y)

/-- Finiteness of the Wasserstein distance from a Dirac source transfers to every basepoint at
finite ground distance from the original basepoint. -/
theorem wassersteinEDist_dirac_left_ne_top (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {x₀ x₁ : X} (hx : edist x₁ x₀ ≠ ∞) (ν : Measure X)
    (h : wassersteinEDist p (Measure.dirac x₀) ν ≠ ∞) :
    wassersteinEDist p (Measure.dirac x₁) ν ≠ ∞ := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_right_of_wassersteinEDist_ne_top h
  rw [← memLp_edist_iff_wassersteinEDist_dirac_ne_top hd] at h ⊢
  exact (memLp_edist_iff_of_edist_ne_top
    (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hx).1 h

end Dirac

section Triangle

variable [StandardBorelSpace X]

/-- **The triangle inequality.** This holds for `1 ≤ p` when the middle measure is finite and the
measurable space is standard Borel. -/
theorem wassersteinEDist_triangle (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp : 1 ≤ p)
    (μ : Measure X) (ν : Measure X) [IsFiniteMeasure ν] (ρ : Measure X) :
    wassersteinEDist p μ ρ ≤ wassersteinEDist p μ ν + wassersteinEDist p ν ρ := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun π hπ σ hσ ↦ ?_
  have : IsFiniteMeasure σ := hσ.isFiniteMeasure
  obtain ⟨γ, hγπ, hγσ⟩ := Measure.exists_glue_of_standardBorel_right π σ (by
    rw [hπ.snd_eq, hσ.fst_eq])
  have hcoup : IsCoupling (γ.map (Prod.map id Prod.snd)) μ ρ :=
    ⟨(Measure.fst_map_prodMap_id_snd hγπ).trans hπ.fst_eq,
      (Measure.snd_map_prodMap_id_snd hγσ).trans hσ.snd_eq⟩
  exact (wassersteinEDist_le hcoup p).trans
    (MeasureTheory.eLpNorm_map_prodMap_id_snd_le hp hγπ hγσ hd hd hd fun x y z ↦
      edist_triangle x y z)

/-- Two measures within `W_p`-distance `a` and `b` of Dirac masses at `x₀` and `x₁` are within
`W_p`-distance `a + edist x₀ x₁ + b` of each other. -/
theorem wassersteinEDist_le_add_edist_add_of_wassersteinEDist_dirac_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp : 1 ≤ p)
    {x₀ x₁ : X} {μ₀ μ₁ : Measure X} {a b : ℝ≥0∞}
    (h₀ : wassersteinEDist p (Measure.dirac x₀) μ₀ ≤ a)
    (h₁ : wassersteinEDist p (Measure.dirac x₁) μ₁ ≤ b) :
    wassersteinEDist p μ₀ μ₁ ≤ a + edist x₀ x₁ + b := by
  calc wassersteinEDist p μ₀ μ₁
      ≤ wassersteinEDist p μ₀ (Measure.dirac x₀) +
        (wassersteinEDist p (Measure.dirac x₀) (Measure.dirac x₁) +
          wassersteinEDist p (Measure.dirac x₁) μ₁) :=
        (wassersteinEDist_triangle hd hp _ _ _).trans
          (add_le_add le_rfl (wassersteinEDist_triangle hd hp _ _ _))
    _ ≤ a + (edist x₀ x₁ + b) := by
        rw [wassersteinEDist_comm hd p μ₀ (Measure.dirac x₀),
          wassersteinEDist_dirac_dirac (zero_lt_one.trans_le hp).ne']
        gcongr
    _ = a + edist x₀ x₁ + b := (add_assoc _ _ _).symm

end Triangle

end Measurable

section EMetricMoment

variable [PseudoEMetricSpace X]

/-- A Dirac law has finite `p`-moment for every exponent: its distance from its atom vanishes
almost everywhere. -/
theorem hasFiniteMoment_dirac [OpensMeasurableSpace X] (p : ℝ≥0∞) (x : X) :
    HasFiniteMoment p (Measure.dirac x) := by
  refine hasFiniteMoment_def.2 ⟨x, MemLp.of_eNorm_bound (C := 0)
    measurable_edist_right.aestronglyMeasurable ENNReal.zero_ne_top ?_⟩
  filter_upwards [ae_eq_dirac' (a := x) (measurable_edist_right (x := x))] with y hy
  simp only [eNorm_eq_self, hy, Function.const_apply, edist_self, le_refl]

/-- For a jointly measurable ground distance, the Wasserstein distance between two probability
measures is at most the diameter of the space, for every exponent: the product coupling moves no
point by more than the diameter. -/
theorem wassersteinEDist_le_ediam (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p μ ν ≤ Metric.ediam (univ : Set X) := by
  refine (wassersteinEDist_le (isCoupling_prod μ ν) p).trans ?_
  refine (eLpNorm_le_of_ae_eNorm_bound (C := Metric.ediam (univ : Set X)) hd.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)).trans (by simp)
  rw [eNorm_eq_self]
  exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

end EMetricMoment

section MetricMoment

variable [PseudoMetricSpace X]

/-- On an ordinary pseudometric space, a finite measure with finite `p`-moment at some basepoint
has finite `p`-moment at every basepoint whose distance section is almost-everywhere strongly
measurable. -/
theorem HasFiniteMoment.memLp
    (h : HasFiniteMoment p ν) {x : X}
    (hd : AEStronglyMeasurable (fun y ↦ edist x y) ν)
    [IsFiniteMeasure ν] : MemLp (fun y ↦ edist x y) p ν := by
  obtain ⟨x₀, hx₀⟩ := h
  exact (memLp_edist_iff_of_edist_ne_top hx₀.aestronglyMeasurable hd
    (edist_ne_top x x₀)).1 hx₀

/-- A Lipschitz real function is integrable against a finite measure with finite first moment: it
grows at most linearly in the distance to a basepoint. These are the test functions of the
Kantorovich–Rubinstein formula for `W₁`. -/
theorem HasFiniteMoment.integrable_of_lipschitzWith [OpensMeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (h : HasFiniteMoment 1 ν) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) : Integrable f ν := by
  obtain ⟨x₀, hx₀⟩ := h
  have hint : Integrable (fun y ↦ dist y x₀) ν :=
    memLp_one_iff_integrable.1 (memLp_dist_iff_memLp_edist.2 hx₀)
  refine ((integrable_const |f x₀|).add (hint.const_mul K)).mono'
    hf.continuous.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hy := hf.dist_le_mul y x₀
  rw [Real.dist_eq] at hy
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f y) (f x₀)]

/-- A finite measure carried by a bounded set has finite `p`-moment for every exponent: the ground
distance to a basepoint is bounded on that set. -/
theorem hasFiniteMoment_of_ae_mem_of_isBounded [OpensMeasurableSpace X] {ν : Measure X}
    {s : Set X} [IsFiniteMeasure ν] (x₀ : X) (hs : Bornology.IsBounded s) (hν : ∀ᵐ y ∂ν, y ∈ s) :
    HasFiniteMoment p ν := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall x₀
  refine hasFiniteMoment_def.2 ⟨x₀, MemLp.of_eNorm_bound (C := ENNReal.ofReal r)
    measurable_edist_right.aestronglyMeasurable ENNReal.ofReal_ne_top ?_⟩
  filter_upwards [hν] with y hy
  simpa only [eNorm_eq_self, edist_dist, dist_comm x₀] using
    ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 (hr hy))

/-- A finite measure carried by a finite set has finite `p`-moment for every exponent: the ground
distance to a basepoint is bounded on that finite set. -/
theorem hasFiniteMoment_of_ae_mem_finset [OpensMeasurableSpace X] {ν : Measure X}
    {s : Finset X} [IsFiniteMeasure ν] (x₀ : X) (hs : ∀ᵐ y ∂ν, y ∈ s) :
    HasFiniteMoment p ν :=
  hasFiniteMoment_of_ae_mem_of_isBounded x₀ s.finite_toSet.isBounded hs

/-- On a nonempty bounded pseudometric space, for instance a nonempty compact one, every finite
measure has finite `p`-moment for every exponent: the ground distance is bounded. -/
theorem hasFiniteMoment_of_boundedSpace [OpensMeasurableSpace X] [BoundedSpace X] [Nonempty X]
    (ν : Measure X) [IsFiniteMeasure ν] : HasFiniteMoment p ν :=
  hasFiniteMoment_of_ae_mem_of_isBounded (Classical.arbitrary X) (Bornology.IsBounded.all _)
    (.of_forall fun _ ↦ Set.mem_univ _)

/-- On an ordinary pseudometric space, the finite-moment condition can be tested at any prescribed
basepoint whose distance section is almost-everywhere strongly measurable. -/
theorem hasFiniteMoment_iff_memLp_edist {x : X} {ν : Measure X}
    (hd : AEStronglyMeasurable (fun y ↦ edist x y) ν) [IsFiniteMeasure ν] :
    HasFiniteMoment p ν ↔ MemLp (fun y ↦ edist x y) p ν :=
  ⟨fun h ↦ h.memLp hd, fun h ↦ ⟨x, h⟩⟩

/-- For a finite nonzero exponent `p`, the finite-moment condition for a finite measure is
equivalent to finiteness of its `p`-moment about any basepoint. -/
theorem hasFiniteMoment_iff_lintegral_edist_rpow_ne_top [OpensMeasurableSpace X]
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : X) (ν : Measure X) [IsFiniteMeasure ν] :
    HasFiniteMoment p ν ↔ ∫⁻ y, edist x y ^ p.toReal ∂ν ≠ ∞ := by
  rw [hasFiniteMoment_iff_memLp_edist (x := x) measurable_edist_right.aestronglyMeasurable]
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp
      measurable_edist_right.aestronglyMeasurable, lt_top_iff_ne_top]
  simp only [eNorm_eq_self]

/-- For a finite nonzero exponent `p`, a finite measure with finite `p`-moment integrates every
finite multiple of the `p`-th power of the distance to a basepoint to a finite value; this is the
integrability half of the split upper bound for the cost `edist ^ p`. -/
theorem HasFiniteMoment.lintegral_const_mul_edist_rpow_ne_top [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (hν : HasFiniteMoment p ν) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (x : X) {c : ℝ≥0∞} (hc : c ≠ ∞) : ∫⁻ y, c * edist x y ^ p.toReal ∂ν ≠ ∞ := by
  rw [lintegral_const_mul' _ _ hc]
  exact ENNReal.mul_ne_top hc ((hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x ν).1 hν)

/-- Adding a finite measure with finite `p`-moment preserves finite `p`-moment. -/
theorem HasFiniteMoment.add_measure [OpensMeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure ν] (hμ : HasFiniteMoment p μ)
    (hν : HasFiniteMoment p ν) : HasFiniteMoment p (μ + ν) := by
  obtain ⟨x, hx⟩ := hμ
  -- Apply the measure-addition API to the real-valued distance section.
  have hdist (σ : Measure X) :
      MemLp (fun y ↦ dist y x) p σ ↔ MemLp (fun y ↦ edist x y) p σ :=
    memLp_dist_iff_memLp_edist
  exact ⟨x, (hdist _).1 (((hdist _).2 hx).add_measure
    ((hdist _).2 (hν.memLp measurable_edist_right.aestronglyMeasurable)))⟩

/-- On an ordinary pseudometric space, the finite-moment condition is equivalent to finite
Wasserstein distance from the Dirac law at any prescribed basepoint. -/
theorem hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (x : X) (ν : Measure X)
    [IsProbabilityMeasure ν] :
    HasFiniteMoment p ν ↔ wassersteinEDist p (Measure.dirac x) ν ≠ ∞ :=
  (hasFiniteMoment_iff_memLp_edist (x := x)
      (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).trans
    (memLp_edist_iff_wassersteinEDist_dirac_ne_top hd x ν)

/-- The `1`-Wasserstein distance to a Dirac law is the mean distance to its atom, as a real
integral, for a probability measure with a finite first moment. -/
theorem wassersteinEDist_one_dirac_right (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ : Measure X} [IsProbabilityMeasure μ] {y : X} (hμ : Integrable (fun x ↦ dist x y) μ) :
    wassersteinEDist 1 μ (Measure.dirac y) = ENNReal.ofReal (∫ x, dist x y ∂μ) := by
  have h (x : X) : edist x y = ‖dist x y‖ₑ := by
    rw [edist_dist, Real.eNorm_eq_ofReal dist_nonneg]
  simp_rw [wassersteinEDist_dirac_right hd, h]
  rw [eLpNorm_eNorm _ hμ.aestronglyMeasurable, hμ.eLpNorm_one_eq_ofReal_integral_norm]
  simp only [Real.norm_of_nonneg dist_nonneg]

/-- The mirror image of `TauCeti.wassersteinEDist_one_dirac_right`: the `1`-Wasserstein distance
from a Dirac law is the mean distance from its atom, as a real integral, for a probability measure
with a finite first moment. -/
theorem wassersteinEDist_one_dirac_left (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {ν : Measure X} [IsProbabilityMeasure ν] {x : X} (hν : Integrable (fun y ↦ dist x y) ν) :
    wassersteinEDist 1 (Measure.dirac x) ν = ENNReal.ofReal (∫ y, dist x y ∂ν) := by
  simp_rw [dist_comm x] at hν ⊢
  rw [wassersteinEDist_comm hd, wassersteinEDist_one_dirac_right hd hν]

section Anchor

/-- **Displacement versus moment along a coupling.** If the first marginal of `π` has finite
`p`-moment at `x₀`, then the `L^p (π)` displacement is finite exactly when the second marginal has
finite `p`-moment. -/
theorem memLp_edist_iff_hasFiniteMoment_of_isCoupling
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {x₀ : X} {μ₀ ν : Measure X}
    {π : Measure (X × X)} [IsFiniteMeasure ν] (hπ : IsCoupling π μ₀ ν)
    (hx₀ : MemLp (fun y ↦ edist x₀ y) p μ₀) :
    MemLp (fun z : X × X ↦ edist z.1 z.2) p π ↔ HasFiniteMoment p ν := by
  have hdR : Measurable fun z : X × X ↦ dist z.1 z.2 := by
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hd.ennreal_toReal
  have hbase : ∀ σ : Measure X, AEStronglyMeasurable (fun y : X ↦ dist y x₀) σ := fun _ ↦
    (hdR.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hmoment : MemLp (fun y ↦ dist y x₀) p ν ↔ HasFiniteMoment p ν :=
    memLp_dist_iff_memLp_edist.trans
      (hasFiniteMoment_iff_memLp_edist
        (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  have hmap : MemLp (fun z : X × X ↦ dist z.2 x₀) p π ↔ MemLp (fun y ↦ dist y x₀) p ν := by
    rw [← hπ.measurePreserving_snd.map_eq]
    simpa only [Function.comp_def] using
      (memLp_map_measure_iff (g := fun y : X ↦ dist y x₀) (hbase _)
        measurable_snd.aemeasurable).symm
  have hfst : MemLp (fun z : X × X ↦ dist z.1 x₀) p π := by
    simpa only [Function.comp_def] using
      (memLp_dist_iff_memLp_edist.mpr hx₀).comp_measurePreserving
        hπ.measurePreserving_fst
  constructor
  · intro hdist
    have hdistR : MemLp (fun z : X × X ↦ dist z.1 z.2) p π := by
      refine hdist.congr_eNorm hdR.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      simp only [eNorm_eq_self, Real.eNorm_eq_ofReal dist_nonneg, edist_dist]
    refine hmoment.mp (hmap.mp ((hfst.add hdistR).mono
      (hdR.comp (measurable_snd.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)))
    simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Pi.add_apply,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    simpa only [dist_comm, add_comm] using dist_triangle z.2 z.1 x₀
  · intro hν
    refine (hfst.add (hmap.mpr (hmoment.mpr hν))).of_le_eNorm hd.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    simp only [eNorm_eq_self, Pi.add_apply, Real.eNorm_eq_ofReal (add_nonneg dist_nonneg
      dist_nonneg), edist_dist]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [dist_comm x₀] using dist_triangle z.1 x₀ z.2)

/-- A probability measure has finite `p`-moment exactly when it lies at finite `p`-Wasserstein
distance from a finite-moment anchor.

The hypothesis on the anchor is necessary, and
`TauCeti.hasFiniteMoment_iff_forall_hasFiniteMoment_iff_wassersteinEDist_ne_top` records that
guardrail: an infinite-moment probability law always belongs to its own finite-distance component,
but it does not have finite moment. -/
theorem hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {μ₀ ν : Measure X}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] (hμ₀ : HasFiniteMoment p μ₀) :
    HasFiniteMoment p ν ↔ wassersteinEDist p μ₀ ν ≠ ∞ := by
  obtain ⟨x₀, hx₀⟩ := hasFiniteMoment_def.mp hμ₀
  constructor
  · intro hν
    exact ne_top_of_le_ne_top
      ((memLp_edist_iff_hasFiniteMoment_of_isCoupling hd (isCoupling_prod μ₀ ν) hx₀).mpr
        hν).eLpNorm_ne_top (wassersteinEDist_le (isCoupling_prod μ₀ ν) p)
  · intro hν
    obtain ⟨π, hπ, hπtop⟩ := wassersteinEDist_lt_iff.mp hν.lt_top
    have := hπ.isFiniteMeasure_of_right
    exact (memLp_edist_iff_hasFiniteMoment_of_isCoupling hd hπ hx₀).mp
      (memLp_iff_eLpNorm_of_isFiniteMeasure.2 hπtop)

/-- Finite moment of the anchor is exactly the condition under which its finite-distance component
is the finite-moment space: the criterion above holds for every probability law if and only if the
anchor itself has finite `p`-moment. -/
theorem hasFiniteMoment_iff_forall_hasFiniteMoment_iff_wassersteinEDist_ne_top
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] :
    HasFiniteMoment p μ₀ ↔
      ∀ (ν : Measure X) [IsProbabilityMeasure ν],
        HasFiniteMoment p ν ↔ wassersteinEDist p μ₀ ν ≠ ∞ :=
  ⟨fun hμ₀ _ _ ↦ hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hμ₀,
    fun h ↦ (h μ₀).mpr (by
      rw [wassersteinEDist_self_of_measurable_edist hd p μ₀]
      exact ENNReal.zero_ne_top)⟩

/-- A measure of finite weighted Wasserstein cost `∑ j ∈ s, w j * W_p(ν, μ j) ^ q` has
finite `p`-moment, provided some law `μ i` with `i ∈ s` of positive weight has finite `p`-moment
and `0 < q`: the corresponding summand bounds `W_p(ν, μ i)`. -/
theorem hasFiniteMoment_of_sum_mul_wassersteinEDist_rpow_ne_top
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {ι : Type*} {s : Finset ι} {w : ι → ℝ≥0∞}
    {μ : ι → Measure X} {ν : Measure X} {i : ι} (hi : i ∈ s)
    (hwi : w i ≠ 0) [IsFiniteMeasure (μ i)] (hμ : HasFiniteMoment p (μ i)) {q : ℝ}
    (hq : 0 < q) (h : ∑ j ∈ s, w j * wassersteinEDist p ν (μ j) ^ q ≠ ∞) :
    HasFiniteMoment p ν := by
  have hi' : w i * wassersteinEDist p ν (μ i) ^ q ≠ ∞ :=
    ne_top_of_le_ne_top h (Finset.single_le_sum (f := fun j ↦ w j * wassersteinEDist p ν (μ j) ^ q)
      (fun _ _ ↦ bot_le) hi)
  have hW : wassersteinEDist p (μ i) ν ≠ ∞ := by
    rw [wassersteinEDist_comm hd]
    exact fun htop ↦ hi' (by rw [htop, ENNReal.top_rpow_of_pos hq, ENNReal.mul_top hwi])
  obtain ⟨π, hπ, hπtop⟩ := wassersteinEDist_lt_iff.mp hW.lt_top
  have : IsFiniteMeasure ν := ⟨by rw [← hπ.measure_univ_eq]; exact measure_lt_top _ _⟩
  obtain ⟨x₀, hx₀⟩ := hasFiniteMoment_def.mp hμ
  have := hπ.isFiniteMeasure_of_right
  exact (memLp_edist_iff_hasFiniteMoment_of_isCoupling hd hπ hx₀).mp
    (memLp_iff_eLpNorm_of_isFiniteMeasure.2 hπtop)

end Anchor

/-- **A point near two Dirac laws.** If a measure `ν` is within `W₂`-distance `R` of
both `δ_{x₀}` and `δ_{x₁}`, then outside any `ν`-null set `s` there is a point `z` with
`d(x₀, z)² + d(z, x₁)² ≤ 2 R²`: the two second moments of `ν` add up to at most `2 R²`, and some
point off `s` lies below their mean. Such a `ν` is a probability measure, and the distances to `x₀`
and `x₁` are `ν`-almost everywhere measurable, since both `W₂`-distances are finite. -/
theorem exists_notMem_dist_sq_add_dist_sq_le_of_wassersteinEDist_le
    (ν : Measure X) {s : Set X} (hs : ν s = 0) {x₀ x₁ : X} {R : ℝ}
    (h₀ : wassersteinEDist 2 (Measure.dirac x₀) ν ≤ ENNReal.ofReal R)
    (h₁ : wassersteinEDist 2 (Measure.dirac x₁) ν ≤ ENNReal.ofReal R) :
    ∃ z ∉ s, dist x₀ z ^ 2 + dist z x₁ ^ 2 ≤ 2 * R ^ 2 := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_right_of_wassersteinEDist_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₀)
  have hsec (x : X) (hx : wassersteinEDist 2 (Measure.dirac x) ν ≤ ENNReal.ofReal R) :
      AEStronglyMeasurable (fun y ↦ edist x y) ν :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eLpNorm_edist_le_wassersteinEDist_dirac_left 2 x ν).trans hx))
  -- So the second moment of `ν` about `x` is at most `R²`.
  have hbound (x : X) (hx : wassersteinEDist 2 (Measure.dirac x) ν ≤ ENNReal.ofReal R) :
      ∫⁻ z, ENNReal.ofReal (dist x z ^ 2) ∂ν ≤ ENNReal.ofReal (R ^ 2) := by
    have hmom : ∫⁻ z, ENNReal.ofReal (dist x z ^ 2) ∂ν =
        eLpNorm (fun y ↦ edist x y) 2 ν ^ 2 := by
      rw [eLpNorm_two_sq_eq_lintegral (hsec x hx)]
      simp only [eNorm_eq_self, edist_dist, ENNReal.ofReal_pow dist_nonneg]
    rw [hmom]
    refine (pow_le_pow_left (((eLpNorm_edist_le_wassersteinEDist_dirac_left 2 x ν).trans hx).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self R))) 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (abs_nonneg R), sq_abs]
  -- Some `z` outside the `ν`-null set `s` lies below the mean of the two moments.
  have hmeas (x : X) (hx : wassersteinEDist 2 (Measure.dirac x) ν ≤ ENNReal.ofReal R) :
      AEMeasurable (fun z ↦ ENNReal.ofReal (dist x z ^ 2)) ν := by
    have : AEMeasurable (fun z ↦ dist x z) ν := by
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        (hsec x hx).aemeasurable.ennreal_toReal
    fun_prop
  obtain ⟨z, hz, hle⟩ := exists_notMem_null_le_lintegral (μ := ν)
    (f := fun z ↦ ENNReal.ofReal (dist x₀ z ^ 2) + ENNReal.ofReal (dist x₁ z ^ 2))
    ((hmeas x₀ h₀).add (hmeas x₁ h₁)) hs
  refine ⟨z, hz, ?_⟩
  rw [lintegral_add_left' (hmeas x₀ h₀)] at hle
  have := hle.trans (add_le_add (hbound x₀ h₀) (hbound x₁ h₁))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  rw [dist_comm z x₁]
  linarith

end MetricMoment

section NormedMoment

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- For an integrable quadratic cost, the transport integral of the squared extended distance is
the real transport integral of the squared norm of the displacement. -/
theorem lintegral_edist_sq_eq_ofReal_integral {π : Measure (E × E)}
    (hπ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π) :
    ∫⁻ z, edist z.1 z.2 ^ 2 ∂π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
  rw [ofReal_integral_eq_lintegral_ofReal hπ (.of_forall fun z ↦ by positivity)]
  refine lintegral_congr fun z ↦ ?_
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- On a seminormed additive group, a finite measure with finite `p`-moment has the identity in
`L^p`: its distance from the basepoint `0` is the norm. -/
theorem HasFiniteMoment.memLp_id {ν : Measure E} [IsFiniteMeasure ν] (h : HasFiniteMoment p ν) :
    MemLp id p ν :=
  (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2
    (h.memLp (x := 0) measurable_edist_right.aestronglyMeasurable)

/-- On a seminormed additive group, a finite measure has finite `p`-moment exactly when the
identity is in `L^p`. -/
theorem hasFiniteMoment_iff_memLp_id {ν : Measure E} [IsFiniteMeasure ν] :
    HasFiniteMoment p ν ↔ MemLp id p ν :=
  ⟨HasFiniteMoment.memLp_id, fun h ↦ ⟨0, (memLp_congr_eNorm aestronglyMeasurable_id
    measurable_edist_right.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 h⟩⟩

/-- A function whose law under a finite measure has finite `q`-th moment lies in `Lq`. -/
theorem memLp_of_hasFiniteMoment_map {α : Type*} [MeasurableSpace α] {π : Measure α}
    [IsFiniteMeasure π] {f : α → E} (hf : AEMeasurable f π) (h : HasFiniteMoment q (π.map f)) :
    MemLp f q π :=
  h.memLp_id.comp_of_map hf

/-- The law of a function `f` under a probability measure is at finite `p`-Wasserstein distance from
a probability measure with finite `p`-moment exactly when `f` is in `L^p`. -/
theorem wassersteinEDist_map_ne_top_iff_memLp {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {f : α → E} {ν : Measure E} [IsProbabilityMeasure ν]
    (hf : AEMeasurable f P) (hν : HasFiniteMoment p ν) :
    wassersteinEDist p (P.map f) ν ≠ ∞ ↔ MemLp f p P := by
  rw [wassersteinEDist_comm measurable_edist,
    ← hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hν,
    hasFiniteMoment_iff_memLp_id, memLp_map_measure_iff aestronglyMeasurable_id hf,
    Function.id_comp]

end NormedMoment

section NormedSubMoment

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- The quadratic cost `‖x - y‖²` is integrable against a finite measure on `E × E` whose two
marginals have finite second moment. -/
theorem integrable_norm_sub_sq_of_hasFiniteMoment {π : Measure (E × E)} [IsFiniteMeasure π]
    (h₁ : HasFiniteMoment 2 π.fst) (h₂ : HasFiniteMoment 2 π.snd) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π := by
  rw [Measure.fst] at h₁
  rw [Measure.snd] at h₂
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 <|
    (memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable h₁).sub
      (memLp_of_hasFiniteMoment_map measurable_snd.aemeasurable h₂)

/-- The displacement `(x, y) ↦ y - x` belongs to `L^p` of a finite measure on `E × E`
whose two marginals have finite `p`-moment. -/
theorem memLp_sub_of_hasFiniteMoment {π : Measure (E × E)} [IsFiniteMeasure π]
    (h₁ : HasFiniteMoment p π.fst) (h₂ : HasFiniteMoment p π.snd) :
    MemLp (fun z : E × E ↦ z.2 - z.1) p π := by
  rw [Measure.fst] at h₁
  rw [Measure.snd] at h₂
  exact (memLp_of_hasFiniteMoment_map measurable_snd.aemeasurable h₂).sub
    (memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable h₁)

end NormedSubMoment

section Bridge

variable [EDist X]

/-- For a finite nonzero exponent, every coupling bounds the `p`-th power of the Wasserstein
distance by its transport integral of `edist ^ p`. -/
theorem wassersteinEDist_rpow_le_lintegral (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {μ ν : Measure X} {π : Measure (X × X)} (hπ : IsCoupling π μ ν) :
    wassersteinEDist p μ ν ^ p.toReal ≤ ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π := by
  rw [← eLpNorm_rpow_eq_lintegral hp0 hp hd.aemeasurable]
  exact ENNReal.rpow_le_rpow (wassersteinEDist_le hπ p) ENNReal.toReal_nonneg

/-- **The bridge to the primal Kantorovich problem.** For a finite nonzero exponent the `p`-th
power of the Wasserstein distance is the transport cost of the cost `edist ^ p`, so the two
infima — one of `L^p` seminorms, one of integrals — are the same optimisation problem. -/
theorem wassersteinEDist_rpow_eq_transportCost (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (μ ν : Measure X) :
    wassersteinEDist p μ ν ^ p.toReal
      = transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have key (π : Measure (X × X)) :=
    eLpNorm_rpow_eq_lintegral (μ := π) hp0 hp hd.aemeasurable
  refine le_antisymm (le_transportCost fun π hπ ↦ ?_) ?_
  · rw [← key π]
    exact ENNReal.rpow_le_rpow (wassersteinEDist_le hπ p) hr.le
  · have hle : transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ^ (1 / p.toReal)
        ≤ wassersteinEDist p μ ν := by
      refine le_wassersteinEDist fun π hπ ↦ ?_
      calc transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ^ (1 / p.toReal)
          ≤ (eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal) ^ (1 / p.toReal) := by
            refine ENNReal.rpow_le_rpow ?_ (by positivity)
            rw [key π]
            exact transportCost_le_lintegral hπ _
        _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    calc transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν
        = (transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ^ (1 / p.toReal))
            ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      _ ≤ wassersteinEDist p μ ν ^ p.toReal := ENNReal.rpow_le_rpow hle hr.le

/-- A coupling minimizes the `p`-power transport cost exactly when its `L^p` displacement realizes
the Wasserstein infimum. This connects Wasserstein minimizers to the existing optimal-coupling
API. -/
theorem isOptimalCoupling_edist_rpow_iff (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) π μ ν ↔
      IsCoupling π μ ν ∧
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = wassersteinEDist p μ ν := by
  have hr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  constructor
  · intro hπ
    refine ⟨hπ.toIsCoupling, ENNReal.rpow_left_injective hr ?_⟩
    have hpow : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ p.toReal =
        wassersteinEDist p μ ν ^ p.toReal := by
      rw [eLpNorm_rpow_eq_lintegral hp0 hp hd.aemeasurable, hπ.lintegral_eq,
        wassersteinEDist_rpow_eq_transportCost hd hp0 hp]
    exact hpow
  · rintro ⟨hπ, hval⟩
    refine ⟨hπ, ?_⟩
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp hd.aemeasurable, hval,
      wassersteinEDist_rpow_eq_transportCost hd hp0 hp]

/-- For a finite nonzero exponent, the transport integral of `edist ^ p` against an optimal
coupling for that cost is the `p`-th power of the Wasserstein distance. -/
theorem IsOptimalCoupling.lintegral_edist_rpow_eq (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) π μ ν) :
    ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π = wassersteinEDist p μ ν ^ p.toReal := by
  rw [hπ.lintegral_eq, wassersteinEDist_rpow_eq_transportCost hd hp0 hp]

/-- At finite Wasserstein distance and for a finite nonzero exponent, the ground distance lies in
`L^p` of an optimal coupling for the cost `edist ^ p`. -/
theorem IsOptimalCoupling.memLp_edist (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) π μ ν)
    (hfin : wassersteinEDist p μ ν ≠ ∞) :
    MemLp (fun z : X × X ↦ edist z.1 z.2) p π := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp0, ((isOptimalCoupling_edist_rpow_iff hd hp0 hp).1 hπ).2]
  exact hfin.lt_top

/-- The root form of `TauCeti.wassersteinEDist_rpow_eq_transportCost`: for a finite nonzero
exponent the Wasserstein distance is the `p`-th root of the transport cost of `edist ^ p`. -/
theorem wassersteinEDist_eq_transportCost_rpow (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (μ ν : Measure X) :
    wassersteinEDist p μ ν
      = transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ^ (1 / p.toReal) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← wassersteinEDist_rpow_eq_transportCost hd hp0 hp, ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- At the exponent `1` the Wasserstein distance is the transport cost of the ground distance
itself: the Kantorovich–Rubinstein problem is the primal problem for the cost `edist`. -/
theorem wassersteinEDist_one_eq_transportCost (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (μ ν : Measure X) :
    wassersteinEDist 1 μ ν = transportCost (fun z : X × X ↦ edist z.1 z.2) μ ν := by
  simpa using
    wassersteinEDist_eq_transportCost_rpow (X := X) hd one_ne_zero ENNReal.one_ne_top μ ν

end Bridge

section SecondMoment

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]

/-- Laws with finite second moment have finite transport cost for `‖x - y‖ ^ 2 / 2`: the cost is
at most `‖x - y‖ ^ 2`, whose transport cost is the square of their finite `2`-Wasserstein
distance. -/
theorem HasFiniteMoment.transportCost_norm_sub_sq_div_two_ne_top
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν) :
    transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (transportCost_mono (c' := fun z : E × E ↦ edist z.1 z.2 ^
    (2 : ℝ≥0∞).toReal) fun z => ?_)
  · rw [← wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ((hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).1 hν)
  · beta_reduce
    rw [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (half_le_self (by positivity))

/-- Probability measures carried almost everywhere by bounded sets have finite transport cost for
`‖x - y‖ ^ 2 / 2`. -/
theorem transportCost_norm_sub_sq_div_two_ne_top_of_ae_mem_of_isBounded
    {μ ν : Measure E} {X Y : Set E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXb : Bornology.IsBounded X) (hYb : Bornology.IsBounded Y)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hν : ∀ᵐ y ∂ν, y ∈ Y) :
    transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
  exact HasFiniteMoment.transportCost_norm_sub_sq_div_two_ne_top
    (hasFiniteMoment_of_ae_mem_of_isBounded 0 hXb hμ)
    (hasFiniteMoment_of_ae_mem_of_isBounded 0 hYb hν)

/-- Probability measures given by densities on bounded sets have finite transport cost for
`‖x - y‖ ^ 2 / 2`. Neither set need be measurable. -/
theorem transportCost_norm_sub_sq_div_two_ne_top_of_withDensity_isBounded
    {ρ₁ ρ₂ : Measure E} {X Y : Set E} {f g : E → ℝ≥0∞}
    (hXb : Bornology.IsBounded X) (hYb : Bornology.IsBounded Y)
    [IsProbabilityMeasure ((ρ₁.restrict X).withDensity f)]
    [IsProbabilityMeasure ((ρ₂.restrict Y).withDensity g)] :
    transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ₁.restrict X).withDensity f) ((ρ₂.restrict Y).withDensity g) ≠ ∞ :=
  have hae (ρ : Measure E) (S : Set E) (h : E → ℝ≥0∞) :
      ∀ᵐ z ∂(ρ.restrict S).withDensity h, z ∈ closure S :=
    (withDensity_absolutelyContinuous (ρ.restrict S) h).ae_le
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_mem isClosed_closure.measurableSet))
  transportCost_norm_sub_sq_div_two_ne_top_of_ae_mem_of_isBounded
    hXb.closure hYb.closure (hae ρ₁ X f) (hae ρ₂ Y g)

end SecondMoment

section NormedOptimal

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} {π : Measure (E × E)}

/-- For a finite nonzero exponent, the `p`-th moment of the displacement `(x, y) ↦ y - x` under an
optimal coupling for the cost `‖x - y‖ ^ p` is the `p`-th power of the Wasserstein distance. -/
theorem IsOptimalCoupling.lintegral_enorm_sub_rpow_eq (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hπ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) π μ ν) :
    ∫⁻ z, ‖z.2 - z.1‖ₑ ^ p.toReal ∂π = wassersteinEDist p μ ν ^ p.toReal := by
  rw [← hπ.lintegral_edist_rpow_eq measurable_edist hp0 hp]
  simp only [eDist_eq_eNorm_sub, eNorm_sub_rev]

/-- At finite Wasserstein distance and for a finite nonzero exponent, the displacement
`(x, y) ↦ y - x` lies in `L^p` of an optimal coupling for the cost `‖x - y‖ ^ p`. -/
theorem IsOptimalCoupling.memLp_sub (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hπ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) π μ ν)
    (hfin : wassersteinEDist p μ ν ≠ ∞) :
    MemLp (fun z : E × E ↦ z.2 - z.1) p π :=
  (memLp_congr_eNorm (by fun_prop) measurable_edist.aestronglyMeasurable
    (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub, eNorm_sub_rev])).2
    (hπ.memLp_edist measurable_edist hp0 hp hfin)

end NormedOptimal

section InfiniteMoment

variable [PseudoMetricSpace X]

/-- Without a finite `p`-moment on the target, the transport cost of `edist ^ p` from a law of
finite `p`-moment is infinite, for `0 < p < ∞`. -/
theorem transportCost_edist_rpow_eq_top_of_not_hasFiniteMoment
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment p μ) (hν : ¬HasFiniteMoment p ν) :
    transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν = ∞ := by
  have hW : wassersteinEDist p μ ν = ∞ := by
    by_contra h
    exact hν ((hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hμ).2 h)
  rw [← wassersteinEDist_rpow_eq_transportCost hd hp0 hp, hW,
    ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp)]

end InfiniteMoment

section Polish

variable {X : Type u} [PseudoEMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Attainment at a finite exponent.** On a Polish space with a compatible extended pseudometric
and for a finite exponent, the infimum between two finite measures that admit a coupling is a
minimum. The chosen extended pseudometric need not be complete. The statement for every exponent is
`TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist`. -/
theorem exists_isCoupling_eLpNorm_eq_wassersteinEDist_of_ne_top (hp : p ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] (hcoup : ∃ π, IsCoupling π μ ν) :
    ∃ π, IsCoupling π μ ν ∧
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = wassersteinEDist p μ ν := by
  rcases eq_or_ne p 0 with rfl | hp0
  · -- At the exponent `0` every coupling has displacement `0`.
    rw [wassersteinEDist_exponent_zero measurable_edist hcoup]
    exact hcoup.imp fun _ hπ ↦ ⟨hπ, eLpNorm_exponent_zero measurable_edist.aestronglyMeasurable⟩
  obtain ⟨π₀, hπ₀⟩ := hcoup
  let _ : IsFiniteMeasure ν := ⟨by
    rw [← hπ₀.measure_univ_eq]
    exact measure_lt_top μ univ⟩
  by_cases hμ : μ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp <| by
      rw [← hπ₀.measure_univ_eq, hμ]
      simp
    subst μ
    subst ν
    exact ⟨0, ⟨Measure.fst_zero, Measure.snd_zero⟩, by
      rw [eLpNorm_measure_zero, wassersteinEDist_self]⟩
  have hν : ν ≠ 0 := fun hν ↦ hμ <| Measure.measure_univ_eq_zero.mp <| by
    rw [hπ₀.measure_univ_eq, hν]
    simp
  let m := μ univ
  have hm0 : m ≠ 0 := by simp [m, Measure.measure_univ_eq_zero, hμ]
  have hmtop : m ≠ ∞ := by simp [m]
  let μ' := m⁻¹ • μ
  let ν' := m⁻¹ • ν
  let _ : NeZero μ := ⟨hμ⟩
  have hμ'eq : μ' = (μ univ)⁻¹ • μ := rfl
  have hν'eq : ν' = (ν univ)⁻¹ • ν := by
    simp only [ν', m, hπ₀.measure_univ_eq]
  let _ : IsProbabilityMeasure μ' := hμ'eq ▸ inferInstance
  let _ : NeZero ν := ⟨hν⟩
  let _ : IsProbabilityMeasure ν' := hν'eq ▸ inferInstance
  have hμeq : m • μ' = μ := by
    simp [μ', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
  have hνeq : m • ν' = ν := by
    simp [ν', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
  -- Normalise the marginals, optimise the resulting probability problem, and rescale its plan.
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling_edist_rpow μ' ν' p.toReal
  obtain ⟨hπc, hval⟩ := (isOptimalCoupling_edist_rpow_iff measurable_edist hp0 hp).1 hπ
  have hscaled : IsCoupling (m • π) μ ν := hμeq ▸ hνeq ▸ hπc.smul m
  refine ⟨m • π, hscaled, ?_⟩
  rw [eLpNorm_smul_measure_of_ne_zero hm0, smul_eq_mul, hval, ← hμeq, ← hνeq,
    wassersteinEDist_smul hm0 hmtop]

/-- **Separation of measures.** On a Polish space with a compatible extended pseudometric and for
a finite nonzero exponent, the Wasserstein distance between finite measures vanishes exactly when
they are equal. Polishness ensures that zero ground distance separates points. -/
theorem wassersteinEDist_eq_zero_iff (hp0 : p ≠ 0) (hp : p ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] :
    wassersteinEDist p μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ wassersteinEDist_self p μ⟩
  obtain ⟨π₀, hπ₀⟩ :=
    exists_isCoupling_of_wassersteinEDist_ne_top (h.trans_ne ENNReal.zero_ne_top)
  obtain ⟨π, hπ, hval⟩ :=
    exists_isCoupling_eLpNorm_eq_wassersteinEDist_of_ne_top hp μ ν ⟨π₀, hπ₀⟩
  have hzero : (fun z : X × X ↦ edist z.1 z.2) =ᵐ[π] 0 :=
    (eLpNorm_eq_zero_iff hp0).1 (hval.trans h)
  have hdiag : (Prod.fst : X × X → X) =ᵐ[π] Prod.snd := by
    filter_upwards [hzero] with z hz using (EMetric.inseparable_iff.2 hz).eq
  rw [← hπ.fst_eq, ← hπ.snd_eq, Measure.fst, Measure.snd, Measure.map_congr hdiag]

/-- **Separation at the infinite exponent.** On a Polish space with a compatible extended
pseudometric, the infinite-exponent Wasserstein distance between finite measures vanishes exactly
when they are equal. Only the first measure is assumed finite: finite distance supplies a coupling,
so the second has the same finite mass. -/
theorem wassersteinEDist_top_eq_zero_iff (μ ν : Measure X) [IsFiniteMeasure μ] :
    wassersteinEDist ∞ μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ wassersteinEDist_self ∞ μ⟩
  obtain ⟨π₀, hπ₀⟩ :=
    exists_isCoupling_of_wassersteinEDist_ne_top (h.trans_ne ENNReal.zero_ne_top)
  let _ : IsFiniteMeasure ν := ⟨by
    rw [← hπ₀.measure_univ_eq]
    exact measure_lt_top μ univ⟩
  by_cases hμ : μ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp <| by
      rw [← hπ₀.measure_univ_eq, hμ]
      simp
    exact hμ.trans hν.symm
  have hν : ν ≠ 0 := fun hν ↦ hμ <| Measure.measure_univ_eq_zero.mp <| by
    rw [hπ₀.measure_univ_eq, hν]
    simp
  let m := μ univ
  have hm₀ : m ≠ 0 := by simp [m, Measure.measure_univ_eq_zero, hμ]
  have hm_top : m ≠ ∞ := by simp [m]
  have hminv₀ : m⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hm_top
  have hminv_top : m⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hm₀
  let μ' := m⁻¹ • μ
  let ν' := m⁻¹ • ν
  let _ : NeZero μ := ⟨hμ⟩
  have hμ'eq : μ' = (μ univ)⁻¹ • μ := rfl
  have hν'eq : ν' = (ν univ)⁻¹ • ν := by
    simp only [ν', m, hπ₀.measure_univ_eq]
  let _ : IsProbabilityMeasure μ' := hμ'eq ▸ inferInstance
  let _ : NeZero ν := ⟨hν⟩
  let _ : IsProbabilityMeasure ν' := hν'eq ▸ inferInstance
  have htop : wassersteinEDist ∞ μ' ν' = 0 := by
    calc
      wassersteinEDist ∞ μ' ν' =
          m⁻¹ ^ (1 / (∞ : ℝ≥0∞)).toReal * wassersteinEDist ∞ μ ν := by
        simpa only [μ', ν'] using
          wassersteinEDist_smul (p := ∞) (a := m⁻¹) hminv₀ hminv_top
      _ = 0 := by rw [h, mul_zero]
  have hone : wassersteinEDist 1 μ' ν' = 0 := nonpos_iff_eq_zero.mp <|
    (wassersteinEDist_mono_exponent le_top μ' ν').trans_eq htop
  have heq : μ' = ν' :=
    (wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top μ' ν').1 hone
  calc
    μ = m • μ' := by
      simp [μ', smul_smul, ENNReal.mul_inv_cancel hm₀ hm_top]
    _ = m • ν' := congrArg (m • ·) heq
    _ = ν := by
      simp [ν', smul_smul, ENNReal.mul_inv_cancel hm₀ hm_top]

/-- **Separation of measures, uniformly in the exponent.** On a Polish space with a compatible
extended pseudometric, two finite measures at zero `p`-Wasserstein distance are equal, for every
nonzero exponent. This packages `TauCeti.wassersteinEDist_eq_zero_iff` together with its endpoint
`TauCeti.wassersteinEDist_top_eq_zero_iff`, so that consumers need not repeat the case split on
`p = ∞`. -/
theorem eq_of_wassersteinEDist_eq_zero (hp : p ≠ 0) (μ ν : Measure X) [IsFiniteMeasure μ]
    (h : wassersteinEDist p μ ν = 0) : μ = ν := by
  by_cases hp' : p = ∞
  · subst hp'
    exact (wassersteinEDist_top_eq_zero_iff _ _).1 h
  · exact (wassersteinEDist_eq_zero_iff hp hp' _ _).1 h

end Polish

end TauCeti
