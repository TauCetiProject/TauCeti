/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Algebra.Group.Pointwise.Set.Finite
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Convolution of measures on a countable group or monoid

On a countable group `G` with measurable singletons a measure is determined by its masses at
points, and every measure is s-finite. The convolution `μ ∗ₘ ν`, the image of `μ ⊗ ν` under
multiplication, then has the familiar discrete formula

`(μ ∗ₘ ν) {g} = ∑' x, μ {x} * ν {x⁻¹ * g}`

(`MeasureTheory.Measure.mconv_apply_singleton`), with the finite-sum form for the real masses of
finite measures on a finite group (`MeasureTheory.Measure.measureReal_mconv_singleton`). On a
countable monoid, `(μ ∗ₘ ν) {g}` is the sum of `μ {x} * ν {y}` over the factorizations `g = x * y`
when there are finitely many (`MeasureTheory.Measure.mconv_apply_singleton_eq_sum`). On a finite
group the walk with uniform steps gives mass `1 / |G|` to every point at every positive time
(`MeasureTheory.Measure.measureReal_mconvolutionPower_uniformOn_univ_singleton`).

As a consequence, masses constant on conjugacy classes are preserved by convolution
(`MeasureTheory.Measure.mconv_apply_singleton_conj`) and hence by convolution powers
(`MeasureTheory.Measure.mconvolutionPower_apply_singleton_conj`). Such measures are the central
elements of the convolution algebra; the law of a random walk on a finite group driven by a measure
constant on conjugacy classes is analysed through the characters of the group for this reason.

On a countable monoid, commutative or not, integrals against the `n`-th convolution power of `μ` are
sums over the words of length `n` (`MeasureTheory.Measure.lintegral_mconvolutionPower_eq_tsum`). In
particular its mass at `a` is the sum of the weights `∏ i, μ {x i}` over the words `x` whose ordered
product `x 0 * ⋯ * x (n - 1)` is `a` (`MeasureTheory.Measure.mconvolutionPower_apply_singleton`).
The measure `μ` may be infinite. The ordered product is written `(List.ofFn x).prod`; in a
commutative monoid it is `∏ i, x i` by `List.prod_ofFn`.

On such a monoid `μ ∗ₘ ν` charges `g` exactly when `g` is the product of a point charged by `μ` and
a point charged by `ν` (`MeasureTheory.Measure.mconv_apply_singleton_ne_zero_iff`), and the `n`-th
convolution power of `μ` charges `g` exactly when `g` lies in the `n`-th pointwise power of the set
of points charged by `μ` (`MeasureTheory.Measure.mconvolutionPower_apply_singleton_ne_zero_iff`):
the random walk driven by `μ` reaches `g` from `1` in `n` steps exactly when `g` is a word of length
`n` in these points. Hence if a finite measure `μ` charges only finitely many points, so do its
convolution powers, and every function is integrable against them
(`MeasureTheory.Measure.integrable_mconvolutionPower_of_finite`).

## References

* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: the convolution of
  probabilities on p. 266 and central measures on p. 325.

## Attribution

The names, statements and file path of `mconv_apply_singleton` and `measureReal_mconv_singleton`
follow the countable-group convolution formulas of the unmerged Tau Ceti pull request
https://github.com/TauCetiProject/TauCeti/pull/49467 (feat: add finite-group random walks and
convergence to the uniform law) by chrisflav. The proof of `measureReal_mconv_singleton` is adapted
from it; the proof of `mconv_apply_singleton` and the conjugation-invariance results were written
independently.
-/

public section

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

section Monoid

variable {α : Type*} [Monoid α] [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

open DiscreteConvolution in
/-- The mass function of a convolution of σ-finite measures is the discrete convolution of
their mass functions, with the pairs of factors taken in order. -/
@[to_additive measureReal_conv_singleton_eq_addRingConvolution
  /-- The mass function of an additive convolution of σ-finite measures is the discrete
  additive convolution of their mass functions, with the summands taken in order. -/]
theorem measureReal_mconv_singleton_eq_ringConvolution (μ ν : Measure α)
    [SigmaFinite μ] [SigmaFinite ν] (x : α) :
    (μ ∗ₘ ν).real {x} = ((fun a ↦ μ.real {a}) ⋆ᵣ (fun b ↦ ν.real {b})) x := by
  have hf : (fun ab : α × α ↦ ab.1 * ab.2) ⁻¹' {x} = mulFiber x := by
    ext
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_mulFiber]
  have hsum : (μ.prod ν) (mulFiber x) = ∑' ab : mulFiber x, (μ.prod ν) {ab.val} := by
    simpa using (tsum_measure_preimage_singleton (μ := μ.prod ν) (f := id)
      (Set.to_countable (mulFiber x)) fun y _ ↦ measurableSet_singleton y).symm
  rw [measureReal_def, mconv, map_apply (by fun_prop) (measurableSet_singleton _), hf, hsum,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_singleton_lt_top.ne), ringConvolution_apply]
  refine tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, prod_prod, ENNReal.toReal_mul, measureReal_def,
    measureReal_def]

/-- On a countable monoid with measurable singletons, if `g` has finitely many factorizations
`g = x * y`, the mass of `μ ∗ₘ ν` at `g` is the sum of `μ {x} * ν {y}` over them. -/
@[to_additive /-- On a countable additive monoid with measurable singletons, if `g` has finitely
many decompositions `g = x + y`, the mass of `μ ∗ ν` at `g` is the sum of `μ {x} * ν {y}` over
them. -/]
theorem mconv_apply_singleton_eq_sum (μ ν : Measure α) {g : α} {s : Finset (α × α)}
    (hs : ∀ p, p ∈ s ↔ p.1 * p.2 = g) :
    (μ ∗ₘ ν) {g} = ∑ p ∈ s, μ {p.1} * ν {p.2} := by
  have hset : (fun p : α × α ↦ p.1 * p.2) ⁻¹' {g} = s := by
    ext p
    simp [hs]
  rw [mconv, map_apply (by fun_prop) (measurableSet_singleton g), hset, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [← prod_prod, Set.singleton_prod_singleton]

/-- On a countable monoid with measurable singletons, the integral of `f` against the `n`-th
convolution power of `μ` is the sum over the words `x` of length `n` of the value of `f` at the
ordered product of `x`, weighted by `∏ i, μ {x i}`. -/
@[to_additive lintegral_convolutionPower_eq_tsum /-- On a countable additive monoid with measurable
singletons, the integral of `f` against the `n`-th convolution power of `μ` is the sum over the
words `x` of length `n` of the value of `f` at the ordered sum of `x`, weighted by
`∏ i, μ {x i}`. -/]
theorem lintegral_mconvolutionPower_eq_tsum (μ : Measure α) (n : ℕ) (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂μ.mconvolutionPower n =
      ∑' x : Fin n → α, f (List.ofFn x).prod * ∏ i, μ {x i} := by
  induction n generalizing f with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [mconvolutionPower_succ, lintegral_mconv (measurable_of_countable f), ih,
      ← (Fin.snocEquiv fun _ ↦ α).tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun x ↦ ?_
    rw [lintegral_countable', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y ↦ ?_
    rw [List.ofFn_succ', Fin.prod_univ_castSucc]
    simp [mul_assoc, mul_comm (μ {y})]

/-- On a countable monoid with measurable singletons, the mass of the `n`-th convolution power of
`μ` at `a` is the sum of the weights `∏ i, μ {x i}` over the words `x` of length `n` with ordered
product `a`. -/
@[to_additive convolutionPower_apply_singleton /-- On a countable additive monoid with measurable
singletons, the mass of the `n`-th convolution power of `μ` at `a` is the sum of the weights
`∏ i, μ {x i}` over the words `x` of length `n` with ordered sum `a`. -/]
theorem mconvolutionPower_apply_singleton (μ : Measure α) (n : ℕ) (a : α) :
    μ.mconvolutionPower n {a} =
      ∑' x : {x : Fin n → α // (List.ofFn x).prod = a}, ∏ i, μ {x.val i} := by
  rw [← lintegral_indicator_one (measurableSet_singleton a), lintegral_mconvolutionPower_eq_tsum]
  refine Eq.trans (tsum_congr fun x ↦ ?_)
    (tsum_subtype {x : Fin n → α | (List.ofFn x).prod = a} fun x ↦ ∏ i, μ {x i}).symm
  by_cases hx : (List.ofFn x).prod = a <;> simp [hx]

/-- On a countable monoid, `μ ∗ₘ ν` charges `g` exactly when `g` is the product of a point charged
by `μ` and a point charged by `ν`. -/
@[to_additive /-- On a countable additive monoid, `μ ∗ ν` charges `g` exactly when `g` is the sum
of a point charged by `μ` and a point charged by `ν`. -/]
theorem mconv_apply_singleton_ne_zero_iff (μ ν : Measure α) (g : α) :
    (μ ∗ₘ ν) {g} ≠ 0 ↔ g ∈ {x | μ {x} ≠ 0} * {x | ν {x} ≠ 0} := by
  -- For the discrete topology, the supports are the sets of charged points, so this is the
  -- support formula for convolutions.
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  have h := support_mconv (μ := μ) (ν := ν) support_mem_ae support_mem_ae
  rw [closure_discrete, support_eq_setOf_singleton_ne_zero, support_eq_setOf_singleton_ne_zero,
    support_eq_setOf_singleton_ne_zero] at h
  exact Set.ext_iff.1 h g

/-- On a countable monoid, the `n`-th convolution power of `μ` charges `g` exactly when `g` is a
product of `n` points charged by `μ`. -/
@[to_additive convolutionPower_apply_singleton_ne_zero_iff /-- On a countable additive monoid, the
`n`-th convolution power of `μ` charges `g` exactly when `g` is a sum of `n` points charged by
`μ`. -/]
theorem mconvolutionPower_apply_singleton_ne_zero_iff (μ : Measure α) (n : ℕ) (g : α) :
    μ.mconvolutionPower n {g} ≠ 0 ↔ g ∈ {x | μ {x} ≠ 0} ^ n := by
  induction n generalizing g with
  | zero =>
    rcases eq_or_ne g 1 with rfl | hg
    · simp
    · simp [hg, hg.symm]
  | succ n ih =>
    have hset : {x | μ.mconvolutionPower n {x} ≠ 0} = {x | μ {x} ≠ 0} ^ n := Set.ext ih
    rw [mconvolutionPower_succ, mconv_apply_singleton_ne_zero_iff, pow_succ, hset]

/-- On a countable monoid, if a finite measure `μ` charges only finitely many points, then every
function into a seminormed group is integrable against each convolution power of `μ`. -/
@[to_additive integrable_convolutionPower_of_finite /-- On a countable additive monoid, if a finite
measure `μ` charges only finitely many points, then every function into a seminormed group is
integrable against each convolution power of `μ`. -/]
theorem integrable_mconvolutionPower_of_finite {E : Type*} [SeminormedAddGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] (hμ : {x | μ {x} ≠ 0}.Finite) (n : ℕ) (f : α → E) :
    Integrable f (μ.mconvolutionPower n) := by
  have hmem : ∀ᵐ x ∂μ.mconvolutionPower n, x ∈ {x | μ {x} ≠ 0} ^ n :=
    ae_iff_of_countable.2 fun x ↦ (mconvolutionPower_apply_singleton_ne_zero_iff μ n x).1
  rw [← restrict_eq_self_of_ae_mem hmem, ← IntegrableOn, ← Set.biUnion_of_singleton (_ ^ n),
    integrableOn_finite_biUnion (hμ.pow n)]
  exact fun _ _ ↦ integrableOn_singleton

end Monoid

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

/-- On a countable group with measurable singletons, the mass of `{g}` under `μ ∗ₘ ν` is
`∑' x, μ {x} * ν {x⁻¹ * g}`. -/
@[to_additive /-- On a countable additive group with measurable singletons, the mass of `{g}` under
`μ ∗ ν` is `∑' x, μ {x} * ν {-x + g}`. -/]
theorem mconv_apply_singleton (μ ν : Measure G) (g : G) :
    (μ ∗ₘ ν) {g} = ∑' x, μ {x} * ν {x⁻¹ * g} := by
  rw [mconv, map_apply (by fun_prop) (measurableSet_singleton g),
    prod_apply (measurable_mul (measurableSet_singleton g)), lintegral_countable']
  refine tsum_congr fun x => ?_
  rw [mul_comm]
  congr 2
  ext y
  simp [eq_inv_mul_iff_mul_eq]

/-- If the masses of `μ` and `ν` at points are constant on conjugacy classes, so are those of
`μ ∗ₘ ν`. -/
@[to_additive /-- If the masses of `μ` and `ν` at points are invariant under conjugation
`g ↦ h + g + -h`, so are those of `μ ∗ ν`. -/]
theorem mconv_apply_singleton_conj {μ ν : Measure G} (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g})
    (hν : ∀ g h, ν {h * g * h⁻¹} = ν {g}) (g h : G) :
    (μ ∗ₘ ν) {h * g * h⁻¹} = (μ ∗ₘ ν) {g} := by
  rw [mconv_apply_singleton, mconv_apply_singleton, ← (MulAut.conj h).toEquiv.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hμ]
  rw [← hν (x⁻¹ * g) h]
  congr 3
  group

/-- If the masses of `μ` at points are constant on conjugacy classes, so are those of every
convolution power of `μ`. -/
@[to_additive convolutionPower_apply_singleton_addConj /-- If the masses of `μ` at points are
invariant under conjugation `g ↦ h + g + -h`, so are those of every convolution power of `μ`. -/]
theorem mconvolutionPower_apply_singleton_conj {μ : Measure G}
    (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g}) (n : ℕ) (g h : G) :
    μ.mconvolutionPower n {h * g * h⁻¹} = μ.mconvolutionPower n {g} := by
  induction n generalizing g h with
  | zero =>
    classical
    simp only [mconvolutionPower_zero, dirac_apply, Set.indicator_apply, Set.mem_singleton_iff,
      eq_comm (a := (1 : G)), conj_eq_one_iff]
  | succ n ih => rw [mconvolutionPower_succ, mconv_apply_singleton_conj ih hμ g h]

variable [Fintype G]

/-- On a finite group with measurable singletons, the real mass of `{g}` under the convolution of
two finite measures is `∑_x μ(x) ν(x⁻¹ g)`. -/
@[to_additive /-- On a finite additive group with measurable singletons, the real mass of `{g}`
under the convolution of two finite measures is `∑_x μ(x) ν(-x + g)`. -/]
theorem measureReal_mconv_singleton (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : G) : (μ ∗ₘ ν).real {g} = ∑ x, μ.real {x} * ν.real {x⁻¹ * g} := by
  rw [measureReal_def, mconv_apply_singleton, tsum_fintype,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [measureReal_def]

/-- On a finite group, the walk with uniform steps gives mass `1 / |G|` to every point at every
positive time. -/
@[to_additive measureReal_convolutionPower_uniformOn_univ_singleton
  /-- On a finite additive group, the walk with uniform steps gives mass `1 / |G|` to every point at
  every positive time. -/]
theorem measureReal_mconvolutionPower_uniformOn_univ_singleton {n : ℕ} (hn : n ≠ 0) (g : G) :
    ((ProbabilityTheory.uniformOn (Set.univ : Set G)).mconvolutionPower n).real {g} =
      (Fintype.card G : ℝ)⁻¹ := by
  rw [mconvolutionPower_eq_self_of_isMulLeftInvariant _ hn, measureReal_def,
    ProbabilityTheory.uniformOn_univ]
  simp

end Group

end MeasureTheory.Measure
