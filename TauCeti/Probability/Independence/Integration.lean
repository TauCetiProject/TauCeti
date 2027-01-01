/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Order.Partition.Finpartition
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Algebra.BigOperators.Finset.ProductWeight
import TauCeti.Algebra.Notation.Indicator
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Data.Finset.Card
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.MeasureTheory.Measure.Prod.NullMeasurable

/-!
# Integrability and expectations of products and quadratic forms under independence

A finite product of independent integrable variables is integrable
(`ProbabilityTheory.iIndepFun.integrable_fun_prod`), and a finite product of independent variables
in `Lᵖ` is in `Lᵖ` (`ProbabilityTheory.iIndepFun.memLp_finsetProd`). Products of functions of
members of an independent family that read disjoint sets of members are independent
(`ProbabilityTheory.iIndepFun.indepFun_fun_prod_comp_of_disjoint`), so such a product has
expectation zero as soon as one member is read exactly once, through a factor of mean zero
(`ProbabilityTheory.iIndepFun.integral_fun_prod_comp_eq_zero`). This is the vanishing of
singleton edges in the moment method for random matrices.
The product of independent square-integrable variables in a normed ring whose open sets
are measurable is square integrable (`ProbabilityTheory.IndepFun.memLp_two_mul`).
Under any measure, a variable in `Lᵖ` with `1 ≤ p < ∞` that is independent of some other variable is
integrable (`ProbabilityTheory.IndepFun.integrable_of_memLp`).
Conversely for sums: under a finite measure, if `Y` and `Z` are independent and a.e.
strongly measurable and `Y + Z` is in `Lᵖ` for some `p ∈ [0, ∞]` (essentially bounded for
`p = ∞`), then `Y` is in `Lᵖ` (`ProbabilityTheory.IndepFun.memLp_left_of_memLp_add`).
Thus an independent sum belongs to `Lᵖ` exactly when both summands do
(`ProbabilityTheory.IndepFun.memLp_add_iff`). More generally, a finite sum of independent, a.e.
strongly measurable random vectors is in `Lᵖ` if and only if every summand is
(`ProbabilityTheory.iIndepFun.memLp_sum_iff`); no symmetry, separability or completeness is
needed, and every exponent is allowed. Independence is essential: a random vector and its negative
always sum to zero. For independent real variables under any measure, if `exp (b (Y + Z)²)` is
integrable then so is `exp (c Y²)` for every `c < b`
(`ProbabilityTheory.IndepFun.integrable_exp_mul_sq_left_of_add`).
A variable of mean zero is uncorrelated with every function of an independent variable
(`ProbabilityTheory.IndepFun.integral_mul_comp_eq_zero`).
For a measurable function that sends addition to multiplication, its expectation at `U`
factors when `U - V` and `V` are independent and its value at `V` is a.e. strongly measurable
(`ProbabilityTheory.IndepFun.integral_comp_eq_integral_comp_sub_mul`).
For a finite family `W : ι → Ω → 𝕜` with `RCLike 𝕜`, integrable squared norms,
and integrable, vanishing mixed second moments
(or pairwise independent mean-zero square-integrable coordinates), and `A : Matrix ι ι 𝕜`,
`star W ⬝ᵥ A *ᵥ W` is integrable with expectation `∑ i, A i i * E[‖W i‖ ^ 2]`
(`TauCeti.integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_integral_eq_zero` and
`TauCeti.integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_indepFun`).
In particular, pairwise independent centered coordinates of second absolute moment one are
self-biorthogonal: integrating one against the conjugate of another gives the Kronecker delta
(`TauCeti.integral_mul_star_eq_ite_of_pairwise_indepFun`). Sign-symmetric unit scalars, over
the real or complex field, are such coordinates
(`TauCeti.integral_mul_star_eq_ite_of_identDistrib_neg`); being bounded, they serve as their
own tests at every conjugate exponent pair (Hytönen–van Neerven–Veraar–Weis, *Analysis in
Banach Spaces II*, Proposition 6.3.4 and Remark 6.3.6).
The integral of a measurable function of two independent variables is the iterated integral
against their laws (`ProbabilityTheory.IndepFun.lintegral_comp_prodMk_eq_lintegral_lintegral`).
If the sections of an event of two independent variables have probability at most `b`, restricting
to this event multiplies the integral of a nonnegative function of the first variable by at most `b`
(`ProbabilityTheory.IndepFun.setLIntegral_comp_le_mul_lintegral`).
The probability of an event of two independent variables is the mean, over the first variable, of
the probability of its section (`ProbabilityTheory.IndepFun.measureReal_preimage_eq_integral`).
Independent sections also transfer probability bounds to an independent random parameter
(`ProbabilityTheory.IndepFun.measureReal_preimage_le`).
If a parameter has two values and is independent of `Y`, the expectation of a function of the
parameter and of `Y` is the mixture of the expectations at the two values
(`ProbabilityTheory.IndepFun.integral_comp_eq_add_of_ae_eq_or_eq`).

For an independent family `Y`, the expectation of a finite product of functions of members of
`Y`, several factors possibly reading the same member, is the product over the members of the
expectations of the products of the factors reading them
(`ProbabilityTheory.iIndepFun.integral_fun_prod_comp_fiberwise`). This is the factorization
used to evaluate expected products of entries of random matrices along trace words. When every
member read is read at least twice, with moments controlled by the number of readings, the
expected product is bounded accordingly
(`ProbabilityTheory.iIndepFun.norm_integral_fun_prod_comp_le_of_no_singleton_fiber`).

For finitely many independent integrable real or complex variables `X i`, the mean of
`∏_{i ∈ s} X i · ∏_{i ∉ s} (1 - X i)` is the same expression in the means
(`ProbabilityTheory.iIndepFun.integral_prod_mul_prod_compl`). Hence, for variables with values in
`[0, 1]` and a function `φ` that is convex on the cube, the mean of the positive part of `φ(X)` is
at most its mean for independent Bernoulli variables with the same means
(`ProbabilityTheory.iIndepFun.lintegral_ofReal_comp_le_sum_indicator_one`; A. Maurer, *A note on
the PAC Bayesian theorem*, arXiv:cs/0411099 (2004), Lemma 3, p. 4). For variables with values in
`{0, 1}` and any function `φ` with values in `ℝ≥0∞`, the mean of `φ(X)` is the sum of the values of
`φ` at the vertices of the cube, with the product weights at the means
(`ProbabilityTheory.iIndepFun.lintegral_comp_eq_sum_indicator_one`).

For sub-σ-algebras `m₁` and `m₂` of the ambient σ-algebra that are independent under `μ`, the
integral over an event `A` of `m₁` of a function `f` that is almost everywhere strongly
`m₂`-measurable factorises as `μ.real A • ∫ f`
(`ProbabilityTheory.Indep.setIntegral_eq_smul_of_aestronglyMeasurable`), the form of Mathlib's
`ProbabilityTheory.Indep.setIntegral_eq_smul` for a function known to `m₂` rather than a
composition with a random variable. Consequently, if `m ≤ m₁`, two integrable functions known to
`m₁` with the same integrals over the events of `m` have the same integrals over the events of
`m ⊔ m₂` (`ProbabilityTheory.Indep.setIntegral_eq_of_measurableSet_sup`). Neither statement needs
a finite measure; in fact, when `μ` has infinite total mass, every integrable function known to
`m₁` vanishes almost everywhere (`ProbabilityTheory.Indep.ae_eq_zero_of_measure_univ_eq_top`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

/-- A product over a finite subset of an independent family of integrable variables is
integrable. The index type need not be finite. -/
theorem integrable_finsetProd {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedCommRing E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {X : ι → Ω → E}
    (h : iIndepFun X P) (s : Finset ι) (hX : ∀ i ∈ s, Integrable (X i) P) :
    Integrable (fun ω ↦ ∏ i ∈ s, X i ω) P := by
  classical
  have := h.isProbabilityMeasure
  let Y (i : ι) (ω : Ω) := ‖X i ω‖
  have hY : iIndepFun Y P := h.comp (fun _ ↦ norm) (fun _ ↦ continuous_norm.measurable)
  have hm (i : s) : AEMeasurable (Y i) P := (hX i i.property).norm.aemeasurable
  have hint : Integrable (fun x : s → ℝ ↦ ∏ i, x i)
      (Measure.pi fun i : s ↦ P.map (Y i)) :=
    Integrable.fintype_prod fun (i : s) ↦
      (integrable_map_measure
        (hX i i.property).norm.aestronglyMeasurable.aestronglyMeasurable_id_map
        (hm i)).2 (hX i i.property).norm
  rw [← (hY.restrict s).map_fun_eq_pi_map hm] at hint
  have hp := hint.comp_aemeasurable (aemeasurable_pi_iff.2 hm)
  have hprod : Integrable (fun ω ↦ ∏ i ∈ s, Y i ω) P :=
    hp.congr (.of_forall fun ω ↦ Finset.prod_coe_sort s (fun i ↦ Y i ω))
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa only [Finset.prod_empty] using integrable_const (1 : E)
  · exact hprod.mono' (s.aestronglyMeasurable_fun_prod fun i hi ↦ (hX i hi).aestronglyMeasurable)
      (.of_forall fun ω ↦ s.norm_prod_le' hs (fun i ↦ X i ω))

/-- A product over a finite set of indices of members of an independent family in `Lᵖ` is in
`Lᵖ`. -/
theorem memLp_finsetProd {Ω κ R : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedCommRing R]
    [MeasurableSpace R] [OpensMeasurableSpace R] {z : κ → Ω → R} (hi : iIndepFun z μ)
    (s : Finset κ) {p : ℝ≥0∞} (hz : ∀ q ∈ s, MemLp (z q) p μ) :
    MemLp (fun ω ↦ ∏ q ∈ s, z q ω) p μ := by
  have := hi.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa only [Finset.prod_empty] using memLp_const (1 : R)
  have hm : AEStronglyMeasurable (fun ω ↦ ∏ q ∈ s, z q ω) μ :=
    s.aestronglyMeasurable_fun_prod fun q hq ↦ (hz q hq).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.2 ⟨hm, measure_lt_top _ _⟩
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa using MemLp.fun_prod (p := fun _ ↦ ∞) hz
  -- The `p`-th powers of the norms are independent and integrable.
  have hint : Integrable (fun ω ↦ ∏ q ∈ s, ‖z q ω‖ ^ p.toReal) μ :=
    (hi.comp (fun _ c ↦ ‖c‖ ^ p.toReal) fun _ ↦ by fun_prop).integrable_finsetProd s fun q hq ↦
      (integrable_norm_rpow_iff (hz q hq).aestronglyMeasurable hp0 hp).2 (hz q hq)
  refine (integrable_norm_rpow_iff hm hp0 hp).1 (hint.mono' (by fun_prop) (.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity), Real.finsetProd_rpow _ _ fun _ _ ↦ norm_nonneg _]
  gcongr
  exact s.norm_prod_le' hs fun q ↦ z q ω

/-- A finite product of independent integrable random variables is integrable. -/
theorem integrable_fun_prod {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedCommRing E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {X : ι → Ω → E}
    (h : iIndepFun X P) (hX : ∀ i, Integrable (X i) P) :
    Integrable (fun ω ↦ ∏ i, X i ω) P :=
  h.integrable_finsetProd Finset.univ (fun i _ ↦ hX i)

/-- Let `Y` be an independent family. Two finite products of measurable functions of members of
`Y`, the first reading the members `e₁ s` and the second the members `e₂ t`, are independent when
no member is read by both. A member may be read several times within one product. -/
theorem indepFun_fun_prod_comp_of_disjoint {Ω κ ι₁ ι₂ β M : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace β] [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    [Fintype ι₁] [Fintype ι₂] {Y : κ → Ω → β} (hY : iIndepFun Y μ)
    (hYm : ∀ a, AEMeasurable (Y a) μ) {e₁ : ι₁ → κ} {e₂ : ι₂ → κ}
    (hdisj : ∀ s t, e₁ s ≠ e₂ t) {g₁ : ι₁ → β → M} {g₂ : ι₂ → β → M}
    (hg₁ : ∀ s, Measurable (g₁ s)) (hg₂ : ∀ t, Measurable (g₂ t)) :
    IndepFun (fun ω ↦ ∏ s, g₁ s (Y (e₁ s) ω)) (fun ω ↦ ∏ t, g₂ t (Y (e₂ t) ω)) μ := by
  classical
  set S₁ : Finset κ := Finset.univ.image e₁
  set S₂ : Finset κ := Finset.univ.image e₂
  have hS : Disjoint S₁ S₂ := by
    simp only [S₁, S₂, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hdisj s t ht.symm
  set φ₁ : (S₁ → β) → M := fun y ↦ ∏ s, g₁ s (y ⟨e₁ s, Finset.mem_image_of_mem e₁ (by simp)⟩)
  set φ₂ : (S₂ → β) → M := fun y ↦ ∏ t, g₂ t (y ⟨e₂ t, Finset.mem_image_of_mem e₂ (by simp)⟩)
  have hφ₁ : Measurable φ₁ :=
    Finset.measurable_prod _ fun s _ ↦ (hg₁ s).comp (measurable_pi_apply _)
  have hφ₂ : Measurable φ₂ :=
    Finset.measurable_prod _ fun t _ ↦ (hg₂ t).comp (measurable_pi_apply _)
  exact (hY.indepFun_finset₀ S₁ S₂ hS hYm).comp hφ₁ hφ₂

/-- **Singleton reads vanish.** Let `Y` be an independent family. If, in a finite product of
measurable functions of members of `Y`, the member read by the factor `t` is read by no other
factor, and that factor has mean zero, then the product has mean zero. No integrability is
required. -/
theorem integral_fun_prod_comp_eq_zero {Ω κ ι β 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace β] [RCLike 𝕜] [Fintype ι]
    {Y : κ → Ω → β} (hY : iIndepFun Y μ) (hYm : ∀ a, AEMeasurable (Y a) μ) {e : ι → κ}
    {g : ι → β → 𝕜} (hg : ∀ s, Measurable (g s)) {t : ι} (ht : ∀ s, e s = e t → s = t)
    (h0 : ∫ ω, g t (Y (e t) ω) ∂μ = 0) :
    ∫ ω, ∏ s, g s (Y (e s) ω) ∂μ = 0 := by
  classical
  have hind := hY.indepFun_fun_prod_comp_of_disjoint hYm (e₁ := fun _ : Unit ↦ e t)
    (e₂ := fun s : {s // s ≠ t} ↦ e s) (fun _ s hs ↦ s.property (ht s hs.symm)) (fun _ ↦ hg t)
    (fun s ↦ hg s)
  simp only [Fintype.prod_unique] at hind
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne _ t]
  rw [hind.integral_fun_mul_eq_mul_integral ?_ ?_, h0, zero_mul]
  · exact ((hg t).comp_aemeasurable (hYm _)).aestronglyMeasurable
  · exact Finset.aestronglyMeasurable_fun_prod _ fun s _ ↦
      ((hg s).comp_aemeasurable (hYm _)).aestronglyMeasurable

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory.IndepFun

/-- A random variable in `Lᵖ` with `1 ≤ p < ∞` that is independent of some other one is integrable,
under any measure: either the variable vanishes almost everywhere, or the measure is a probability
measure. For `p = ∞` this fails, as a nonzero constant under an infinite measure shows. -/
theorem integrable_of_memLp {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace F]
    {X : Ω → E} {Y : Ω → F} {p : ℝ≥0∞} (hXY : IndepFun X Y μ) (hX : MemLp X p μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) : Integrable X μ := by
  by_cases h0 : ∀ᵐ ω ∂μ, X ω = 0
  · exact (integrable_zero Ω E μ).congr (h0.mono fun _ h ↦ h.symm)
  · have := hX.isProbabilityMeasure_of_indepFun X Y (one_pos.trans_le hp).ne' hp' h0 hXY
    exact hX.integrable hp

/-- Independence is preserved by taking the squared norms of both variables. -/
theorem norm_sq {Ω E F : Type*} [MeasurableSpace Ω] [SeminormedAddGroup E]
    [SeminormedAddGroup F] [MeasurableSpace E] [MeasurableSpace F]
    [OpensMeasurableSpace E] [OpensMeasurableSpace F]
    {P : Measure Ω} {X : Ω → E} {Y : Ω → F} (h : IndepFun X Y P) :
    IndepFun (fun ω ↦ ‖X ω‖ ^ 2) (fun ω ↦ ‖Y ω‖ ^ 2) P :=
  h.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable

/-- An a.e. strongly measurable variable is square integrable if its norm is bounded a.e.
by the product of the norms of two independent square-integrable variables. -/
theorem memLp_two_of_norm_le_mul {Ω E F G : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SeminormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [NormedAddCommGroup G] {P : Measure Ω} {X : Ω → E} {Y : Ω → F} {Z : Ω → G}
    (h : IndepFun X Y P)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : AEStronglyMeasurable Z P)
    (hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ ‖X ω‖ * ‖Y ω‖) : MemLp Z 2 P := by
  refine (memLp_two_iff_integrable_sq_norm hZ).2 ?_
  have hX₂ := hX.congr_eNorm hX.aestronglyMeasurable.norm
    (.of_forall fun ω ↦ (eNorm_norm (X ω)).symm)
  have hY₂ := hY.congr_eNorm hY.aestronglyMeasurable.norm
    (.of_forall fun ω ↦ (eNorm_norm (Y ω)).symm)
  refine (h.norm_sq.integrable_mul hX₂.integrable_sq hY₂.integrable_sq).mono'
    (hZ.norm.pow 2) ?_
  filter_upwards [hbound] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.mul_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

/-- The product of independent square-integrable variables is square integrable. -/
theorem memLp_two_mul {Ω R : Type*} [MeasurableSpace Ω] [NormedRing R]
    [MeasurableSpace R] [OpensMeasurableSpace R]
    {P : Measure Ω} {X Y : Ω → R} (h : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (X * Y) 2 P :=
  h.memLp_two_of_norm_le_mul hX hY (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)
    (.of_forall fun ω ↦ norm_mul_le (X ω) (Y ω))

/-- The product of the star of one variable and an independent variable is square integrable
when both variables are square integrable. -/
theorem memLp_two_star_mul {Ω R : Type*} [MeasurableSpace Ω] [NormedRing R]
    [StarAddMonoid R] [NormedStarGroup R] [MeasurableSpace R] [OpensMeasurableSpace R]
    {P : Measure Ω} {X Y : Ω → R} (h : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (fun ω ↦ star (X ω) * Y ω) 2 P :=
  h.memLp_two_of_norm_le_mul hX hY (hX.star.aestronglyMeasurable.mul hY.aestronglyMeasurable)
    (.of_forall fun ω ↦ by simpa only [norm_star] using norm_mul_le (star (X ω)) (Y ω))

/-- If `Y` and `Z` are independent under a finite measure and `Y + Z` is in `Lᵖ`, then `Y` is in
`Lᵖ`. -/
theorem memLp_left_of_memLp_add {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y Z : Ω → E} (h : Y ⟂ᵢ[μ] Z)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ) {p : ℝ≥0∞}
    (hYZ : MemLp (Y + Z) p μ) : MemLp Y p μ := by
  -- Switch to the Borel σ-algebra so the product-law and strong-measurability lemmas
  -- have a `BorelSpace` instance. `MemLp` on `Ω` does not depend on the σ-algebra on `E`.
  have hid : Measurable[‹MeasurableSpace E›, borel E] id :=
    measurable_id.mono le_rfl OpensMeasurableSpace.borel_le
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h : IndepFun Y Z μ := h.comp hid hid
  rcases eq_zero_or_neZero μ with rfl | hμ
  · exact memLp_measure_zero
  have hne : (ae (μ.map Z)).NeBot :=
    ae_neBot.2 ((Measure.map_eq_zero_iff hZ.aemeasurable).not.2 (NeZero.ne μ))
  -- By independence, the joint law of `(Z, Y)` is the product of the laws, so `(z, y) ↦ y + z`
  -- is in `Lᵖ` of that product, and for some `z` its section `y ↦ y + z` is in `Lᵖ` of the law
  -- of `Y`.
  have hadd := hY.aestronglyMeasurable_id_map.comp_snd.add
    hZ.aestronglyMeasurable_id_map.comp_fst
  have hprod := h.symm.map_prod_eq_prod_map_map hZ.aemeasurable hY.aemeasurable
  have hmem : MemLp (fun x : E × E ↦ x.2 + x.1) p ((μ.map Z).prod (μ.map Y)) := by
    rw [← hprod] at hadd ⊢
    exact (memLp_map_measure_iff hadd (hZ.aemeasurable.prodMk hY.aemeasurable)).2 hYZ
  obtain ⟨z, hz⟩ := hmem.ae_memLp_prod_right.exists
  -- Then `Y + z` is in `Lᵖ`, and so is `Y = (Y + z) - z`.
  have hYz : MemLp (fun ω ↦ Y ω + z) p μ :=
    (memLp_map_measure_iff (hY.aestronglyMeasurable_id_map.add_const z) hY.aemeasurable).1 hz
  simpa only [Pi.add_def, add_neg_cancel_right] using
    hYz.add (memLp_const_eNorm (c := -z) eNorm_ne_top)

/-- An independent sum under a finite measure belongs to `Lᵖ` exactly when both summands do.
No symmetry or scalar multiplication is needed, for any exponent including infinity. -/
theorem memLp_add_iff {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y Z : Ω → E} (h : Y ⟂ᵢ[μ] Z)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ) (p : ℝ≥0∞) :
    MemLp (Y + Z) p μ ↔ MemLp Y p μ ∧ MemLp Z p μ := by
  refine ⟨fun hadd ↦ ⟨h.memLp_left_of_memLp_add hY hZ hadd, ?_⟩,
    fun hmem ↦ hmem.1.add hmem.2⟩
  exact h.symm.memLp_left_of_memLp_add hZ hY (by simpa only [add_comm] using hadd)

/-- If `Y` and `Z` are independent real variables and `exp (b (Y + Z)²)` is integrable, then
`exp (c Y²)` is integrable for every `c < b`: a square-exponential moment of a sum passes to its
independent summands, at any smaller rate. No finiteness of the measure is needed: the product of
the independent factors `exp (c Y²)` and `exp (-b c Z² / (b - c))` is dominated by
`exp (b (Y + Z)²)`, so Mathlib's `ProbabilityTheory.IndepFun.integrable_left_of_integrable_op`
applies. -/
theorem integrable_exp_mul_sq_left_of_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : Ω → ℝ} (h : Y ⟂ᵢ[μ] Z) (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) {b c : ℝ}
    (hYZ : Integrable (fun ω ↦ Real.exp (b * (Y ω + Z ω) ^ 2)) μ) (hcb : c < b) :
    Integrable (fun ω ↦ Real.exp (c * Y ω ^ 2)) μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · exact integrable_zero_measure
  set d := b - (b - c)⁻¹ * b ^ 2
  have hbc : 0 < b - c := sub_pos.2 hcb
  -- `c y² + d z² ≤ b (y + z)²` is weighted Young's inequality `-2 b y z ≤ ε y² + ε⁻¹ (b z)²`
  -- with weight `ε = b - c`.
  have hle (y z : ℝ) : c * y ^ 2 + d * z ^ 2 ≤ b * (y + z) ^ 2 := by
    simp only [d]
    linear_combination two_mul_le_add_mul_sq (a := y) (b := -(b * z)) hbc
  refine (h.comp (φ := fun y ↦ Real.exp (c * y ^ 2)) (ψ := fun z ↦ Real.exp (d * z ^ 2))
    (by fun_prop) (by fun_prop)).integrable_left_of_integrable_op (· * ·) 1 one_ne_zero
    (fun x y ↦ by simp) ?_ (by fun_prop) (by fun_prop) ?_
  · refine hYZ.mono (by fun_prop) (.of_forall fun ω ↦ ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (hle _ _)
  · intro h0
    obtain ⟨ω, hω⟩ := (h0.and (ae_of_all μ fun _ ↦ trivial)).exists
    exact (Real.exp_pos _).ne' hω.1

/-- For independent variables, the totalized Bochner integral of the squared product norm is
the product of the squared-norm integrals. For square-integrable variables these are their
finite second absolute moments. -/
theorem integral_norm_mul_sq_eq_mul_integral {Ω R : Type*} [MeasurableSpace Ω]
    [SeminormedAddGroup R] [Mul R] [NormMulClass R] [MeasurableSpace R] [OpensMeasurableSpace R]
    {P : Measure Ω} {X Y : Ω → R} (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (∫ ω, ‖X ω * Y ω‖ ^ 2 ∂P) =
      (∫ ω, ‖X ω‖ ^ 2 ∂P) * (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  simp_rw [norm_mul, mul_pow]
  exact h.norm_sq.integral_fun_mul_eq_mul_integral
    ((continuous_norm.pow 2).measurable.comp_aemeasurable hX).aestronglyMeasurable
    ((continuous_norm.pow 2).measurable.comp_aemeasurable hY).aestronglyMeasurable

/-- A variable of mean zero is uncorrelated with every function of an independent variable:
if `X ⟂ Y` and `E[X] = 0`, then `E[X g(Y)] = 0`. No integrability is required. -/
theorem integral_mul_comp_eq_zero {Ω β 𝕜 : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [RCLike 𝕜] {P : Measure Ω} {X : Ω → 𝕜} {Y : Ω → β} (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (h0 : P[X] = 0) {g : β → 𝕜}
    (hg : AEStronglyMeasurable g (P.map Y)) :
    ∫ ω, X ω * g (Y ω) ∂P = 0 := by
  refine (h.integral_fun_comp_mul_comp (f := id) hX hY aestronglyMeasurable_id hg).trans ?_
  simp only [id, h0, zero_mul]

/-- If `U - V` is independent of `V`, `f` is measurable and sends addition to multiplication,
and `f ∘ V` is a.e. strongly measurable, then `E[f U] = E[f (U - V)] E[f V]`.
This includes `f = 0` and uses the Bochner integral convention for nonintegrable functions.
Subtraction on `E` may be nonmeasurable. -/
theorem integral_comp_eq_integral_comp_sub_mul {Ω E 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [RCLike 𝕜] [AddGroup E] [MeasurableSpace E] {U V : Ω → E}
    (hUV : IndepFun (U - V) V μ) {f : E → 𝕜} (hf : Measurable f)
    (hadd : ∀ x y, f (x + y) = f x * f y)
    (hV : AEStronglyMeasurable (fun ω ↦ f (V ω)) μ) :
    ∫ ω, f (U ω) ∂μ = (∫ ω, f (U ω - V ω) ∂μ) * ∫ ω, f (V ω) ∂μ := by
  have hmul (ω : Ω) : f (U ω) = f (U ω - V ω) * f (V ω) := by rw [← hadd, sub_add_cancel]
  by_cases h0 : ∃ y, f y = 0
  · obtain ⟨y, hy⟩ := h0
    have hz (x : E) : f x = 0 := by rw [← sub_add_cancel x y, hadd, hy, mul_zero]
    simp [hz]
  by_cases hinc : AEStronglyMeasurable (fun ω ↦ f (U ω - V ω)) μ
  · exact (integral_congr_ae (.of_forall hmul)).trans <|
      (hUV.comp hf hf).integral_fun_mul_eq_mul_integral hinc hV
  have hdiv : (fun ω ↦ f (U ω) / f (V ω)) = fun ω ↦ f (U ω - V ω) :=
    funext fun ω ↦ (div_eq_iff fun h ↦ h0 ⟨_, h⟩).2 (hmul ω)
  have hU : ¬Integrable (fun ω ↦ f (U ω)) μ :=
    fun h ↦ hinc (hdiv ▸ (h.aemeasurable.div hV.aemeasurable).aestronglyMeasurable)
  rw [integral_undef hU, integral_undef (fun h ↦ hinc h.aestronglyMeasurable), zero_mul]

/-- Suppose the sections are integrable for almost every first coordinate under its law.
An integrable bound on their mean norms then bounds the mean norm of the integrable joint
evaluation at the two independent variables. -/
theorem integrable_and_integral_norm_comp_prodMk_le_of_sections {Ω α β E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hind : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α × β → E} (hf : Measurable f) {g : α → ℝ} (hg : Integrable g (P.map X))
    (hsection : ∀ᵐ x ∂P.map X, Integrable (fun ω ↦ f (x, Y ω)) P ∧
      (∫ ω, ‖f (x, Y ω)‖ ∂P) ≤ g x) :
    Integrable (fun ω ↦ f (X ω, Y ω)) P ∧
      (∫ ω, ‖f (X ω, Y ω)‖ ∂P) ≤ ∫ x, g x ∂P.map X := by
  have hmap := hind.map_prod_eq_prod_map_map hX hY
  have hnorm (x : α) : (∫ y, ‖f (x, y)‖ ∂P.map Y) = ∫ ω, ‖f (x, Y ω)‖ ∂P :=
    integral_map hY (hf.norm.comp measurable_prodMk_left).aestronglyMeasurable
  have hsection' : ∀ᵐ x ∂P.map X, Integrable (fun y ↦ f (x, y)) (P.map Y) ∧
      (∫ y, ‖f (x, y)‖ ∂P.map Y) ≤ g x := hsection.mono fun x hx ↦
    ⟨(integrable_map_measure (hf.comp measurable_prodMk_left).aestronglyMeasurable hY).2 hx.1,
      (hnorm x).trans_le hx.2⟩
  have hm : AEStronglyMeasurable f ((P.map X).prod (P.map Y)) := hf.aestronglyMeasurable
  have hg' := hg.mono' hm.norm.integral_prod_right' (hsection'.mono fun x hx ↦ by
    simpa only [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] using hx.2)
  have hi := (integrable_prod_iff hm).2 ⟨hsection'.mono fun _ hx ↦ hx.1, hg'⟩
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable (hX.prodMk hY)).1
    (hmap ▸ hi), ?_⟩
  rw [← integral_map (hX.prodMk hY) hf.norm.aestronglyMeasurable, hmap, integral_prod _ hi.norm]
  exact integral_mono_ae hg' hg (hsection'.mono fun _ hx ↦ hx.2)

/-- The integral of a measurable function of two independent random variables is the iterated
integral against their laws. -/
theorem lintegral_comp_prodMk_eq_lintegral_lintegral {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {G : α × β → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (X ω, Y ω) ∂P = ∫⁻ x, ∫⁻ y, G (x, y) ∂P.map Y ∂P.map X := by
  rw [← lintegral_map' hG.aemeasurable (hX.prodMk hY), hXY.map_prod_eq_prod_map_map hX hY,
    lintegral_prod _ hG.aemeasurable]

/-- Let `X` and `Y` be independent. If almost every section `{y | (x, y) ∈ s}` has probability at
most `b` under the law of `Y`, then the integral of `f (X)` on the event `(X, Y) ∈ s` is at most `b`
times its integral on the whole space. -/
theorem setLIntegral_comp_le_mul_lintegral {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {s : Set (α × β)} (hs : MeasurableSet s) {f : α → ℝ≥0∞} (hf : Measurable f) {b : ℝ≥0∞}
    (h : ∀ᵐ x ∂P.map X, P.map Y (Prod.mk x ⁻¹' s) ≤ b) :
    ∫⁻ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' s, f (X ω) ∂P ≤ b * ∫⁻ ω, f (X ω) ∂P := by
  have hsection (x : α) : ∫⁻ y, s.indicator (fun p ↦ f p.1) (x, y) ∂P.map Y =
      P.map Y (Prod.mk x ⁻¹' s) * f x := by
    rw [mul_comm, ← lintegral_indicator_const (measurable_prodMk_left hs)]
    exact lintegral_congr fun y ↦
      (Set.indicator_comp_right (Prod.mk x) (g := fun p : α × β ↦ f p.1)).symm
  calc ∫⁻ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' s, f (X ω) ∂P
      = ∫⁻ ω, s.indicator (fun p ↦ f p.1) (X ω, Y ω) ∂P := by
        rw [← lintegral_indicator₀ ((hX.prodMk hY).nullMeasurable hs)]
        exact lintegral_congr fun ω ↦
          Set.indicator_comp_right (fun ω ↦ (X ω, Y ω)) (g := fun p : α × β ↦ f p.1)
    _ = ∫⁻ x, P.map Y (Prod.mk x ⁻¹' s) * f x ∂P.map X := by
        rw [hXY.lintegral_comp_prodMk_eq_lintegral_lintegral hX hY
          (G := s.indicator fun p ↦ f p.1) ((hf.comp measurable_fst).indicator hs)]
        simp only [hsection]
    _ ≤ ∫⁻ x, b * f x ∂P.map X := by
        refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
        gcongr
    _ = b * ∫⁻ ω, f (X ω) ∂P := by
        rw [lintegral_const_mul _ hf, lintegral_map' hf.aemeasurable hX]

/-- The probability of an event of two independent random variables is the mean of the probability
of its section at the first variable. The section is measured under the law of the second
variable. -/
theorem measureReal_preimage_eq_integral {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {s : Set (α × β)} (hs : NullMeasurableSet s ((P.map X).prod (P.map Y))) :
    P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' s) = ∫ ω, (P.map Y).real (Prod.mk (X ω) ⁻¹' s) ∂P := by
  have hprod := hXY.map_prod_eq_prod_map_map hX hY
  have hm := hs.aemeasurable_measure_prodMk_left
  rw [measureReal_def, ← Measure.map_apply₀ (hX.prodMk hY) (hprod ▸ hs), hprod,
    Measure.prod_apply₀ hs, lintegral_map' hm hX]
  exact (integral_toReal (hm.comp_aemeasurable hX) (.of_forall fun _ ↦ measure_lt_top _ _)).symm

/-- Bound an event of two independent random variables by an almost-everywhere bound on its
sections. The section is measured under the law of the second variable. -/
theorem measureReal_preimage_le {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {s : Set (α × β)} (hs : MeasurableSet s) {b : ℝ}
    (h : ∀ᵐ x ∂P.map X, (P.map Y).real (Prod.mk x ⁻¹' s) ≤ b) :
    P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' s) ≤ b := by
  have hb : 0 ≤ b := by
    obtain ⟨x, hx⟩ := h.exists
    exact (measureReal_nonneg).trans hx
  rw [← map_measureReal_apply_of_aemeasurable (hX.prodMk hY) hs,
    hXY.map_prod_eq_prod_map_map hX hY]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).1
  rw [Measure.prod_apply hs]
  calc
    ∫⁻ x, P.map Y (Prod.mk x ⁻¹' s) ∂P.map X ≤ ∫⁻ _, ENNReal.ofReal b ∂P.map X := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).2 hx
    _ = ENNReal.ofReal b := by simp

/-- For two independent variables, a uniform bound on the sections outside an exceptional
event bounds the joint probability up to the outer probability of that event. -/
theorem measureReal_preimage_le_add {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {s : Set (α × β)} (hs : MeasurableSet s) {b : ℝ} (hb : 0 ≤ b) {bad : Set Ω}
    (h : ∀ ω ∉ bad, P.real (Y ⁻¹' (Prod.mk (X ω) ⁻¹' s)) ≤ b) :
    P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' s) ≤ b + P.real bad := by
  let := (Measure.isProbabilityMeasure_map_iff hX).2 ‹IsProbabilityMeasure P›
  let := (Measure.isProbabilityMeasure_map_iff hY).2 ‹IsProbabilityMeasure P›
  let f (x : α) := P.map Y (Prod.mk x ⁻¹' s)
  let t : Set α := {x | ENNReal.ofReal b < f x}
  have ht : MeasurableSet t := measurableSet_lt measurable_const (measurable_measure_prodMk_left hs)
  have htbad : X ⁻¹' t ⊆ bad := by
    intro ω hω
    by_contra hgood
    have hle := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).2 (h ω hgood)
    have hmap : f (X ω) = P (Y ⁻¹' (Prod.mk (X ω) ⁻¹' s)) :=
      Measure.map_apply_of_aemeasurable hY (hs.preimage measurable_prodMk_left)
    have hgt : ENNReal.ofReal b < f (X ω) := Set.mem_ofPred.mp (Set.mem_preimage.mp hω)
    exact hgt.not_ge (hmap.trans_le hle)
  have hmajor (x : α) : f x ≤ ENNReal.ofReal b + t.indicator (fun _ ↦ 1) x := by
    by_cases hx : x ∈ t
    · rw [Set.indicator_of_mem hx]
      exact (prob_le_one : P.map Y _ ≤ 1).trans (le_add_left le_rfl)
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact le_of_not_gt hx
  rw [← map_measureReal_apply_of_aemeasurable (hX.prodMk hY) hs,
    hXY.map_prod_eq_prod_map_map hX hY]
  have hbound : (P.map X).prod (P.map Y) s ≤ ENNReal.ofReal b + P bad := by
    rw [Measure.prod_apply hs]
    refine (lintegral_mono hmajor).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const ht,
      measure_univ, mul_one, one_mul, Measure.map_apply_of_aemeasurable hX ht]
    exact add_le_add le_rfl (measure_mono htbad)
  simpa [measureReal_def, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _), hb] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩) hbound

/-- A lower bound on the sections over a measurable set of first coordinates gives
a joint-event lower bound weighted by the probability of that set. -/
theorem mul_measureReal_preimage_le {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {s : Set (α × β)} (hs : MeasurableSet s) {u : Set α} (hu : MeasurableSet u) {b : ℝ}
    (h : ∀ x ∈ u, b ≤ P.real (Y ⁻¹' (Prod.mk x ⁻¹' s))) :
    b * P.real (X ⁻¹' u) ≤ P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' s) := by
  by_cases hb : 0 ≤ b
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) measureReal_nonneg).trans
      measureReal_nonneg
  rw [← map_measureReal_apply_of_aemeasurable (hX.prodMk hY) hs,
    hXY.map_prod_eq_prod_map_map hX hY]
  have hsub (x : α) : u.indicator (fun _ ↦ ENNReal.ofReal b) x ≤ P.map Y (Prod.mk x ⁻¹' s) := by
    by_cases hx : x ∈ u
    · rw [Set.indicator_of_mem hx, Measure.map_apply_of_aemeasurable hY
        (hs.preimage measurable_prodMk_left)]
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Y ⁻¹' (Prod.mk x ⁻¹' s)))]
      exact ENNReal.ofReal_le_ofReal (h x hx)
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hbound : ENNReal.ofReal b * P (X ⁻¹' u) ≤ (P.map X).prod (P.map Y) s := by
    rw [Measure.prod_apply hs, ← Measure.map_apply_of_aemeasurable hX hu,
      ← lintegral_indicator_const hu]
    exact lintegral_mono hsub
  simpa [measureReal_def, ENNReal.toReal_mul, hb] using
    ENNReal.toReal_mono (measure_ne_top _ _) hbound

/-- For independent random variables, a uniform bound on the probabilities of the sections
of a measurable set in the product space bounds the measure of that set by the bound times
the mass of the underlying measure. -/
theorem measure_preimage_prodMk_le_of_forall
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hind : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {s : Set (α × β)} (hs : MeasurableSet s) {b : ℝ≥0∞}
    (h : ∀ a, P (Y ⁻¹' (Prod.mk a ⁻¹' s)) ≤ b) :
    P ((fun ω ↦ (X ω, Y ω)) ⁻¹' s) ≤ b * P Set.univ := by
  rw [← Measure.map_apply_of_aemeasurable (hX.prodMk hY) hs,
    hind.map_prod_eq_prod_map_map hX hY, Measure.prod_apply hs]
  have hsection (a : α) : P.map Y (Prod.mk a ⁻¹' s) ≤ b := by
    rw [Measure.map_apply_of_aemeasurable hY (hs.preimage measurable_prodMk_left)]
    exact h a
  exact (lintegral_mono hsection).trans_eq (by
    simp [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ])

/-- **Expectation over an independent parameter with two values.** Let the random parameter `X` be
almost surely `x` or `y`, two different points, and let it be independent of `Y`. If `H x (Y ω)`
and `H y (Y ω)` are integrable, the expectation of `H (X ω) (Y ω)` is the mixture of their
expectations with the weights `P(X = x)` and `P(X = y)`. -/
theorem integral_comp_eq_add_of_ae_eq_or_eq {Ω α β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    {x y : α} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hxy : x ≠ y)
    (hX' : ∀ᵐ ω ∂P, X ω = x ∨ X ω = y) {H : α → β → E} (hHx : Measurable (H x))
    (hHy : Measurable (H y)) (hx : Integrable (fun ω ↦ H x (Y ω)) P)
    (hy : Integrable (fun ω ↦ H y (Y ω)) P) :
    ∫ ω, H (X ω) (Y ω) ∂P = P.real {ω | X ω = x} • ∫ ω, H x (Y ω) ∂P +
      P.real {ω | X ω = y} • ∫ ω, H y (Y ω) ∂P := by
  have hind (z : α) : Measurable (Set.indicator {z} (1 : α → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton z)
  have hint (z : α) (hz : Integrable (fun ω ↦ H z (Y ω)) P) :
      Integrable (fun ω ↦ Set.indicator {z} (1 : α → ℝ) (X ω) • H z (Y ω)) P :=
    hz.bdd_smul 1 ((hind z).comp_aemeasurable hX).aestronglyMeasurable
      (.of_forall fun ω ↦ by by_cases h : X ω = z <;> simp [h])
  have hterm (z : α) (hHz : Measurable (H z)) (hz : Integrable (fun ω ↦ H z (Y ω)) P) :
      ∫ ω, Set.indicator {z} (1 : α → ℝ) (X ω) • H z (Y ω) ∂P =
        P.real {ω | X ω = z} • ∫ ω, H z (Y ω) ∂P := by
    refine ((hXY.comp (hind z) hHz).integral_fun_smul_eq_smul_integral
      ((hind z).comp_aemeasurable hX).aestronglyMeasurable hz.aestronglyMeasurable).trans ?_
    congr 1
    simp only [Function.comp_apply]
    rw [← integral_map (f := Set.indicator {z} (1 : α → ℝ)) hX (hind z).aestronglyMeasurable,
      integral_indicator_one (measurableSet_singleton z),
      map_measureReal_apply_of_aemeasurable hX (measurableSet_singleton z)]
    simp only [Set.preimage, Set.mem_singleton_iff]
  rw [← hterm x hHx hx, ← hterm y hHy hy, ← integral_add (hint x hx) (hint y hy)]
  refine integral_congr_ae ?_
  filter_upwards [hX'] with ω hω
  rcases hω with h | h
  · simp [h, hxy]
  · simp [h, hxy.symm]

end ProbabilityTheory.IndepFun

namespace ProbabilityTheory.iIndepFun

/-- **Expected products of functions of independent variables, grouped by fibers.**
Only finitely many factors and members of the independent family are involved; `e` maps the
factor indices in `s` to the member indices in `t`. Several factors may read the same member. -/
theorem integral_fun_prod_comp_fiberwise_of_maps_to {Ω κ ι β 𝕜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [RCLike 𝕜] [DecidableEq κ]
    {P : Measure Ω} {Y : κ → Ω → β} (hY : iIndepFun Y P)
    {s : Finset ι} {t : Finset κ} {e : ι → κ} (he : ∀ i ∈ s, e i ∈ t)
    (mY : ∀ j ∈ t, AEMeasurable (Y j) P) {φ : ι → β → 𝕜}
    (hφ : ∀ i ∈ s, AEStronglyMeasurable (φ i) (P.map (Y (e i)))) :
    ∫ ω, ∏ i ∈ s, φ i (Y (e i) ω) ∂P =
      ∏ j ∈ t, ∫ ω, ∏ i ∈ s with e i = j, φ i (Y j ω) ∂P := by
  let ψ (j : κ) (b : β) := ∏ i ∈ s with e i = j, φ i b
  have hψ (j : t) : AEStronglyMeasurable (ψ j) (P.map (Y j)) := by
    exact Finset.aestronglyMeasurable_fun_prod _ fun i hi ↦ by
      obtain ⟨his, hij⟩ := Finset.mem_filter.1 hi
      simpa only [hij] using hφ i his
  have hfactor := (hY.precomp Subtype.val_injective).integral_fun_prod_comp
    (f := fun j : t ↦ ψ j) (fun j ↦ mY j j.property) hψ
  have hfactor' : (∫ ω, ∏ j ∈ t, ψ j (Y j ω) ∂P) =
      ∏ j ∈ t, ∫ ω, ψ j (Y j ω) ∂P := by
    calc
      _ = ∫ ω, ∏ j : t, ψ j (Y j ω) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ (Finset.prod_coe_sort t
          (fun j ↦ ψ j (Y j ω))).symm)
      _ = _ := hfactor
      _ = _ := Finset.prod_coe_sort t (fun j ↦ ∫ ω, ψ j (Y j ω) ∂P)
  rw [← hfactor']
  congr with ω
  symm
  dsimp only [ψ]
  calc
    _ = ∏ j ∈ t, ∏ i ∈ s with e i = j, φ i (Y (e i) ω) := by
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hi).2]
    _ = _ := Finset.prod_fiberwise_of_maps_to he _

/-- **Expected products of functions of independent variables.** Let `Y` be an independent
family indexed by a finite type, and let the factors `φ i (Y (e i))` of a finite product read
members of `Y`, several factors possibly reading the same member. The expectation of the product
is the product, over the members `j`, of the expectations of the products of the factors reading
`j`. -/
theorem integral_fun_prod_comp_fiberwise {Ω κ ι β 𝕜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [RCLike 𝕜] [Fintype κ] [DecidableEq κ] [Fintype ι]
    {P : Measure Ω} {Y : κ → Ω → β} (hY : iIndepFun Y P) (mY : ∀ j, AEMeasurable (Y j) P)
    (e : ι → κ) {φ : ι → β → 𝕜}
    (hφ : ∀ i, AEStronglyMeasurable (φ i) (P.map (Y (e i)))) :
    ∫ ω, ∏ i, φ i (Y (e i) ω) ∂P = ∏ j, ∫ ω, ∏ i with e i = j, φ i (Y j ω) ∂P :=
  hY.integral_fun_prod_comp_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ mY j) (fun i _ ↦ hφ i)

open Finset in
/-- **Expected products of functions of independent variables, grouped by blocks.** Let `Y` be an
independent family, and let the factors `φ i (Y (e i))` of a finite product be grouped into the
blocks of a partition `Q` of the factor indices such that two factors reading the same member of
`Y` lie in the same block. Then the expectation of the product is the product, over the blocks, of
the expectations of the products of the factors in each block. -/
theorem integral_fun_prod_comp_eq_prod_parts {Ω κ ι β 𝕜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Y : κ → Ω → β} (hY : iIndepFun Y P) {e : ι → κ}
    (mY : ∀ i, AEMeasurable (Y (e i)) P) {φ : ι → β → 𝕜}
    (hφ : ∀ i, AEStronglyMeasurable (φ i) (P.map (Y (e i))))
    (Q : Finpartition (univ : Finset ι)) (hQ : ∀ i j, e i = e j → j ∈ Q.part i) :
    ∫ ω, ∏ i, φ i (Y (e i) ω) ∂P = ∏ B ∈ Q.parts, ∫ ω, ∏ i ∈ B, φ i (Y (e i) ω) ∂P := by
  classical
  have hle : (⊥ : Finpartition (univ.image e)).comap e ≤ Q := by
    refine Finpartition.le_iff_forall_part_subset.2 fun i j hj ↦ ?_
    rw [Finpartition.part_comap_bot (mem_univ i)] at hj
    exact hQ i j (mem_filter.mp hj).2.symm
  let R := Q.pushforward e hle
  have mYt : ∀ j ∈ univ.image e, AEMeasurable (Y j) P := fun j hj ↦
    (mem_image.mp hj).elim fun i hi ↦ hi.2 ▸ mY i
  rw [hY.integral_fun_prod_comp_fiberwise_of_maps_to (s := univ) (t := univ.image e)
    (fun i _ ↦ mem_image_of_mem _ (mem_univ i)) mYt (fun i _ ↦ hφ i),
    ← Finpartition.comap_pushforward hle, Finpartition.prod_parts_comap,
    ← R.prod_prod_parts]
  refine prod_congr rfl fun B hB ↦ ?_
  rw [hY.integral_fun_prod_comp_fiberwise_of_maps_to
    (fun i hi ↦ (mem_filter.mp hi).2) (fun j hj ↦ mYt j (R.le hB hj)) (fun i _ ↦ hφ i)]
  refine prod_congr rfl fun j hj ↦ ?_
  have hfib : (univ.filter fun i ↦ e i ∈ B).filter (fun i ↦ e i = j) =
      univ.filter (fun i ↦ e i = j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hi ↦ hi ▸ hj
  rw [hfib]

open Finset in
/-- **Expected products reading each member at least twice.** Let `Y` be an independent family,
and let the factors `φ i (Y (e i))` of a finite product read each member they read at least
twice, the members read being almost everywhere measurable and each `φ i` almost everywhere
strongly measurable for the law of `Y (e i)`. If, for each factor `i`, the product
of the norms of the `d` factors reading the member `Y (e i)` has integral at most
`b ^ (d - 2) * c`, then the expected product has norm at most `c ^ m * b ^ (card ι - 2 * m)`,
where `m` is the number of members read. This bounds the expected words of the moment method for
random matrices with independent entries. -/
theorem norm_integral_fun_prod_comp_le_of_no_singleton_fiber {Ω κ ι β 𝕜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [RCLike 𝕜] [DecidableEq κ] [Fintype ι]
    {P : Measure Ω} {Y : κ → Ω → β} (hY : iIndepFun Y P) {e : ι → κ}
    (mY : ∀ i, AEMeasurable (Y (e i)) P) (he : ∀ i, ∃ i' ≠ i, e i' = e i) {φ : ι → β → 𝕜}
    (hφ : ∀ i, AEStronglyMeasurable (φ i) (P.map (Y (e i)))) {b c : ℝ}
    (hmom : ∀ i, ∫ ω, ∏ i' with e i' = e i, ‖φ i' (Y (e i) ω)‖ ∂P ≤
      b ^ (#{i' | e i' = e i} - 2) * c) :
    ‖∫ ω, ∏ i, φ i (Y (e i) ω) ∂P‖ ≤
      c ^ #(univ.image e) * b ^ (Fintype.card ι - 2 * #(univ.image e)) := by
  rw [hY.integral_fun_prod_comp_fiberwise_of_maps_to (s := univ) (t := univ.image e)
    (fun i _ ↦ mem_image_of_mem _ (mem_univ i))
    (fun j hj ↦ (mem_image.mp hj).elim fun i hi ↦ hi.2 ▸ mY i) (fun i _ ↦ hφ i), norm_prod]
  have hfib := TauCeti.two_le_card_filter_eq_of_no_singleton_fiber he
  -- The multiplicities of the members read add up to the number of factors.
  have hsum : ∑ j ∈ univ.image e, (#{i | e i = j} - 2) + 2 * #(univ.image e) =
      Fintype.card ι := by
    rw [← card_univ, card_eq_sum_card_image e univ, mul_comm, ← smul_eq_mul, ← sum_const,
      ← sum_add_distrib]
    exact sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hfib j hj)
  calc _ ≤ ∏ j ∈ univ.image e, b ^ (#{i | e i = j} - 2) * c := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
        obtain ⟨i₀, -, rfl⟩ := mem_image.mp hj
        exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_prod] using hmom i₀)
    _ = _ := by
        rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, mul_comm]
        congr 2
        omega

/-- A finite sum of members of an independent family belongs to `Lᵖ` exactly when every summand
does. This includes all exponents below one and infinity, and requires neither symmetry nor
separability or completeness of the seminormed additive commutative target, whose σ-algebra need
only contain the Borel sets. This recovers the individual moment hypotheses of deterministic
contraction estimates when only the total sum is known to have a finite moment
(Hytönen–van Neerven–Veraar–Weis, *Analysis in Banach Spaces II*, §6.1). The two-summand case is
`ProbabilityTheory.IndepFun.memLp_add_iff`. -/
theorem memLp_sum_iff {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {Z : ι → Ω → E} {p : ℝ≥0∞} (s : Finset ι) (hi : iIndepFun Z μ)
    (hZ : ∀ i ∈ s, AEStronglyMeasurable (Z i) μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ↔ ∀ i ∈ s, MemLp (Z i) p μ := by
  classical
  refine ⟨fun hsum i hs ↦ ?_, fun h ↦ memLp_finsetSum s h⟩
  have := hi.isProbabilityMeasure
  -- Independence passes to the coarser Borel σ-algebra, on which strong measurability gives
  -- measurability; membership in `Lᵖ` does not depend on the σ-algebra of the target.
  have hid : Measurable[‹MeasurableSpace E›, borel E] id :=
    measurable_id.mono le_rfl OpensMeasurableSpace.borel_le
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hi : iIndepFun Z μ := hi.comp (fun _ ↦ id) fun _ ↦ hid
  -- Integer scalar multiplication suffices to localize the summands indexed by `s` to a
  -- separable additive subgroup.
  obtain ⟨V, -, hsep, r, hr, -, heq⟩ :=
    TauCeti.exists_separable_submodule_measurable_retraction (R := ℤ)
      (f := fun k : s ↦ Z k) fun k ↦ hZ k k.property
  have : TopologicalSpace.SeparableSpace V := hsep.separableSpace
  let W : s → Ω → V := fun k ω ↦ r (Z k ω)
  have hm (k : s) : AEMeasurable (W k) μ := hr.comp_aemeasurable (hZ k k.property).aemeasurable
  have hW : iIndepFun W μ := (hi.precomp Subtype.val_injective).comp _ fun _ ↦ hr
  have hsumW : AEStronglyMeasurable (fun ω ↦ ∑ k, W k ω) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hm k).aestronglyMeasurable
  have hnorm : (fun ω ↦ ‖∑ k, W k ω‖ₑ) =ᵐ[μ] fun ω ↦ ‖∑ i ∈ s, Z i ω‖ₑ := by
    filter_upwards [ae_all_iff.2 heq] with ω hω
    simp only [← ofReal_norm, ← Submodule.norm_coe, Submodule.coe_sum, W, hω]
    rw [Finset.sum_coe_sort s fun i ↦ Z i ω]
  have hmem := hsum.congr_eNorm hsumW hnorm.symm
  -- This coordinate is independent of the sum of the remaining coordinates.
  let j : s := ⟨i, hs⟩
  have hind := (hW.indepFun_finsetSum_of_notMem₀ hm
    (Finset.notMem_erase j Finset.univ)).symm
  have hadd : MemLp (W j + ∑ k ∈ Finset.univ.erase j, W k) p μ := by
    rw [Finset.add_sum_erase Finset.univ W (Finset.mem_univ j), Finset.sum_fn]
    exact hmem
  have hWj := hind.memLp_left_of_memLp_add (hm j).aestronglyMeasurable
    (Finset.aemeasurable_sum _ fun k _ ↦ hm k).aestronglyMeasurable hadd
  exact hWj.congr_eNorm (hZ i hs) ((heq j).mono fun ω hω ↦ by
    simpa only [← ofReal_norm, Submodule.norm_coe] using
      congrArg (fun x ↦ ENNReal.ofReal ‖x‖) hω)

section BernoulliComparison

open Set

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- For independent integrable real or complex variables `X i`, the mean of
`∏_{i ∈ s} X i · ∏_{i ∉ s} (1 - X i)` is the same expression in the means. -/
theorem integral_prod_mul_prod_compl {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {X : ι → Ω → 𝕜} (h_indep : iIndepFun X μ) (hX : ∀ i, Integrable (X i) μ) (s : Finset ι) :
    ∫ ω, (∏ i ∈ s, X i ω) * ∏ i ∈ sᶜ, (1 - X i ω) ∂μ =
      (∏ i ∈ s, μ[X i]) * ∏ i ∈ sᶜ, (1 - μ[X i]) := by
  have := h_indep.isProbabilityMeasure
  simp_rw [Finset.prod_mul_prod_compl_eq_prod_ite]
  rw [h_indep.integral_fun_prod_comp (f := fun i x ↦ if i ∈ s then x else 1 - x)
    (fun i ↦ (hX i).aemeasurable) fun i ↦ by split_ifs <;> fun_prop]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · simp only [hi, ite_true]
  · simp [hi, integral_sub (integrable_const 1) (hX i)]

variable {X : ι → Ω → ℝ}

/-- For independent, almost everywhere measurable variables with values in `[0, 1]` almost surely,
the mean of the sum of the vertex values `c s` in `ℝ≥0∞`, with the product weights of the vertices
at the variables, is the same sum with the product weights at the means. -/
private lemma lintegral_ofReal_sum_prod_mul_prod_compl (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 1)
    (c : Finset ι → ℝ≥0∞) :
    ∫⁻ ω, ∑ s, ENNReal.ofReal ((∏ i ∈ s, X i ω) * ∏ i ∈ sᶜ, (1 - X i ω)) * c s ∂μ =
      ∑ s, ENNReal.ofReal ((∏ i ∈ s, μ[X i]) * ∏ i ∈ sᶜ, (1 - μ[X i])) * c s := by
  have := h_indep.isProbabilityMeasure
  rw [lintegral_finsetSum' _ fun s _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hw : ∀ᵐ ω ∂μ, (∏ i ∈ s, X i ω) * ∏ i ∈ sᶜ, (1 - X i ω) ∈ Icc 0 1 := by
    filter_upwards [ae_all_iff.2 h01] with ω hω
    exact unitInterval.mul_mem (unitInterval.prod_mem fun i _ ↦ hω i)
      (unitInterval.prod_mem fun i _ ↦ Icc.mem_iff_one_sub_mem.1 (hω i))
  rw [lintegral_mul_const'' _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_mem_Icc 0 1 (by fun_prop) hw) (hw.mono fun _ h ↦ h.1),
    h_indep.integral_prod_mul_prod_compl fun i ↦ Integrable.of_mem_Icc 0 1 (hX i) (h01 i)]

/-- **Comparison with Bernoulli variables.** Let the `X i` be independent and almost everywhere
measurable, with values in `[0, 1]` almost surely, and let `φ` be convex on the cube `[0, 1]^ι`.
Then the mean of the positive part of `φ(X)` is at most
`∑ s, ∏_{i ∈ s} E X i · ∏_{i ∉ s} (1 - E X i) · max (φ 1_s) 0`, over the vertices `1_s`, `s ⊆ ι`:
the mean of the positive part of `φ` at independent Bernoulli variables with the means of the
`X i`. -/
theorem lintegral_ofReal_comp_le_sum_indicator_one
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 1) {φ : (ι → ℝ) → ℝ} (hφ : ConvexOn ℝ (Icc 0 1) φ) :
    ∫⁻ ω, ENNReal.ofReal (φ fun i ↦ X i ω) ∂μ ≤
      ∑ s : Finset ι, ENNReal.ofReal ((∏ i ∈ s, μ[X i]) * ∏ i ∈ sᶜ, (1 - μ[X i])) *
        ENNReal.ofReal (φ ((s : Set ι).indicator 1)) := by
  rw [← lintegral_ofReal_sum_prod_mul_prod_compl h_indep hX h01]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.2 h01] with ω hω
  refine (ENNReal.ofReal_le_ofReal (hφ.map_le_sum_indicator_one
    ⟨fun i ↦ (hω i).1, fun i ↦ (hω i).2⟩)).trans ((Finset.le_sum_of_subadditive ENNReal.ofReal
      ENNReal.ofReal_zero.le (fun _ _ ↦ ENNReal.ofReal_add_le) _ _).trans_eq ?_)
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hω i).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hω i).2))]

/-- **Bernoulli variables.** Let the `X i` be independent and almost everywhere measurable, with
values in `{0, 1}` almost surely. Then, for every function `φ` with values in `ℝ≥0∞`, the mean of
`φ(X)` is `∑ s, ∏_{i ∈ s} E X i · ∏_{i ∉ s} (1 - E X i) · φ 1_s`, over the vertices `1_s`, `s ⊆ ι`,
of the cube `[0, 1]^ι`. -/
theorem lintegral_comp_eq_sum_indicator_one
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) (φ : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ ω, φ (fun i ↦ X i ω) ∂μ =
      ∑ s : Finset ι, ENNReal.ofReal ((∏ i ∈ s, μ[X i]) * ∏ i ∈ sᶜ, (1 - μ[X i])) *
        φ ((s : Set ι).indicator 1) := by
  rw [← lintegral_ofReal_sum_prod_mul_prod_compl h_indep hX fun i ↦ (h01 i).mono fun ω h ↦ by
    rcases h with h | h <;> simp [h]]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 h01] with ω hω
  -- `X ω` is the vertex of the set of indices at which it takes the value `1`.
  obtain ⟨t, h⟩ := Set.exists_finset_eq_indicator_one hω
  have ht (i : ι) : X i ω = (t : Set ι).indicator 1 i := congrFun h i
  simp [ht, Finset.prod_indicator_mul_prod_compl_eq_ite, apply_ite ENNReal.ofReal]

end BernoulliComparison

end ProbabilityTheory.iIndepFun

open ProbabilityTheory Matrix

namespace TauCeti

/-- For coordinates with integrable squared norms and integrable, vanishing mixed second
moments, a quadratic form is integrable and its expectation is the diagonal second-moment sum.
Neither independence nor finiteness of the measure is needed. -/
theorem integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_integral_eq_zero
    {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
    {P : Measure Ω} {W : ι → Ω → 𝕜}
    (hW_sq : ∀ i, Integrable (fun ω ↦ ‖W i ω‖ ^ 2) P)
    (hW_mul : Pairwise fun i j ↦ Integrable (fun ω ↦ star (W i ω) * W j ω) P)
    (horth : Pairwise fun i j ↦ ∫ ω, star (W i ω) * W j ω ∂P = 0)
    (A : Matrix ι ι 𝕜) :
    Integrable (fun ω ↦ star (fun i ↦ W i ω) ⬝ᵥ A *ᵥ (fun i ↦ W i ω)) P ∧
      ∫ ω, star (fun i ↦ W i ω) ⬝ᵥ A *ᵥ (fun i ↦ W i ω) ∂P =
        ∑ i, A i i * ((P[fun ω ↦ ‖W i ω‖ ^ 2] : ℝ) : 𝕜) := by
  have hexpand (ω : Ω) : star (fun i ↦ W i ω) ⬝ᵥ A *ᵥ (fun i ↦ W i ω) =
      ∑ i, ∑ j, A i j * (star (W i ω) * W j ω) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcast (i : ι) (ω : Ω) :
      A i i * (star (W i ω) * W i ω) = A i i * ((‖W i ω‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
  have hterm_int (i j : ι) : Integrable (fun ω ↦ A i j * (star (W i ω) * W j ω)) P := by
    by_cases hij : i = j
    · subst hij; exact (((RCLike.ofRealCLM (K := 𝕜)).integrable_comp (hW_sq i)).const_mul
        (A i i)).congr (.of_forall fun ω ↦ (hcast i ω).symm)
    · exact (hW_mul hij).const_mul (A i j)
  refine ⟨(integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j).congr
    (.of_forall fun ω ↦ (hexpand ω).symm), ?_⟩
  rw [integral_congr_ae (.of_forall hexpand),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm_int i j, Finset.sum_eq_single i]
  · rw [integral_congr_ae (.of_forall (hcast i)), integral_const_mul]
    exact congrArg (A i i * ·) ((RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (hW_sq i))
  · intro j _ hji
    rw [integral_const_mul, horth hji.symm, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- For pairwise independent mean-zero square-integrable `RCLike`-valued coordinates `W` and
`A : Matrix ι ι 𝕜`, `star W ⬝ᵥ A *ᵥ W` is integrable with expectation
`∑ i, A i i * E[‖W i‖ ^ 2]`. -/
theorem integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_indepFun {Ω ι 𝕜 : Type*}
    [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜] {P : Measure Ω} {W : ι → Ω → 𝕜}
    (hindep : Pairwise fun i j ↦ W i ⟂ᵢ[P] W j) (hW_int : ∀ i, Integrable (W i) P)
    (hW_sq : ∀ i, Integrable (fun ω ↦ ‖W i ω‖ ^ 2) P) (hW_mean : ∀ i, ∫ ω, W i ω ∂P = 0)
    (A : Matrix ι ι 𝕜) :
    Integrable (fun ω ↦ star (fun i ↦ W i ω) ⬝ᵥ A *ᵥ (fun i ↦ W i ω)) P ∧
      ∫ ω, star (fun i ↦ W i ω) ⬝ᵥ A *ᵥ (fun i ↦ W i ω) ∂P =
        ∑ i, A i i * ((P[fun ω ↦ ‖W i ω‖ ^ 2] : ℝ) : 𝕜) := by
  have hW_star (i : ι) : Integrable (fun ω ↦ star (W i ω)) P :=
    (hW_int i).mono (continuous_star.comp_aestronglyMeasurable (hW_int i).1)
      (.of_forall fun _ ↦ by simp)
  refine integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_integral_eq_zero hW_sq
    (fun i j hij ↦ ((hindep hij).comp continuous_star.measurable measurable_id).integrable_smul
      (hW_star i) (hW_int j)) (fun i j hij ↦ ?_) A
  have hmul := ((hindep hij).comp continuous_star.measurable
    measurable_id).integral_fun_mul_eq_mul_integral (hW_star i).1 (hW_int j).1
  simpa only [Function.comp_def, id_eq, hW_mean j, mul_zero] using hmul

section SelfBiorthogonal

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure Ω} {a : ι → Ω → 𝕜}

/-- Pairwise independent centered coordinates of second absolute moment one are their
own biorthogonal tests. No common marginal law or finiteness of the index set is required. -/
theorem integral_mul_star_eq_ite_of_pairwise_indepFun [DecidableEq ι]
    (hind : Pairwise fun i j ↦ IndepFun (a i) (a j) μ)
    (ha : ∀ i, AEMeasurable (a i) μ)
    (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (hsecond : ∀ i, ∫ ω, ‖a i ω‖ ^ 2 ∂μ = 1) (i j : ι) :
    (∫ ω, a i ω * star (a j ω) ∂μ) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, RCLike.star_def, RCLike.mul_conj]
    simp_rw [← RCLike.ofReal_pow]
    rw [integral_ofReal, hsecond, RCLike.ofReal_one]
  · have h := (hind hij).integral_fun_comp_mul_comp (f := id) (g := star)
      (ha i) (ha j) aestronglyMeasurable_id (by fun_prop)
    simpa only [Function.comp_def, id_eq, hmean, zero_mul, ite_eq_right hij] using
      h

/-- Sign-symmetric unit coordinates are self-biorthogonal. Over the complex field, only
invariance under negation is needed, rather than invariance under every rotation. The
unit bound makes the coordinates bounded tests for every conjugate exponent pair. -/
theorem integral_mul_star_eq_ite_of_identDistrib_neg [DecidableEq ι]
    [IsProbabilityMeasure μ]
    (hind : Pairwise fun i j ↦ IndepFun (a i) (a j) μ)
    (hsym : ∀ i, IdentDistrib (fun ω ↦ -a i ω) (a i) μ μ)
    (hunit : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ = 1) (i j : ι) :
    (∫ ω, a i ω * star (a j ω) ∂μ) = if i = j then 1 else 0 := by
  refine integral_mul_star_eq_ite_of_pairwise_indepFun hind
    (fun i ↦ (hsym i).aemeasurable_snd) ?_ ?_ i j
  · intro i
    have h := (hsym i).integral_eq
    rw [integral_neg, neg_eq_iff_add_eq_zero, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · intro i
    calc
      (∫ ω, ‖a i ω‖ ^ 2 ∂μ) = ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_congr_ae ((hunit i).mono fun ω hω ↦ by simp [hω])
      _ = 1 := by simp

end SelfBiorthogonal

end TauCeti

namespace ProbabilityTheory.Indep

variable {Ω E : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]

/-- If a σ-algebra `m₁` is independent of some `m₂` under a measure `μ` of infinite total mass,
then every `m₁`-measurable set has measure `0` or `∞`. Hence an integrable function that is almost
everywhere strongly `m₁`-measurable vanishes `μ`-almost everywhere. -/
theorem ae_eq_zero_of_measure_univ_eq_top (h : Indep m₁ m₂ μ) (hμ : μ Set.univ = ∞)
    {f : Ω → E} (hf : Integrable f μ) (hfm : AEStronglyMeasurable[m₁] f μ) : f =ᵐ[μ] 0 := by
  have hnull {t : Set Ω} (ht : MeasurableSet[m₁] t) (hfin : μ t < ∞) : μ t = 0 := by
    have htu := (Indep_iff _ _ _).1 h t Set.univ ht MeasurableSet.univ
    rw [Set.inter_univ, hμ] at htu
    by_contra h0
    exact hfin.ne (htu.trans (ENNReal.mul_top h0))
  have hf₀ : Integrable (hfm.mk f) μ := hf.congr hfm.ae_eq_mk
  -- The sets where `‖hfm.mk f‖ ≥ 1 / (n + 1)` are `m₁`-measurable and of finite measure.
  have hn (n : ℕ) : μ {x | 1 / (n + 1 : ℝ) ≤ ‖hfm.mk f x‖} = 0 :=
    hnull (hfm.stronglyMeasurable_mk.norm.measurable measurableSet_Ici)
      (hf₀.measure_norm_ge_lt_top (by positivity))
  refine hfm.ae_eq_mk.trans (ae_iff.2 (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hn)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
  exact Set.mem_iUnion.2 ⟨n, hn.le⟩

variable [NormedSpace ℝ E]

/-- Let `m₁` and `m₂` be independent sub-σ-algebras of the ambient σ-algebra. The integral over an
`m₁`-measurable set `A` of a function `f` that is almost everywhere strongly `m₂`-measurable
factorises: `∫_A f = μ.real A • ∫ f`. This is Mathlib's
`ProbabilityTheory.Indep.setIntegral_eq_smul` applied to the identity map into `(Ω, m₂)` and a
strongly measurable representative of `f`. -/
theorem setIntegral_eq_smul_of_aestronglyMeasurable (h : Indep m₁ m₂ μ) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m₁] A) {f : Ω → E}
    (hf : AEStronglyMeasurable[m₂] f μ) : ∫ x in A, f x ∂μ = μ.real A • ∫ x, f x ∂μ := by
  rw [integral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk), integral_congr_ae hf.ae_eq_mk]
  -- The target `(Ω, m₂)` of the identity map is not the ambient instance, so it is named.
  exact Indep.setIntegral_eq_smul (m𝓧 := m₂) (X := id) h₁ (by rwa [MeasurableSpace.comap_id])
    ⟨id, measurable_id'' h₂, .rfl⟩ hA hf.stronglyMeasurable_mk.aestronglyMeasurable

/-- Let `m₁` and `m₂` be sub-σ-algebras of the ambient σ-algebra that are independent under `μ`,
and let `m ≤ m₁`. Two integrable functions that are almost everywhere strongly `m₁`-measurable and
have the same integral over every `m`-measurable set have the same integral over every
`m ⊔ m₂`-measurable set. -/
theorem setIntegral_eq_of_measurableSet_sup (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) {f g : Ω → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfm : AEStronglyMeasurable[m₁] f μ) (hgm : AEStronglyMeasurable[m₁] g μ)
    (hfg : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) {s : Set Ω}
    (hs : MeasurableSet[m ⊔ m₂] s) : ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ := by
  -- The integral of `f - g` over an intersection `t ∩ u` with `t` in `m` and `u` in `m₂`
  -- factorises (`setIntegral_eq_smul_of_aestronglyMeasurable`) and so vanishes. These
  -- intersections form a π-system generating `m ⊔ m₂`, so the Dynkin argument
  -- `TauCeti.setIntegral_eq_zero_of_isPiSystem` extends the vanishing to all of `m ⊔ m₂`.
  -- The difference `f - g` has vanishing integral over every event of `m`.
  have hm0 (t : Set Ω) (ht : MeasurableSet[m] t) : ∫ x in t, (f - g) x ∂μ = 0 := by
    simp only [Pi.sub_apply, integral_sub hf.integrableOn hg.integrableOn, hfg t ht, sub_self]
  have hsup := TauCeti.setIntegral_eq_zero_of_isPiSystem (sup_le (hm.trans h₁) h₂)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m m₂)
    (MeasurableSpace.isPiSystem_inter_measurableSet m m₂) (hf.sub hg)
    (by rw [← setIntegral_univ]; exact hm0 _ MeasurableSet.univ) ?_ s hs
  · simpa only [Pi.sub_apply, integral_sub hf.integrableOn hg.integrableOn, sub_eq_zero] using hsup
  rintro _ ⟨t, u, ht, hu, rfl⟩
  have htΩ : MeasurableSet t := h₁ t (hm t ht)
  rw [Set.inter_comm, ← setIntegral_indicator htΩ,
    h.symm.setIntegral_eq_smul_of_aestronglyMeasurable h₂ h₁ hu
      ((hfm.sub hgm).indicator' (hm t ht)),
    integral_indicator htΩ, hm0 t ht, smul_zero]

end ProbabilityTheory.Indep
