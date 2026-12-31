/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry

import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.Independence.PhaseContraction

/-!
# Random norms after multiplication by independent units

Let `g` be a field-symmetric coefficient law, that is, a law on `𝕜` invariant under
multiplication by every scalar of norm one, and let `u` be a law of scalars of norm one.
Multiplying independent `g`-distributed coefficients `zᵢ` by independent `u`-distributed
coefficients `wᵢ` does not change their joint law
(`ProbabilityTheory.iIndepFun.randomize_joint`). Conditioning on the `zᵢ` then expresses the
random norm with law `g` as an iterated norm:
`lawNorm g p y` is the `Lᵖ(g)` norm of `z ↦ lawNorm u p (fun i ↦ zᵢ • yᵢ)`
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_smul`). This holds at every exponent,
including `p = ∞`, and for every finite family of vectors in a normed space. The integrand
depends measurably on the coefficients (`MeasureTheory.Measure.measurable_lawNorm_smul`), also when
these are measurable functions on another measure space
(`MeasureTheory.Measure.aestronglyMeasurable_lawNorm_smul`).

More generally, one unit may be shared by all coordinates in a fiber of a map `σ : ι → κ`.
Then the inner random norm is that of the tuple of fiber sums `∑ i with σ i = j, zᵢ • yᵢ`
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_sum_fiber`). This lets estimates for sums
with distinct terms absorb tuples with repeated terms, such as repeated operators.

Typical choices are a standard real or complex Gaussian law for `g` and the law of a uniform
sign or a uniform phase for `u`. The identity lets estimates for unit coefficients, applied for
each fixed value of the `zᵢ`, be integrated into estimates for Gaussian coefficients.

The same conditioning identity holds for independent field-symmetric vector summands with
different laws, with one arbitrary reference summand
(`ProbabilityTheory.iIndepFun.eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne`). It transfers
deterministic unit-coefficient estimates to sums of independent symmetric vectors.

For a field-symmetric law `g` and `1 ≤ p ≤ ∞`, the contraction principle follows: multiplying
the vectors by scalars of norm at most `M` multiplies the random norm by at most `M`
(`MeasureTheory.Measure.lawNorm_smul_le_of_forall_norm_le`). In particular, the random norm of
a weighted tuple is monotone in the modulus of each weight
(`MeasureTheory.Measure.lawNorm_smul_mono`), and scalar functions in the ball of radius `M` of `L^∞`
multiply the random norm by at most `M` almost everywhere
(`MeasureTheory.Measure.eLpNorm_top_lawNorm_smul_le`). Combined with conditioning, the contraction
principle bounds the random norm with law `g` of a weighted tuple `aᵢ • yᵢ` by the `Lᵖ(g)` norm of
the weighted maximum `maxᵢ |zᵢ aᵢ|` times the random norm of `y` with a field-symmetric unit law
(`MeasureTheory.Measure.lawNorm_smul_le_eLpNorm_mul_lawNorm`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8, §7.1, pp. 66–68, and §8.1.a, pp. 165–167.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- Conditioning on field-symmetric coefficients, with one unit for each fiber of a map
`σ : ι → κ`: the random norm with a field-symmetric law `g` is the `Lᵖ(g)` norm of the random
norms, with an almost surely unimodular law `u`, of the tuples indexed by `κ` whose `j`-th entry
is the sum of the rescaled vectors `zᵢ • yᵢ` over the fiber `σ i = j`. -/
theorem lawNorm_eq_eLpNorm_lawNorm_sum_fiber {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hg : TauCeti.SymmetricLaw 𝕜 id g) (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (σ : ι → κ) (y : ι → E) :
    lawNorm g p y = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm u p (fun j ↦ ∑ i with σ i = j, z i • y i))
      p (Measure.pi fun _ : ι ↦ g) := by
  set P := (Measure.pi fun _ : ι ↦ g).prod (Measure.pi fun _ : κ ↦ u)
  have hfst (i : ι) : MeasurePreserving (fun ω : (ι → 𝕜) × (κ → 𝕜) ↦ ω.1 i) P g :=
    (measurePreserving_eval _ i).comp measurePreserving_fst
  have hsnd (j : κ) : MeasurePreserving (fun ω : (ι → 𝕜) × (κ → 𝕜) ↦ ω.2 j) P u :=
    (measurePreserving_eval _ j).comp measurePreserving_snd
  -- The `g`-coordinates on the product space are independent and field-symmetric.
  have hind : iIndepFun (fun i (ω : (ι → 𝕜) × (κ → 𝕜)) ↦ ω.1 i) P :=
    (iIndepFun_iff_hasLaw_pi_pi fun i ↦ (hfst i).hasLaw).2 measurePreserving_fst.hasLaw
  have hsym (i : ι) : TauCeti.SymmetricLaw 𝕜 (fun ω : (ι → 𝕜) × (κ → 𝕜) ↦ ω.1 i) P :=
    hg.of_identDistrib ((hfst i).hasLaw.identDistrib (MeasurePreserving.id g).hasLaw)
  -- The units attached to the fibers are independent of the `g`-coordinates.
  have hindU : IndepFun (fun (ω : (ι → 𝕜) × (κ → 𝕜)) (i : ι) ↦ ω.2 (σ i)) (fun ω ↦ ω.1) P :=
    (indepFun_prod (X := id) (Y := fun (w : κ → 𝕜) (i : ι) ↦ w (σ i)) measurable_id
      (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))).symm
  have hrand := hind.randomize_joint (U := fun i ω ↦ ω.2 (σ i)) hsym hindU
    (fun i ↦ (hsnd (σ i)).measurable.aemeasurable)
    fun i ↦ (hsnd (σ i)).quasiMeasurePreserving.ae hu
  -- Compare the norms of the two random sums through their common law.
  have hΦ : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • y i := by fun_prop
  have hlaw := (hrand.comp hΦ.norm.measurable).eLpNorm_eq p
  simp only [Function.comp_def] at hlaw
  rw [eLpNorm_norm _ (by fun_prop), eLpNorm_norm _ (by fun_prop)] at hlaw
  rw [lawNorm_def, ← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable
    (measurePreserving_fst (μ := Measure.pi fun _ : ι ↦ g) (ν := Measure.pi fun _ : κ ↦ u)),
    Function.comp_def, ← hlaw,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (by fun_prop)]
  -- Collect the summands of each fiber under the unit of that fiber.
  have hsum (z : ι → 𝕜) (w : κ → 𝕜) :
      ∑ i, (w (σ i) * z i) • y i = ∑ j, w j • ∑ i with σ i = j, z i • y i := by
    rw [← Finset.sum_fiberwise Finset.univ σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.1 hi).2, mul_smul]
  simp only [lawNorm_def, smul_eq_mul, hsum]

/-- Conditioning on field-symmetric coefficients: the random norm with a field-symmetric law
`g` is the `Lᵖ(g)` norm of the random norms, with an almost surely unimodular law `u`, of the
tuples rescaled by the `g`-coefficients. -/
theorem lawNorm_eq_eLpNorm_lawNorm_smul (hg : TauCeti.SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (y : ι → E) :
    lawNorm g p y = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm u p (fun i ↦ z i • y i)) p
      (Measure.pi fun _ : ι ↦ g) := by
  classical
  simpa [Finset.sum_filter] using lawNorm_eq_eLpNorm_lawNorm_sum_fiber (p := p) hg hu id y

omit [IsProbabilityMeasure u] in
/-- The `u`-random norms of a tuple rescaled by scalar coefficients depend measurably on
those coefficients. -/
theorem measurable_lawNorm_smul [SigmaFinite u] (y : ι → E) :
    Measurable fun z : ι → 𝕜 ↦ lawNorm u p (fun i ↦ z i • y i) := by
  have hf : Measurable fun zw : (ι → 𝕜) × (ι → 𝕜) ↦ ‖∑ i, zw.2 i • zw.1 i • y i‖ₑ :=
    (by fun_prop : Continuous fun zw : (ι → 𝕜) × (ι → 𝕜) ↦ ‖∑ i, zw.2 i • zw.1 i • y i‖ₑ).measurable
  convert hf.eLpNorm_prod_right (p := p) (ν := Measure.pi fun _ : ι ↦ u) using 1
  funext z
  rw [lawNorm_def, eLpNorm_eNorm _ (by fun_prop)]

omit [IsProbabilityMeasure u] in
/-- The `u`-random norms of a tuple rescaled by almost everywhere measurable scalar functions form
an almost everywhere strongly measurable function. -/
theorem aestronglyMeasurable_lawNorm_smul [SigmaFinite u] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ι → Ω → 𝕜} (hf : ∀ i, AEMeasurable (f i) μ) (y : ι → E) :
    AEStronglyMeasurable (fun t ↦ lawNorm u p (fun i ↦ f i t • y i)) μ :=
  ((measurable_lawNorm_smul y).comp_aemeasurable (AEMeasurable.of_eval hf)).aestronglyMeasurable

/-- **Contraction principle.** For a field-symmetric coefficient law `g` and `1 ≤ p ≤ ∞`,
multiplying the vectors of a tuple by scalars of norm at most `M` multiplies the random norm
by at most `M`. No moment of `g` is needed. -/
theorem lawNorm_smul_le_of_forall_norm_le (hg : TauCeti.SymmetricLaw 𝕜 id g) (hp : 1 ≤ p)
    {a : ι → 𝕜} {M : ℝ≥0} (ha : ∀ i, ‖a i‖ ≤ M) (y : ι → E) :
    lawNorm g p (a • y) ≤ M * lawNorm g p y := by
  borelize E
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp [lawNorm_of_isEmpty]
  -- The summands `zᵢ • yᵢ` are independent and field-symmetric under the product law.
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i • y i) (Measure.pi fun _ : ι ↦ g) :=
    (iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id).comp
      (fun i (c : 𝕜) ↦ c • y i) fun _ ↦ by fun_prop
  have hsym (i : ι) (c : 𝕜) (hc : ‖c‖ = 1) : IdentDistrib (fun z : ι → 𝕜 ↦ c • z i • y i)
      (fun z ↦ z i • y i) (Measure.pi fun _ : ι ↦ g) (Measure.pi fun _ : ι ↦ g) := by
    have hcoord : IdentDistrib (fun z : ι → 𝕜 ↦ z i) id (Measure.pi fun _ : ι ↦ g) g :=
      (measurePreserving_eval _ i).hasLaw.identDistrib (MeasurePreserving.id g).hasLaw
    have h := TauCeti.symmetricLaw_iff.1 (TauCeti.SymmetricLaw.of_identDistrib hcoord hg) c hc
    simpa only [Function.comp_def, smul_assoc] using h.comp (measurable_smul_const (y i))
  have heq : (fun z : ι → 𝕜 ↦ ∑ i, z i • (a • y) i) = fun z ↦ ∑ i, a i • z i • y i :=
    funext fun z ↦ Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply', smul_comm]
  rw [lawNorm_def, lawNorm_def, heq]
  exact hind.eLpNorm_sum_smul_le_of_phase_invariant_except_one
    (fun i ↦ (by fun_prop : Continuous fun z : ι → 𝕜 ↦ z i • y i).aestronglyMeasurable) j
    (fun i _ ↦ hsym i) ha hp

/-- **Contraction with bounded function coefficients.** For a field-symmetric coefficient law `g`
and `1 ≤ p ≤ ∞`, multiplying the vectors of a tuple by scalar functions with `L^∞` seminorm at most
`M` gives a function of random norms with `L^∞` seminorm at most `M` times the random norm of the
tuple. No moment of `g` is needed. -/
theorem eLpNorm_top_lawNorm_smul_le (hg : TauCeti.SymmetricLaw 𝕜 id g) (hp : 1 ≤ p) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {f : ι → Ω → 𝕜} {M : ℝ≥0}
    (hf : ∀ i, eLpNorm (f i) ∞ μ ≤ M) (y : ι → E) :
    eLpNorm (fun t ↦ lawNorm g p (fun i ↦ f i t • y i)) ∞ μ ≤ M * lawNorm g p y := by
  have hfm (i : ι) : AEStronglyMeasurable (f i) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top (hf i))
  have hbd (i : ι) : ∀ᵐ t ∂μ, ‖f i t‖ ≤ M := by
    have h := hf i
    rw [eLpNorm_exponent_top (hfm i)] at h
    filter_upwards [ae_le_eLpNormEssSup (f := f i) (μ := μ)] with t ht
    rw [← coe_nnNorm, NNReal.coe_le_coe, ← ENNReal.coe_le_coe, ← eNorm_eq_nnNorm]
    exact ht.trans h
  rw [eLpNorm_exponent_top (aestronglyMeasurable_lawNorm_smul (fun i ↦ (hfm i).aemeasurable) y)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_all_iff.2 hbd] with t ht
  rw [eNorm_eq_self]
  exact lawNorm_smul_le_of_forall_norm_le hg hp ht y

/-- For a field-symmetric coefficient law and `1 ≤ p ≤ ∞`, the random norm of a weighted tuple
is monotone in the modulus of each weight. Zero weights are allowed, and no moment of `g` is
needed. -/
theorem lawNorm_smul_mono (hg : TauCeti.SymmetricLaw 𝕜 id g) (hp : 1 ≤ p)
    {a b : ι → 𝕜} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) (y : ι → E) :
    lawNorm g p (a • y) ≤ lawNorm g p (b • y) := by
  have h : a • y = (a / b) • b • y := by
    funext i
    by_cases hb : b i = 0
    · have ha : a i = 0 := norm_le_zero_iff.mp (by simpa [hb] using hab i)
      simp [ha, hb]
    · simp [smul_smul, hb]
  rw [h]
  simpa using lawNorm_smul_le_of_forall_norm_le hg hp (M := 1) (a := a / b)
    (fun i ↦ by simpa using div_le_one_of_le₀ (hab i) (norm_nonneg _)) (b • y)

/-- **Contraction with random coefficients.** For a field-symmetric coefficient law `g`, a
field-symmetric law `u` of scalars of norm one and `1 ≤ p ≤ ∞`, the `g`-random norm of a
weighted tuple `aᵢ • yᵢ` is at most the `Lᵖ(g)` norm of the weighted maximum `maxᵢ |zᵢ aᵢ|`
times the `u`-random norm of `y`. No moment of `g` is needed. -/
theorem lawNorm_smul_le_eLpNorm_mul_lawNorm (hg : TauCeti.SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (hus : TauCeti.SymmetricLaw 𝕜 id u) (hp : 1 ≤ p) (a : ι → 𝕜)
    (y : ι → E) :
    lawNorm g p (a • y) ≤
      eLpNorm (fun z : ι → 𝕜 ↦ WithLp.toLp ∞ (z * a)) p (Measure.pi fun _ ↦ g) *
        lawNorm u p y := by
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hg hu, mul_comm]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (measurable_lawNorm_smul _).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hza : (fun i ↦ z i • (a • y) i) = (z * a) • y := by
    funext i
    simp only [Pi.smul_apply', Pi.mul_apply, smul_smul]
  rw [eNorm_eq_self, hza]
  have hle (i : ι) : ‖(z * a) i‖ ≤ (‖WithLp.toLp ∞ (z * a)‖₊ : ℝ) := by
    simpa only [PiLp.toLp_apply, coe_nnNorm] using PiLp.norm_apply_le (WithLp.toLp ∞ (z * a)) i
  exact (lawNorm_smul_le_of_forall_norm_le hus hp hle y).trans_eq (mul_comm _ _)

end MeasureTheory.Measure

namespace ProbabilityTheory.iIndepFun

variable {𝕜 Ω E ι : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] {μ : Measure Ω} {Z : ι → Ω → E}
  {u : Measure 𝕜} [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- Independent summands, field-symmetric except possibly at `j`, have the same extended
seminorm after inserting fresh unimodular coefficients and conditioning on the summands.
This includes the essential supremum; the coefficient law need not be symmetric. -/
theorem eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ u.lawNorm p (fun i ↦ Z i ω)) p μ =
      eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  have := hi.isProbabilityMeasure
  have hF := TauCeti.aestronglyMeasurable_sum_smul_prod
    (fun i (a : ι → 𝕜) ↦ a i) Z
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) hZ
    (μ := Measure.pi fun _ : ι ↦ u)
  have hsum := Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ ↦ hZ i)
  by_cases hp : p = 0
  · simp only [hp, Measure.lawNorm_def]
    rw [eLpNorm_exponent_zero hF.eLpNorm_prod_left, eLpNorm_exponent_zero hsum]
  have hunit : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ u), ∀ i, ‖a i‖ = 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ u) i).quasiMeasurePreserving.ae hu
  simp_rw [Measure.lawNorm_def]
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF]
  have heq : (fun a : ι → 𝕜 ↦ eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ) =ᵐ[
      Measure.pi fun _ : ι ↦ u] fun _ ↦ eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
    filter_upwards [hunit] with a ha
    exact hi.eLpNorm_sum_smul_eq_of_phase_invariant_except_one hZ j
      (fun i hij ↦ TauCeti.symmetricLaw_iff.mp (hs i hij)) ha p
  rw [eLpNorm_congr_ae heq]
  simpa using eLpNorm_const (eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ) hp
    (IsProbabilityMeasure.ne_zero (Measure.pi fun _ : ι ↦ u))

/-- Independent field-symmetric summands have the same extended seminorm after inserting
fresh unimodular coefficients and conditioning on the summands. This includes the essential
supremum and empty families; the coefficient law need not be symmetric. -/
theorem eLpNorm_lawNorm_eq_eLpNorm_sum (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ u.lawNorm p (fun i ↦ Z i ω)) p μ =
      eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨j⟩ := hι
    exact hi.eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne hZ j (fun i _ ↦ hs i) hu

end ProbabilityTheory.iIndepFun
