/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.HeisenbergModel.Fock.Bargmann
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.HeisenbergModel.Fock.Monomials
import TauCeti.Analysis.SpecialFunctions.Gaussian.PointEvaluation

/-!
# The Hilbert space of entire functions

Write `|z|² = ∑ i, ‖z i‖²` on `ι → ℂ` and `μ = π^{-|ι|} dz` (`TauCeti.Fock.measure`). The
*Bargmann space* `ℬ` is the space of entire functions `F` on `ι → ℂ` with
`‖F‖²_ℬ = ∫ |F(z)|² exp (-|z|²) dμ(z) < ∞`. It is realised here as the subspace of
`L²(ν)`, for the Gaussian measure `ν = exp (-|z|²) μ` (`TauCeti.Fock.gaussianMeasure`), of the
classes that have an entire representative (`TauCeti.Fock.bargmannSpace`); the representative is
unique, as `ν` has a positive density. The inner product is
`⟨F, G⟩ = ∫ conj (F(z)) G(z) exp (-|z|²) dμ(z)`.

* *Point evaluations are bounded*: `|F(z)| ≤ ‖F‖_ℬ exp (|z|² / 2)`
  (`TauCeti.norm_sq_mul_exp_neg_sum_norm_sq_le_integral`).
* *`ℬ` is closed in `L²(ν)`, hence a Hilbert space.* If `F_n ∈ ℬ` converge in `L²(ν)` to `f`, the
  bound makes `F_n` uniformly Cauchy on each set `|z|² < R`, so `F_n` converges locally uniformly
  to a function `F`, which is entire (`TendstoUniformlyOn.differentiableOn`); a subsequence of
  `F_n` converges to `f` almost everywhere, so `f = F` almost everywhere.
* *The Bargmann map `𝔟` of the Fock space `𝓕(ε)` into `ℬ`* (`TauCeti.Fock.bargmannL2`) preserves
  inner products and has dense range, because the polynomials `𝔟 v_P = P` are dense in `ℬ`
  (`TauCeti.Fock.exists_integral_norm_sub_eval_sq_mul_exp_lt`). By the universal property of the
  completion, these two facts give the extension of `𝔟` to a unitary isomorphism of the completion
  of `𝓕(ε)` for its inner product onto `ℬ`, constructed in
  `TauCeti.Analysis.HeisenbergModel.Fock.Completion` (`TauCeti.Fock.bargmannUnitary`).

## Main definitions

* `TauCeti.Fock.gaussianMeasure`: the measure `exp (-|z|²) μ` on `ι → ℂ`.
* `TauCeti.Fock.bargmannSpace`: the classes in `L²(exp (-|z|²) μ)` with an entire representative.
* `TauCeti.Fock.BargmannSpace.of`: the element given by an entire function in `L²`.
* `TauCeti.Fock.BargmannSpace.evalCLM`: evaluation of the entire representative at a point.
* `TauCeti.Fock.bargmannL2`: the Bargmann map `𝓕(ε) → ℬ`.

## Main results

* `TauCeti.Fock.gaussianMeasure_absolutelyContinuous`,
  `TauCeti.Fock.absolutelyContinuous_gaussianMeasure`: the Gaussian measure and `μ` have the
  same null sets.
* `TauCeti.Fock.memLp_two_gaussianMeasure_iff`, `TauCeti.Fock.inner_gaussianMeasure_eq_integral`,
  `TauCeti.Fock.norm_sq_gaussianMeasure_eq_integral`: membership, inner product and norm in terms
  of a representative; `TauCeti.Fock.eq_of_ae_eq_gaussianMeasure`: the continuous representative
  is unique.
* `TauCeti.Fock.norm_le_norm_gaussianMeasure_mul_exp`: `|F(z)| ≤ ‖f‖ exp (|z|² / 2)` for the
  entire representative `F` of `f`.
* `TauCeti.Fock.isClosed_bargmannSpace`, and the instance `CompleteSpace (bargmannSpace ι)`.
* `TauCeti.Fock.BargmannSpace.representative`, `TauCeti.Fock.BargmannSpace.ext`,
  `TauCeti.Fock.BargmannSpace.evalCLM`: the entire representative, which determines the element,
  and evaluation at a point as a continuous linear functional of norm at most `exp (|z|² / 2)`.
* `TauCeti.Fock.memLp_two_bargmann`, `TauCeti.Fock.representative_bargmannL2`,
  `TauCeti.Fock.inner_bargmannL2`, `TauCeti.Fock.norm_bargmannL2_le`,
  `TauCeti.Fock.denseRange_bargmannL2`.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), the origin of these results. It is cited
  second-hand and was not consulted directly.
-/

public noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι]

/-! ### The Gaussian measure -/

variable (ι) in
/-- The Gaussian measure `exp (-|z|²) dμ(z)` on `ι → ℂ`, for `μ = π^{-|ι|} dz`. -/
def gaussianMeasure : Measure (ι → ℂ) :=
  (measure ι).withDensity fun z ↦ ENNReal.ofReal (Real.exp (-∑ i, ‖z i‖ ^ 2))

/-- The Gaussian measure is `μ` with density `exp (-|z|²)`. -/
theorem gaussianMeasure_def :
    gaussianMeasure ι =
      (measure ι).withDensity fun z ↦ ENNReal.ofReal (Real.exp (-∑ i, ‖z i‖ ^ 2)) := (rfl)

/-- The density of the Gaussian measure is measurable. -/
private theorem measurable_density :
    Measurable fun z : ι → ℂ ↦ ENNReal.ofReal (Real.exp (-∑ i, ‖z i‖ ^ 2)) := by
  fun_prop

/-- The Gaussian measure is absolutely continuous with respect to `μ`. -/
theorem gaussianMeasure_absolutelyContinuous : gaussianMeasure ι ≪ measure ι := by
  rw [gaussianMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- `μ` is absolutely continuous with respect to the Gaussian measure, whose density is
positive. -/
theorem absolutelyContinuous_gaussianMeasure : measure ι ≪ gaussianMeasure ι := by
  rw [gaussianMeasure_def]
  exact withDensity_absolutelyContinuous' measurable_density.aemeasurable
    (.of_forall fun _ ↦ by simp [Real.exp_pos])

/-- Integrals for the Gaussian measure: `∫ g dν = ∫ exp (-|z|²) g(z) dμ(z)`. -/
theorem integral_gaussianMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ι → ℂ) → E) :
    ∫ z, g z ∂gaussianMeasure ι = ∫ z, Real.exp (-∑ i, ‖z i‖ ^ 2) • g z ∂measure ι := by
  rw [gaussianMeasure_def, integral_withDensity_eq_integral_toReal_smul measurable_density
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Square integrability for the Gaussian measure**: an a.e. strongly measurable `F` lies in
`L²(exp (-|z|²) μ)` if and only if `|F(z)|² exp (-|z|²)` is integrable for `μ`. -/
theorem memLp_two_gaussianMeasure_iff {F : (ι → ℂ) → ℂ} (hF : AEStronglyMeasurable F (measure ι)) :
    MemLp F 2 (gaussianMeasure ι) ↔
      Integrable (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι) := by
  rw [memLp_two_iff_integrable_sq_norm (hF.mono_ac gaussianMeasure_absolutelyContinuous),
    gaussianMeasure_def, integrable_withDensity_iff_integrable_smul' measurable_density
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- **The inner product of `L²(exp (-|z|²) μ)` in terms of representatives**: if `f = F` and
`g = G` almost everywhere, then `⟨f, g⟩ = ∫ conj (F(z)) G(z) exp (-|z|²) dμ(z)`. -/
theorem inner_gaussianMeasure_eq_integral {f g : Lp ℂ 2 (gaussianMeasure ι)} {F G : (ι → ℂ) → ℂ}
    (hf : f =ᵐ[gaussianMeasure ι] F) (hg : g =ᵐ[gaussianMeasure ι] G) :
    ⟪f, g⟫_ℂ = ∫ z, conj (F z) * G z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι := by
  rw [L2.inner_def, integral_congr_ae (hf.mp (hg.mono fun z hgz hfz ↦ by rw [hfz, hgz])),
    integral_gaussianMeasure]
  simp only [RCLike.inner_apply', real_smul, mul_comm]

/-- **The norm of `L²(exp (-|z|²) μ)` in terms of a representative**: if `f = F` almost
everywhere, then `‖f‖² = ∫ |F(z)|² exp (-|z|²) dμ(z)`. -/
theorem norm_sq_gaussianMeasure_eq_integral {f : Lp ℂ 2 (gaussianMeasure ι)} {F : (ι → ℂ) → ℂ}
    (hf : f =ᵐ[gaussianMeasure ι] F) :
    ‖f‖ ^ 2 = ∫ z, ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_gaussianMeasure_eq_integral hf hf]
  simp only [conj_mul', ← ofReal_pow, ← ofReal_mul, integral_complex_ofReal,
    RCLike.re_to_complex, ofReal_re]

/-- **Point evaluations are bounded**: if `f ∈ L²(exp (-|z|²) μ)` is almost everywhere equal to an
entire function `F`, then `|F(z)| ≤ ‖f‖ exp (|z|² / 2)` for every `z`. -/
theorem norm_le_norm_gaussianMeasure_mul_exp {f : Lp ℂ 2 (gaussianMeasure ι)} {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hf : f =ᵐ[gaussianMeasure ι] F) (z : ι → ℂ) :
    ‖F z‖ ≤ ‖f‖ * Real.exp ((∑ i, ‖z i‖ ^ 2) / 2) := by
  have h2 := (memLp_two_gaussianMeasure_iff hF.continuous.aestronglyMeasurable).1
    ((Lp.memLp f).ae_eq hf)
  have h := norm_sq_mul_exp_neg_sum_norm_sq_le_integral hF (integrable_measure_iff.1 h2) z
  rw [← measure_def, ← norm_sq_gaussianMeasure_eq_integral hf] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  -- `exp (-|z|²) exp (|z|² / 2)² = 1`.
  have he : Real.exp (-∑ i, ‖z i‖ ^ 2) * Real.exp ((∑ i, ‖z i‖ ^ 2) / 2) ^ 2 = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  calc ‖F z‖ ^ 2 = ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) *
        Real.exp ((∑ i, ‖z i‖ ^ 2) / 2) ^ 2 := by rw [mul_assoc, he, mul_one]
    _ ≤ (‖f‖ * Real.exp ((∑ i, ‖z i‖ ^ 2) / 2)) ^ 2 := by
        rw [mul_pow]
        gcongr

/-! ### The Bargmann space -/

variable (ι) in
/-- The *Bargmann space* `ℬ`: the classes in `L²(exp (-|z|²) μ)`, for `μ = π^{-|ι|} dz`, that
have an entire representative. With the inner product of `L²`, it is a Hilbert space
(`TauCeti.Fock.isClosed_bargmannSpace`). -/
def bargmannSpace : Submodule ℂ (Lp ℂ 2 (gaussianMeasure ι)) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, Differentiable ℂ F ∧ f =ᵐ[gaussianMeasure ι] F}
  add_mem' := by
    rintro f g ⟨F, hF, hfF⟩ ⟨G, hG, hgG⟩
    exact ⟨F + G, hF.add hG, (Lp.coeFn_add f g).trans (hfF.add hgG)⟩
  zero_mem' := ⟨0, differentiable_const 0, Lp.coeFn_zero ..⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hfF⟩
    exact ⟨c • F, hF.const_smul c, (Lp.coeFn_smul c f).trans (hfF.const_smul c)⟩

/-- A class `f ∈ L²(exp (-|z|²) μ)` lies in the Bargmann space if and only if it is almost
everywhere equal to an entire function. -/
@[simp]
theorem mem_bargmannSpace_iff {f : Lp ℂ 2 (gaussianMeasure ι)} :
    f ∈ bargmannSpace ι ↔
      ∃ F : (ι → ℂ) → ℂ, Differentiable ℂ F ∧ f =ᵐ[gaussianMeasure ι] F := Iff.rfl

/-- **The continuous representative is unique**: continuous functions on `ι → ℂ` that agree
almost everywhere for `exp (-|z|²) μ` are equal. -/
theorem eq_of_ae_eq_gaussianMeasure {F G : (ι → ℂ) → ℂ} (hF : Continuous F) (hG : Continuous G)
    (h : F =ᵐ[gaussianMeasure ι] G) : F = G := by
  exact (hF.ae_eq_iff_eq (measure ι) hG).1 (absolutelyContinuous_gaussianMeasure.ae_eq h)

/-- The entire representatives `F n` of a Cauchy sequence in `L²(exp (-|z|²) μ)` converge
pointwise to an entire function, uniformly on each set `|z|² < R`. -/
private theorem exists_differentiable_tendsto {f : ℕ → Lp ℂ 2 (gaussianMeasure ι)}
    {F : ℕ → (ι → ℂ) → ℂ} (hF : ∀ n, Differentiable ℂ (F n))
    (hfF : ∀ n, f n =ᵐ[gaussianMeasure ι] F n) (hf : CauchySeq f) :
    ∃ G : (ι → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ z, Tendsto (fun n ↦ F n z) atTop (𝓝 (G z)) := by
  set S : ℝ → Set (ι → ℂ) := fun R ↦ {z | ∑ i, ‖z i‖ ^ 2 < R}
  have hS (z : ι → ℂ) : z ∈ S (∑ i, ‖z i‖ ^ 2 + 1) := by simp [S]
  have hSo (R : ℝ) : IsOpen (S R) := isOpen_lt (by fun_prop) continuous_const
  -- On `|z|² < R`, `|F m z - F n z| ≤ ‖f m - f n‖ exp (R / 2)`.
  have hU (R : ℝ) : UniformCauchySeqOn F atTop (S R) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf (δ / Real.exp (R / 2)) (by positivity)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have h := norm_le_norm_gaussianMeasure_mul_exp ((hF m).sub (hF n))
      ((Lp.coeFn_sub (f m) (f n)).trans ((hfF m).sub (hfF n))) z
    have hR : Real.exp ((∑ i, ‖z i‖ ^ 2) / 2) ≤ Real.exp (R / 2) := by
      gcongr
      exact (Set.mem_ofPred.1 hz).le
    rw [dist_eq_norm]
    calc ‖F m z - F n z‖ ≤ ‖f m - f n‖ * Real.exp (R / 2) :=
          h.trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
      _ < δ / Real.exp (R / 2) * Real.exp (R / 2) := by
          gcongr
          simpa [dist_eq_norm] using hN m hm n hn
      _ = δ := div_mul_cancel₀ δ (Real.exp_pos _).ne'
  have hlim (z : ι → ℂ) := ((hU _).cauchySeq (hS z)).tendsto_limUnder
  refine ⟨fun z ↦ limUnder atTop fun n ↦ F n z, fun z ↦ ?_, hlim⟩
  set R := ∑ i, ‖z i‖ ^ 2 + 1
  have hd := ((hU R).tendstoUniformlyOn_of_tendsto fun x _ ↦ hlim x).differentiableOn
    (.of_forall fun n ↦ (hF n).differentiableOn) (hSo R)
  exact hd.differentiableAt ((hSo R).mem_nhds (hS z))

/-- **The Bargmann space is closed in `L²(exp (-|z|²) μ)`**: an `L²` limit of entire functions is
almost everywhere equal to an entire function. -/
theorem isClosed_bargmannSpace :
    IsClosed (bargmannSpace ι : Set (Lp ℂ 2 (gaussianMeasure ι))) := by
  refine isSeqClosed_iff_isClosed.1 fun f g hf hfg ↦ ?_
  choose F hF hfF using hf
  obtain ⟨G, hG, hlim⟩ := exists_differentiable_tendsto hF hfF hfg.cauchySeq
  refine ⟨G, hG, ?_⟩
  -- A subsequence of `f n` converges to `g` almost everywhere.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have hall : ∀ᵐ z ∂gaussianMeasure ι, ∀ k, f (ns k) z = F (ns k) z :=
    ae_all_iff.2 fun k ↦ hfF (ns k)
  filter_upwards [hae, hall] with z hz hk
  simp only [hk] at hz
  exact tendsto_nhds_unique hz ((hlim z).comp hns.tendsto_atTop)

/-- **The Bargmann space is a Hilbert space.** -/
instance : CompleteSpace (bargmannSpace ι) :=
  isClosed_bargmannSpace.completeSpace_coe

namespace BargmannSpace

/-- The entire representative of an element of the Bargmann space. It is unique
(`TauCeti.Fock.BargmannSpace.representative_eq_of_ae_eq`). -/
def representative (f : bargmannSpace ι) : (ι → ℂ) → ℂ :=
  (mem_bargmannSpace_iff.1 f.property).choose

/-- The representative is entire. -/
theorem differentiable_representative (f : bargmannSpace ι) :
    Differentiable ℂ (representative f) :=
  (mem_bargmannSpace_iff.1 f.property).choose_spec.1

/-- The representative represents the class. -/
theorem coeFn_ae_eq_representative (f : bargmannSpace ι) :
    ((f : Lp ℂ 2 (gaussianMeasure ι)) : (ι → ℂ) → ℂ) =ᵐ[gaussianMeasure ι] representative f :=
  (mem_bargmannSpace_iff.1 f.property).choose_spec.2

/-- Every entire function representing `f` is the chosen representative. -/
theorem representative_eq_of_ae_eq {f : bargmannSpace ι} {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F)
    (h : ((f : Lp ℂ 2 (gaussianMeasure ι)) : (ι → ℂ) → ℂ) =ᵐ[gaussianMeasure ι] F) :
    representative f = F :=
  eq_of_ae_eq_gaussianMeasure (differentiable_representative f).continuous hF.continuous
    ((coeFn_ae_eq_representative f).symm.trans h)

/-- Elements of the Bargmann space are determined by their entire representatives. -/
@[ext]
theorem ext {f g : bargmannSpace ι} (h : representative f = representative g) : f = g :=
  Subtype.ext <| Lp.ext <|
    (coeFn_ae_eq_representative f).trans (h ▸ (coeFn_ae_eq_representative g).symm)

/-- **Point evaluations are bounded**: `|F(z)| ≤ ‖F‖_ℬ exp (|z|² / 2)` for the representative
`F` of an element of the Bargmann space. -/
theorem norm_representative_le (f : bargmannSpace ι) (z : ι → ℂ) :
    ‖representative f z‖ ≤ ‖f‖ * Real.exp ((∑ i, ‖z i‖ ^ 2) / 2) :=
  norm_le_norm_gaussianMeasure_mul_exp (differentiable_representative f)
    (coeFn_ae_eq_representative f) z

/-- The element of the Bargmann space given by an entire function `F` in
`L²(exp (-|z|²) μ)`. -/
def of (F : (ι → ℂ) → ℂ) (hF : Differentiable ℂ F) (hm : MemLp F 2 (gaussianMeasure ι)) :
    bargmannSpace ι :=
  ⟨hm.toLp F, F, hF, hm.coeFn_toLp⟩

/-- The class `of F hF hm` is almost everywhere equal to `F`. -/
theorem coeFn_of (F : (ι → ℂ) → ℂ) (hF : Differentiable ℂ F)
    (hm : MemLp F 2 (gaussianMeasure ι)) :
    ((of F hF hm : Lp ℂ 2 (gaussianMeasure ι)) : (ι → ℂ) → ℂ) =ᵐ[gaussianMeasure ι] F :=
  hm.coeFn_toLp

/-- The norm of `of F hF hm` is the `L²(exp (-|z|²) μ)` norm of `F`. -/
theorem norm_of (F : (ι → ℂ) → ℂ) (hF : Differentiable ℂ F)
    (hm : MemLp F 2 (gaussianMeasure ι)) :
    ‖of F hF hm‖ = (eLpNorm F 2 (gaussianMeasure ι)).toReal :=
  Lp.norm_toLp F hm

/-- The representative of `of F hF hm` is `F`. -/
@[simp]
theorem representative_of (F : (ι → ℂ) → ℂ) (hF : Differentiable ℂ F)
    (hm : MemLp F 2 (gaussianMeasure ι)) : representative (of F hF hm) = F :=
  representative_eq_of_ae_eq hF (coeFn_of F hF hm)

/-- The representative of `0` is `0`. -/
@[simp]
theorem representative_zero : representative (0 : bargmannSpace ι) = 0 :=
  representative_eq_of_ae_eq (differentiable_const 0) <| by
    rw [Submodule.coe_zero]
    exact Lp.coeFn_zero ..

/-- The representative of a sum is the sum of the representatives. -/
@[simp]
theorem representative_add (f g : bargmannSpace ι) :
    representative (f + g) = representative f + representative g :=
  representative_eq_of_ae_eq ((differentiable_representative f).add
    (differentiable_representative g)) <| by
    rw [Submodule.coe_add]
    exact (Lp.coeFn_add _ _).trans
      ((coeFn_ae_eq_representative f).add (coeFn_ae_eq_representative g))

/-- The representative of a negation is the negation of the representative. -/
@[simp]
theorem representative_neg (f : bargmannSpace ι) :
    representative (-f) = -representative f :=
  representative_eq_of_ae_eq (differentiable_representative f).neg <| by
    rw [Submodule.coe_neg]
    exact (Lp.coeFn_neg _).trans (coeFn_ae_eq_representative f).neg

/-- The representative of a difference is the difference of the representatives. -/
@[simp]
theorem representative_sub (f g : bargmannSpace ι) :
    representative (f - g) = representative f - representative g := by
  simp [sub_eq_add_neg]

/-- The representative of a multiple is the multiple of the representative. -/
@[simp]
theorem representative_smul (c : ℂ) (f : bargmannSpace ι) :
    representative (c • f) = c • representative f :=
  representative_eq_of_ae_eq ((differentiable_representative f).const_smul c) <| by
    rw [Submodule.coe_smul]
    exact (Lp.coeFn_smul _ _).trans ((coeFn_ae_eq_representative f).const_smul c)

/-- Evaluation at `z` of the entire representative, a continuous linear functional on the
Bargmann space of norm at most `exp (|z|² / 2)`. -/
def evalCLM (z : ι → ℂ) : bargmannSpace ι →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := representative f z
      map_add' f g := congrFun (representative_add f g) z
      map_smul' c f := congrFun (representative_smul c f) z }
    (Real.exp ((∑ i, ‖z i‖ ^ 2) / 2)) fun f ↦ by
      rw [mul_comm]
      exact norm_representative_le f z

/-- `evalCLM z f` is the value at `z` of the entire representative of `f`. -/
@[simp]
theorem evalCLM_apply (z : ι → ℂ) (f : bargmannSpace ι) : evalCLM z f = representative f z := by
  simp [evalCLM]

end BargmannSpace

/-! ### The Bargmann map into the Bargmann space -/

variable [DecidableEq ι] {ε : ι → ℤˣ}

/-- The Bargmann transform of a Fock vector lies in `L²(exp (-|z|²) μ)`. -/
theorem memLp_two_bargmann (v : FockSpace ε) : MemLp (bargmann ε v) 2 (gaussianMeasure ι) :=
  (memLp_two_gaussianMeasure_iff (differentiable_bargmann v).continuous.aestronglyMeasurable).2
    (integrable_norm_bargmann_sq_mul_exp v)

variable (ε) in
/-- The Bargmann map `𝔟 : 𝓕(ε) → ℬ`, `(𝔟 v)(z) = exp (|z|² / 2) v(ζ(z))`, with values in the
Bargmann space. -/
def bargmannL2 : FockSpace ε →ₗ[ℂ] bargmannSpace ι where
  toFun v := BargmannSpace.of (bargmann ε v) (differentiable_bargmann v) (memLp_two_bargmann v)
  map_add' v w := BargmannSpace.ext <| by simp only [BargmannSpace.representative_of,
    BargmannSpace.representative_add, map_add]
  map_smul' c v := BargmannSpace.ext <| by simp only [BargmannSpace.representative_of,
    BargmannSpace.representative_smul, map_smul, RingHom.id_apply]

/-- The representative of `𝔟 v ∈ ℬ` is the function `𝔟 v`. -/
@[simp]
theorem representative_bargmannL2 (v : FockSpace ε) :
    BargmannSpace.representative (bargmannL2 ε v) = bargmann ε v :=
  BargmannSpace.representative_of _ (differentiable_bargmann v) (memLp_two_bargmann v)

/-- The class `𝔟 v ∈ ℬ` is represented by the function `𝔟 v`. -/
theorem coe_bargmannL2_ae_eq (v : FockSpace ε) :
    ((bargmannL2 ε v : bargmannSpace ι) : (ι → ℂ) → ℂ) =ᵐ[gaussianMeasure ι] bargmann ε v :=
  BargmannSpace.coeFn_of _ (differentiable_bargmann v) (memLp_two_bargmann v)

/-- **The Bargmann map preserves inner products**: `⟨𝔟 v, 𝔟 w⟩_ℬ = ⟨v, w⟩`. -/
theorem inner_bargmannL2 (v w : FockSpace ε) :
    ⟪bargmannL2 ε v, bargmannL2 ε w⟫_ℂ = ReproducingModel.innerSL v w := by
  rw [Submodule.coe_inner,
    inner_gaussianMeasure_eq_integral (coe_bargmannL2_ae_eq v) (coe_bargmannL2_ae_eq w),
    innerSL_eq_integral_bargmann]

/-- **The norm of `ℬ` is bounded by the norm of the Fock space**: `‖𝔟 v‖_ℬ ≤ ‖v‖`. -/
theorem norm_bargmannL2_le (v : FockSpace ε) : ‖bargmannL2 ε v‖ ≤ ‖v‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← Submodule.norm_coe, norm_sq_gaussianMeasure_eq_integral (coe_bargmannL2_ae_eq v)]
  exact integral_norm_bargmann_sq_mul_exp_le v

/-- **The Bargmann map has dense range in `ℬ`**: the polynomials `𝔟 v_P = P` are dense. -/
theorem denseRange_bargmannL2 : DenseRange (bargmannL2 (ι := ι) ε) := by
  refine Metric.denseRange_iff.2 fun f δ hδ ↦ ?_
  obtain ⟨F, hF, hfF⟩ := mem_bargmannSpace_iff.1 f.property
  have h2 := (memLp_two_gaussianMeasure_iff hF.continuous.aestronglyMeasurable).1
    ((Lp.memLp _).ae_eq hfF)
  obtain ⟨P, -, hP⟩ := exists_integral_norm_sub_eval_sq_mul_exp_lt hF h2 (pow_pos hδ 2)
  refine ⟨polyVector ε P, ?_⟩
  have hae : ((f - bargmannL2 ε (polyVector ε P) : bargmannSpace ι) : (ι → ℂ) → ℂ)
      =ᵐ[gaussianMeasure ι] fun z ↦ F z - MvPolynomial.eval z P := by
    filter_upwards [Lp.coeFn_sub (f : Lp ℂ 2 (gaussianMeasure ι)) (bargmannL2 ε (polyVector ε P)),
      hfF, coe_bargmannL2_ae_eq (polyVector ε P)] with z h h₁ h₂
    simp only [Submodule.coe_sub, h, Pi.sub_apply, h₁, h₂, bargmann_polyVector]
  rw [dist_eq_norm, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero, ← Submodule.norm_coe,
    norm_sq_gaussianMeasure_eq_integral hae]
  exact hP

end TauCeti.Fock
