/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.Determinantal.Kernel
public import TauCeti.Probability.RandomMeasure.Intensity
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Determinantal.KernelMatrix

/-!
# Determinantal point processes

A point process `N : Ω → PointMeasure S` on a probability space `(Ω, P)` is determinantal with
kernel `K : S → S → 𝕜` with respect to a reference measure `μ` on `S` when its correlation
functions with respect to `μ` are the determinants `det [K (xᵢ, xⱼ)]`. This file states this in
the form of factorial moments of counts, which needs no product densities: for pairwise disjoint
bounded windows `B₁, …, Bₘ` and an assignment `c` of `n` indices to the windows,
`𝔼 ∏ⱼ N(Bⱼ)^{(nⱼ)} = ∫_{B_{c 1} × ⋯ × B_{c n}} det [K (xᵢ, xⱼ)] dμⁿ`, where `nⱼ` is the number of
indices assigned to `Bⱼ` and `a^{(k)}` is the falling factorial
(`TauCeti.PointMeasure.factorialCountMoment`). Bounded windows are measurable sets with compact
closure; the kernel determinants are required to be almost everywhere nonnegative and enter the
integral through their real parts.

The first consequences read off single cases of the definition. With no indices, `P` is a
probability measure. With one index, the diagonal `K x x` has nonnegative real part almost
everywhere, and the expected count of a bounded window is the integral of the diagonal over it.
For an almost everywhere positive semidefinite kernel, Hadamard's inequality bounds every
factorial count moment by `∏ᵢ ∫_{B_{c i}} K x x dμ`, the corresponding factorial moment of the
Poisson process with intensity `K x x μ(dx)`.

A single point drawn with density `‖φ‖²` with respect to `μ` is determinantal with the rank-one
kernel `φ(x) conj (φ(y))`: the projection process of rank one.

## Main definitions

* `TauCeti.IsDeterminantal P N K μ`: `N` is a determinantal point process with kernel `K` with
  respect to `μ`.

## Main results

* `TauCeti.setLIntegral_ofReal_re_det_fin_one`: with one index, the integral of the kernel
  determinant over a window is `∫_B K x x dμ`.
* `TauCeti.setLIntegral_ofReal_re_det_fin_two`: with two indices, the integral of the kernel
  determinant over `s 0 × s 1` is the iterated integral of `K x x K y y - K x y K y x`.
* `TauCeti.IsDeterminantal.isProbabilityMeasure`: the case of no indices.
* `TauCeti.IsDeterminantal.ae_re_apply_self_nonneg`: with one index, the diagonal `K x x` has
  nonnegative real part at almost every point.
* `TauCeti.IsDeterminantal.lintegral_count`: the expected count of a bounded window is
  `∫_B K x x dμ`.
* `TauCeti.IsDeterminantal.intensity_eq_withDensity`: the intensity measure is `K x x μ(dx)`.
* `TauCeti.IsDeterminantal.lintegral_factorialCountMoment_le_prod`: domination of the factorial
  count moments by those of the Poisson process with the same intensity.
* `TauCeti.IsDeterminantal.lintegral_descFactorial_count_le_pow`: domination of the factorial
  moments of a single count by those of a Poisson count with the same mean.
* `TauCeti.IsDeterminantal.lintegral_count_mul_count_le`: second-order repulsion,
  `𝔼 N(B) N(B') ≤ 𝔼 N(B) 𝔼 N(B')` for disjoint bounded windows.
* `TauCeti.IsDeterminantal.of_ae_det_eq`: a determinantal point process is determinantal with
  every measurable kernel with almost everywhere the same kernel determinants.
* `TauCeti.isDeterminantal_dirac_mul_conj`: the one-point process with density `‖φ‖²` is
  determinantal with kernel `φ(x) conj (φ(y))`.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Definition 4.2.1 and
  Lemma 4.5.1.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2020), Definition 5.1.1, Proposition 5.1.20 and Corollary 5.1.21.
* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. B 77 (2015), Definition 1.
-/

public section

noncomputable section

open MeasureTheory Matrix Set Function ComplexConjugate
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]

/-- `N` is a determinantal point process with kernel `K` with respect to `μ`: `N` and `K` are
measurable, the kernel determinants `det [K (xᵢ, xⱼ)]` are nonnegative at almost every tuple, and
for pairwise disjoint bounded windows `B j` and an assignment `c` of `n` indices to the windows,
the factorial count moment `𝔼 ∏ⱼ N(Bⱼ)^{(nⱼ)}` is the integral of the kernel determinant, through
its real part, over `B (c 0) × ⋯ × B (c (n - 1))`. With `n = 0` this says that `P` is a
probability measure. -/
structure IsDeterminantal (P : Measure Ω) (N : Ω → PointMeasure S) (K : S → S → 𝕜)
    (μ : Measure S) : Prop where
  /-- The point process is measurable. -/
  measurable : Measurable N
  /-- The kernel is jointly measurable. -/
  measurable_kernel : Measurable (uncurry K)
  /-- The kernel determinants are nonnegative at almost every tuple of points. -/
  ae_det_nonneg (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), 0 ≤ ((Matrix.of K).submatrix x x).det
  /-- The factorial count moments on pairwise disjoint bounded windows are the integrals of the
  kernel determinants. -/
  lintegral_factorialCountMoment {m n : ℕ} (B : Fin m → Set S) (c : Fin n → Fin m)
    (hB : ∀ j, MeasurableSet (B j)) (hBc : ∀ j, IsCompact (closure (B j)))
    (hd : Pairwise (Disjoint on B)) :
    ∫⁻ ω, (N ω).factorialCountMoment B c ∂P =
      ∫⁻ x in univ.pi fun i ↦ B (c i),
        ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ)

omit [TopologicalSpace S] in
/-- With one index the integral of the kernel determinant over a window is the integral of the
diagonal `K x x` over it. -/
theorem setLIntegral_ofReal_re_det_fin_one (K : S → S → 𝕜) (μ : Measure S)
    [SigmaFinite μ] (s : Fin 1 → Set S) :
    ∫⁻ x in univ.pi s,
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ y in s 0, ENNReal.ofReal (RCLike.re (K y y)) ∂μ := by
  rw [Measure.restrict_pi_pi]
  have he := (measurePreserving_piUnique fun i : Fin 1 ↦ μ.restrict (s i)).symm
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp [det_unique]

omit [TopologicalSpace S] in
/-- The integral of the two-point kernel determinant over `s 0 × s 1` is the iterated integral of
`K x x K y y - K x y K y x`. -/
theorem setLIntegral_ofReal_re_det_fin_two {K : S → S → 𝕜} (hK : Measurable (uncurry K))
    (μ : Measure S) [SigmaFinite μ] (s : Fin 2 → Set S) :
    ∫⁻ x in univ.pi s,
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ x in s 0, ∫⁻ y in s 1,
        ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ := by
  have hs : (fun i ↦ μ.restrict (s i)) = ![μ.restrict (s 0), μ.restrict (s 1)] := by
    ext1 i
    fin_cases i <;> rfl
  have hf : Measurable fun x : Fin 2 → S ↦
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) :=
    (RCLike.continuous_re.measurable.comp (measurable_det_submatrix hK)).ennreal_ofReal
  rw [Measure.restrict_pi_pi, hs,
    ← (measurePreserving_finTwoArrow_vec _ _).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod _ ?_]
  · simp [Matrix.det_fin_two]
  · exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable

namespace IsDeterminantal

variable {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S}

/-- The law of a determinantal point process is a probability measure: this is the defining
identity with no indices. -/
theorem isProbabilityMeasure (h : IsDeterminantal P N K μ) : IsProbabilityMeasure P := by
  have h0 := h.lintegral_factorialCountMoment (m := 0) (n := 0) finZeroElim finZeroElim
    finZeroElim finZeroElim (Subsingleton.pairwise)
  exact ⟨by simpa using h0⟩

/-- Any function of the count of a measurable window is a measurable function on the sample
space. -/
theorem measurable_comp_toNat_count {W : Set S} {β : Type*} [MeasurableSpace β]
    (h : IsDeterminantal P N K μ) (hW : MeasurableSet W) (f : ℕ → β) :
    Measurable fun ω ↦ f ((N ω).count W).toNat :=
  (Measurable.of_discrete (f := fun a : ℕ∞ ↦ f a.toNat)).comp
    ((PointMeasure.measurable_count hW).comp h.measurable)

/-- The diagonal of the kernel of a determinantal point process has nonnegative real part at
almost every point: this is the defining nonnegativity of the one-point kernel determinants. -/
theorem ae_re_apply_self_nonneg (h : IsDeterminantal P N K μ) :
    ∀ᵐ x ∂μ, 0 ≤ RCLike.re (K x x) := by
  filter_upwards [(measurePreserving_funUnique μ (Fin 1)).symm.quasiMeasurePreserving.ae
    (h.ae_det_nonneg 1)] with x hx
  simpa [Matrix.det_unique] using (RCLike.nonneg_iff.1 hx).1

/-- **The expected count of a bounded window** is the integral of the diagonal of the kernel over
it: the intensity of a determinantal point process is `K x x μ(dx)` on bounded windows. -/
theorem lintegral_count [SigmaFinite μ] (h : IsDeterminantal P N K μ) {B : Set S}
    (hB : MeasurableSet B) (hBc : IsCompact (closure B)) :
    ∫⁻ ω, ((N ω).count B : ℝ≥0∞) ∂P = ∫⁻ x in B, ENNReal.ofReal (RCLike.re (K x x)) ∂μ := by
  have h1 := h.lintegral_factorialCountMoment (m := 1) (n := 1) (fun _ ↦ B) id (fun _ ↦ hB)
    (fun _ ↦ hBc) (Subsingleton.pairwise)
  rw [setLIntegral_ofReal_re_det_fin_one] at h1
  rw [← h1]
  refine lintegral_congr fun ω ↦ ?_
  rw [PointMeasure.factorialCountMoment_of_unique, (N ω).natCast_toNat_count hBc]

/-- **The intensity of a determinantal point process is `K x x μ(dx)`**: its intensity measure,
the mean count `A ↦ 𝔼 N(A)`, has density `x ↦ K x x` with respect to `μ`, through its real
part. No integrability of the diagonal is needed: both sides may be infinite. -/
theorem intensity_eq_withDensity [SigmaFinite μ] [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] (h : IsDeterminantal P N K μ) :
    Measure.intensity P (fun ω ↦ (N ω : Measure S)) =
      μ.withDensity fun x ↦ ENNReal.ofReal (RCLike.re (K x x)) := by
  -- Both measures agree on the bounded windows `A ∩ closure (compactCovering S n)`, whose
  -- ambient windows cover `S`.
  refine (Measure.ext_iff_of_iUnion_eq_univ (iUnion_closure_compactCovering S)).2 fun n ↦ ?_
  ext A hA
  have hAn : MeasurableSet (A ∩ closure (compactCovering S n)) :=
    hA.inter isClosed_closure.measurableSet
  have hAc : IsCompact (closure (A ∩ closure (compactCovering S n))) :=
    (isCompact_compactCovering S n).closure.of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_closure)
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    Measure.intensity_apply (N := fun ω ↦ (N ω : Measure S))
      (PointMeasure.measurable_toMeasure.comp h.measurable).aemeasurable hAn,
    withDensity_apply _ hAn, ← h.lintegral_count hAn hAc]
  simp_rw [PointMeasure.coe_count]

/-- **Domination by the Poisson moments**: for an almost everywhere positive semidefinite kernel,
each factorial count moment is at most `∏ᵢ ∫_{B (c i)} K x x dμ`, the corresponding factorial
moment of the Poisson process with intensity `K x x μ(dx)`. This is Hadamard's inequality
`det [K (xᵢ, xⱼ)] ≤ ∏ᵢ K (xᵢ, xᵢ)` under the integral. -/
theorem lintegral_factorialCountMoment_le_prod [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {m n : ℕ} (B : Fin m → Set S) (c : Fin n → Fin m)
    (hB : ∀ j, MeasurableSet (B j)) (hBc : ∀ j, IsCompact (closure (B j)))
    (hd : Pairwise (Disjoint on B)) :
    ∫⁻ ω, (N ω).factorialCountMoment B c ∂P ≤
      ∏ i, ∫⁻ x in B (c i), ENNReal.ofReal (RCLike.re (K x x)) ∂μ := by
  have hdiag : Measurable fun x ↦ ENNReal.ofReal (RCLike.re (K x x)) :=
    (RCLike.continuous_re.measurable.comp
      (h.measurable_kernel.comp (measurable_id.prodMk measurable_id))).ennreal_ofReal
  rw [h.lintegral_factorialCountMoment B c hB hBc hd, Measure.restrict_pi_pi,
    ← lintegral_fintype_prod_eq_prod (fun i ↦ μ.restrict (B (c i))) fun _ ↦ hdiag]
  have hpsd : ∀ᵐ x ∂(Measure.pi fun i ↦ μ.restrict (B (c i))),
      ((Matrix.of K).submatrix x x).PosSemidef := by
    rw [← Measure.restrict_pi_pi]
    exact ae_restrict_of_ae (isAEPSDKernel_iff.1 hK n)
  refine lintegral_mono_ae (hpsd.mono fun x hx ↦ ?_)
  calc ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
      ≤ ENNReal.ofReal (∏ i, RCLike.re (K (x i) (x i))) :=
        ENNReal.ofReal_le_ofReal (by simpa using hx.re_det_le_prod_re_diag)
    _ = ∏ i, ENNReal.ofReal (RCLike.re (K (x i) (x i))) :=
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by simpa using hx.re_apply_self_nonneg i

/-- **Domination of the factorial moments of one count** by those of a Poisson count: for an
almost everywhere positive semidefinite kernel, `𝔼 N(W)^{(n)} ≤ (∫_W K x x dμ)ⁿ`. -/
theorem lintegral_descFactorial_count_le_pow [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {W : Set S} (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (n : ℕ) :
    ∫⁻ ω, (((N ω).count W).toNat.descFactorial n : ℝ≥0∞) ∂P ≤
      (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ) ^ n := by
  have := h.lintegral_factorialCountMoment_le_prod hK (fun _ : Fin 1 ↦ W) (fun _ : Fin n ↦ 0)
    (fun _ ↦ hW) (fun _ ↦ hWc) Subsingleton.pairwise
  simpa only [PointMeasure.factorialCountMoment_const, Fintype.card_fin, Fin.prod_const]
    using this

/-- **Second-order repulsion**: for an almost everywhere positive semidefinite kernel and two
disjoint bounded windows `B` and `B'`, `𝔼 N(B) N(B') ≤ 𝔼 N(B) 𝔼 N(B')` in `ℝ≥0∞`. When both
expected counts are finite, this says that the two counts are negatively correlated. -/
theorem lintegral_count_mul_count_le [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {B B' : Set S} (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hB' : MeasurableSet B') (hB'c : IsCompact (closure B')) (hd : Disjoint B B') :
    ∫⁻ ω, ((N ω).count B : ℝ≥0∞) * ((N ω).count B' : ℝ≥0∞) ∂P ≤
      (∫⁻ ω, ((N ω).count B : ℝ≥0∞) ∂P) * ∫⁻ ω, ((N ω).count B' : ℝ≥0∞) ∂P := by
  have hm : ∀ j, MeasurableSet (![B, B'] j) := Fin.forall_fin_two.2 ⟨hB, hB'⟩
  have hc : ∀ j, IsCompact (closure (![B, B'] j)) := Fin.forall_fin_two.2 ⟨hBc, hB'c⟩
  have hdis : Pairwise (Disjoint on ![B, B']) := by
    simpa [Pairwise, Fin.forall_fin_two, onFun] using ⟨hd, hd.symm⟩
  have hcount (ξ : PointMeasure S) :
      ξ.factorialCountMoment ![B, B'] id = (ξ.count B : ℝ≥0∞) * (ξ.count B' : ℝ≥0∞) := by
    simp [ξ.factorialCountMoment_of_injective _ injective_id, Fin.prod_univ_two,
      ξ.natCast_toNat_count hBc, ξ.natCast_toNat_count hB'c]
  simp_rw [← hcount]
  refine (h.lintegral_factorialCountMoment_le_prod hK ![B, B'] id hm hc hdis).trans_eq ?_
  simp only [Fin.prod_univ_two, id, Matrix.cons_val_zero, Matrix.cons_val_one,
    h.lintegral_count hB hBc, h.lintegral_count hB' hB'c]

/-- A determinantal point process with kernel `K` is determinantal with every measurable kernel
`K'` whose kernel determinants agree with those of `K` at almost every tuple. -/
theorem of_ae_det_eq {K' : S → S → 𝕜} (h : IsDeterminantal P N K μ)
    (hK' : Measurable (uncurry K'))
    (hdet : ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      ((Matrix.of K').submatrix x x).det = ((Matrix.of K).submatrix x x).det) :
    IsDeterminantal P N K' μ where
  measurable := h.measurable
  measurable_kernel := hK'
  ae_det_nonneg n := by
    filter_upwards [h.ae_det_nonneg n, hdet n] with x hx hd
    rwa [hd]
  lintegral_factorialCountMoment B c hB hBc hd := by
    rw [h.lintegral_factorialCountMoment B c hB hBc hd]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hdet _] with x hx
    rw [hx]

end IsDeterminantal

/-- **The one-point process is determinantal**: a single point `U` with law `‖φ‖² μ` is a
determinantal point process with the rank-one kernel `φ(x) conj (φ(y))`. This is the projection
process of rank one: its factorial count moments with two or more indices vanish, as do the
kernel determinants of order at least two. -/
theorem isDeterminantal_dirac_mul_conj {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S}
    [SigmaFinite μ] {U : Ω → S} (hU : Measurable U) {φ : S → 𝕜} (hφ : Measurable φ)
    (hlaw : P.map U = μ.withDensity fun x ↦ ‖φ x‖ₑ ^ 2) :
    IsDeterminantal P (fun ω ↦ PointMeasure.dirac (U ω)) (fun x y ↦ φ x * conj (φ y)) μ where
  measurable := PointMeasure.measurable_dirac.comp hU
  measurable_kernel :=
    (hφ.comp measurable_fst).mul ((RCLike.continuous_conj.measurable.comp hφ).comp measurable_snd)
  ae_det_nonneg n := ae_of_all _ fun x ↦ (posSemidef_submatrix_mul_conj φ x).det_nonneg
  lintegral_factorialCountMoment {m n} B c hB _ hd := by
    match n, c with
    | 0, c => simp
    | 1, c =>
      -- One index: both sides are the probability that `U` lies in the window `B (c 0)`.
      rw [setLIntegral_ofReal_re_det_fin_one]
      have hcount (ω : Ω) : (PointMeasure.dirac (U ω)).factorialCountMoment B c =
          (B (c 0)).indicator 1 (U ω) := by
        classical
        rw [PointMeasure.factorialCountMoment_of_unique, PointMeasure.count_dirac _ (hB _)]
        by_cases hω : U ω ∈ B (c 0) <;> simp [hω, Fin.default_eq_zero]
      simp_rw [hcount]
      rw [← lintegral_map ((measurable_one.indicator (hB _))) hU, hlaw,
        lintegral_indicator_one (hB _), withDensity_apply _ (hB _)]
      exact setLIntegral_congr_fun (hB _) fun y _ ↦ by simp [RCLike.mul_conj]
    | n + 2, c =>
      -- Two or more indices: a single point gives no pairs of distinct points, and the rank-one
      -- kernel matrices of order at least two are singular.
      have hcount (ω : Ω) : (PointMeasure.dirac (U ω)).factorialCountMoment B c = 0 := by
        refine PointMeasure.factorialCountMoment_eq_zero_of_count_iUnion_lt _ hd hB c ?_
        calc (PointMeasure.dirac (U ω)).count (⋃ j, B j)
            ≤ (PointMeasure.dirac (U ω)).count univ := PointMeasure.count_mono _ (subset_univ _)
          _ < Fintype.card (Fin (n + 2)) := by
            classical
            rw [PointMeasure.count_dirac _ MeasurableSet.univ]
            simp only [mem_univ, ite_true, Fintype.card_fin]
            exact_mod_cast (by omega : 1 < n + 2)
      simp [hcount, det_submatrix_mul_conj_eq_zero φ]

end TauCeti
