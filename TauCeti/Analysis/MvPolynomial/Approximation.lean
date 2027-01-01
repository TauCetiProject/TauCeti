/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.Analysis.MvPolynomial.DenseOnCompacts

/-!
# The Weierstrass approximation theorem with derivatives

A real function of class `C^N` near a compact set `K` of `EuclideanSpace ℝ ι` is approximated on `K`
by polynomials, uniformly together with all derivatives of order at most `N`
(`ContDiffOn.exists_mvPolynomial_norm_iteratedFDeriv_sub_lt`).

For the proof, cut the function off and mollify it, so that it is `η ⋆ g` with `η` continuous and
`g` of class `C^N` with compact support. By the Stone–Weierstrass theorem
(`TauCeti.denseOnCompacts_polynomialEvalₗ`) there is a polynomial `q` uniformly close to `η` on the
compact set `K - supp g`. Since `Dᵏ(η ⋆ g) = η ⋆ Dᵏg` and `Dᵏ(q ⋆ g) = q ⋆ Dᵏg`, the function
`q ⋆ g` is close to `η ⋆ g` on `K` with its derivatives
(`HasCompactSupport.norm_iteratedFDeriv_convolution_sub_convolution_le`). And `q ⋆ g` is a
polynomial: Taylor's formula at `-t` gives `q (x - t) = ∑_{k ≤ m} (k!)⁻¹ Dᵏq(-t)(x, …, x)`, which is
then integrated against `g t`.

## Main results

* `HasCompactSupport.convolution_mem_polynomialsDegLE`: the convolution of an integrable function of
  compact support with a polynomial function of degree at most `m` is a polynomial function of
  degree at most `m`.
* `ContDiffOn.exists_mvPolynomial_norm_iteratedFDeriv_sub_lt`: polynomial approximation of a `C^N`
  function with its derivatives of order at most `N`, uniformly on a compact set.
* `ContDiffOn.exists_mvPolynomial_norm_sub_lt_and_norm_fderiv_sub_lt`: the case `N = 1`, for the
  value and the Fréchet derivative.

## References

* L. C. Evans, *Partial Differential Equations*, Appendix C.4 (mollifiers).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti
open scoped Convolution ContDiff Nat Pointwise Topology

variable {ι : Type*}

/-- **Convolution with a polynomial.** If `g` is integrable with compact support and `q` is a
polynomial function of degree at most `m`, then `x ↦ ∫ g t * q (x - t)` is a polynomial function of
degree at most `m`. -/
theorem HasCompactSupport.convolution_mem_polynomialsDegLE [Finite ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {g q : EuclideanSpace ℝ ι → ℝ} {m : ℕ}
    (hgc : HasCompactSupport g) (hg : Integrable g μ) (hq : q ∈ polynomialsDegLE ι m) :
    (g ⋆[lsmul ℝ ℝ, μ] q) ∈ polynomialsDegLE ι m := by
  have := Fintype.ofFinite ι
  have hqs : ContDiff ℝ ω q := contDiff_of_mem_polynomialsDegLE hq
  -- A continuous function can be integrated against `g`.
  have hint {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {h : EuclideanSpace ℝ ι → F} (hh : Continuous h) : Integrable (fun t ↦ g t • h t) μ := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1
      (hg.integrableOn.smul_continuousOn hh.continuousOn hgc.isCompact)
    exact (Function.support_smul_subset_left g h).trans (subset_tsupport g)
  have hD (k : ℕ) : Integrable (fun t ↦ g t • iteratedFDeriv ℝ k q (-t)) μ :=
    hint ((hqs.continuous_iteratedFDeriv le_top).comp continuous_neg)
  let p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ ι) ℝ :=
    fun k ↦ (k ! : ℝ)⁻¹ • ∫ t, g t • iteratedFDeriv ℝ k q (-t) ∂μ
  suffices h : (g ⋆[lsmul ℝ ℝ, μ] q) = p.partialSum (m + 1) by
    rw [h]
    simpa using p.partialSum_mem_polynomialsDegLE (m + 1)
  ext x
  have htaylor (t : EuclideanSpace ℝ ι) : g t • q (x - t) =
      ∑ k ∈ Finset.range (m + 1),
        (k ! : ℝ)⁻¹ • (g t • iteratedFDeriv ℝ k q (-t)) fun _ ↦ x := by
    conv_lhs => rw [← taylorPolynomial_eq_of_mem_polynomialsDegLE hq (-t)]
    simp only [taylorPolynomial_apply, Finset.smul_sum, sub_neg_eq_add, sub_add_cancel,
      smul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  rw [convolution_lsmul, integral_congr_ae (.of_forall htaylor), integral_finsetSum]
  · simp only [FormalMultilinearSeries.partialSum, p, integral_smul,
      smul_apply, ContinuousMultilinearMap.integral_apply (hD _)]
  · intro k _
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ ι) ℝ
      fun _ ↦ x).integrable_comp (hD k)).smul (k ! : ℝ)⁻¹

/-- A `C^N` function `g` with compact support is close to `η ⋆ g`, uniformly with all derivatives of
order at most `N`, for some continuous kernel `η`, namely a normalized bump function of small
support. -/
private theorem HasCompactSupport.exists_continuous_norm_iteratedFDeriv_sub_convolution_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {g : E → ℝ} {N : ℕ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ N g) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : E → ℝ, Continuous η ∧ ∀ k ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k (η ⋆[lsmul ℝ ℝ, μ] g) x‖ < ε := by
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (N + 1), ∀ x,
      ‖iteratedFDeriv ℝ k g x -
        iteratedFDeriv ℝ k ((ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] g) x‖ < ε := by
    simp_rw [← dist_eq_norm]
    exact (Finset.eventually_all _).2 fun k hk ↦ Metric.tendstoUniformly_iff.1
      (hgc.tendstoUniformly_iteratedFDeriv_normed_convolution (N := N) (by exact_mod_cast hg)
        (ContDiffBump.tendsto_rOut_shrinking one_pos)
        (by exact_mod_cast Finset.mem_range_succ_iff.1 hk)) _ hε
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨(ρ n).normed μ, (ρ n).continuous_normed, fun k hk ↦
    hn k (Finset.mem_range_succ_iff.2 hk)⟩

/-- **The Weierstrass approximation theorem with derivatives.** Let `f` be a real function of class
`C^N` on an open set `U` of `EuclideanSpace ℝ ι` and let `K` be a compact subset of `U`. For every
`ε > 0` there is a polynomial whose derivatives of all orders `k ≤ N` are within `ε` of those of `f`
on `K`. -/
theorem ContDiffOn.exists_mvPolynomial_norm_iteratedFDeriv_sub_lt [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {N : ℕ} {U K : Set (EuclideanSpace ℝ ι)}
    (hf : ContDiffOn ℝ N f U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, ∀ k ≤ N, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (polynomialEvalₗ ι p) x - iteratedFDeriv ℝ k f x‖ < ε := by
  -- Cut `f` off outside a neighbourhood of `K`, and mollify.
  obtain ⟨g, hg', hgc, -, -, hgf⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (n := N) (by exact_mod_cast hf) hK hU hKU
  have hg : ContDiff ℝ N g := by exact_mod_cast hg'
  obtain ⟨η, hη, hηg⟩ := hgc.exists_continuous_norm_iteratedFDeriv_sub_convolution_lt
    (μ := volume) hg (half_pos hε)
  -- Approximate the kernel by a polynomial on `K - supp g`.
  set I := ∑ k ∈ Finset.range (N + 1), ∫ t, ‖iteratedFDeriv ℝ k g t‖
  have hI0 (k : ℕ) : 0 ≤ ∫ t, ‖iteratedFDeriv ℝ k g t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hI : 0 ≤ I := Finset.sum_nonneg fun k _ ↦ hI0 k
  obtain ⟨-, ⟨q, rfl⟩, hq⟩ := denseOnCompacts_iff.1 denseOnCompacts_polynomialEvalₗ
    (sub_eq_add_neg K (tsupport g) ▸ hK.add hgc.isCompact.neg)
    hη.continuousOn (show 0 < ε / (2 * (I + 1)) by positivity)
  have hqmem : polynomialEvalₗ ι q ∈ polynomialsDegLE ι q.totalDegree :=
    (polynomialEvalₗ_mem_polynomialsDegLE_iff ι _ _).2 le_rfl
  have hqc : Continuous (polynomialEvalₗ ι q) :=
    (q.contDiff_polynomialEvalₗ (n := 0)).continuous
  -- The convolution of this polynomial with `g` is a polynomial.
  obtain ⟨p, -, hp⟩ := (mem_polynomialsDegLE_iff ι).1 (hgc.convolution_mem_polynomialsDegLE
    (μ := volume) (hg.continuous.integrable_of_hasCompactSupport hgc) hqmem)
  have hpq : polynomialEvalₗ ι p = polynomialEvalₗ ι q ⋆[lsmul ℝ ℝ, volume] g := by
    rw [hp]
    ext x
    rw [convolution_lsmul, convolution_lsmul_swap]
    exact integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)
  refine ⟨p, fun k hk x hx ↦ ?_⟩
  have h₁ : ‖iteratedFDeriv ℝ k (polynomialEvalₗ ι p) x -
      iteratedFDeriv ℝ k (η ⋆[lsmul ℝ ℝ, volume] g) x‖ < ε / 2 := by
    rw [hpq]
    refine (hgc.norm_iteratedFDeriv_convolution_sub_convolution_le (N := N) (lsmul ℝ ℝ)
      hqc.locallyIntegrable hη.locallyIntegrable (by exact_mod_cast hg) (by exact_mod_cast hk)
      (δ := ε / (2 * (I + 1))) fun t ht ↦ ?_).trans_lt ?_
    · rw [← dist_eq_norm, dist_comm]
      exact (hq _ (sub_mem_sub hx ht)).le
    · have hkI : ∫ t, ‖iteratedFDeriv ℝ k g t‖ ≤ I :=
        Finset.single_le_sum (f := fun k ↦ ∫ t, ‖iteratedFDeriv ℝ k g t‖) (fun k _ ↦ hI0 k)
          (Finset.mem_range_succ_iff.2 hk)
      calc ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (ε / (2 * (I + 1))) *
            ∫ t, ‖iteratedFDeriv ℝ k g t‖
          ≤ ε / (2 * (I + 1)) * I := by rw [opNorm_lsmul, one_mul]; gcongr
        _ < ε / (2 * (I + 1)) * (I + 1) := by gcongr; exact lt_add_one I
        _ = ε / 2 := by field_simp
  have h₂ := hηg k hk x
  rw [norm_sub_rev] at h₂
  rw [← ((hgf x hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

/-- **`C¹` approximation by polynomials on a compact set.** On a compact subset of an open set, a
real function of class `C¹` on the open set is within `ε` of a polynomial function, both in value
and in first derivative. -/
theorem ContDiffOn.exists_mvPolynomial_norm_sub_lt_and_norm_fderiv_sub_lt [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {U K : Set (EuclideanSpace ℝ ι)} (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, ∀ x ∈ K, ‖polynomialEvalₗ ι p x - f x‖ < ε ∧
      ‖fderiv ℝ (polynomialEvalₗ ι p) x - fderiv ℝ f x‖ < ε := by
  obtain ⟨p, hp⟩ := ContDiffOn.exists_mvPolynomial_norm_iteratedFDeriv_sub_lt (N := 1)
    (by exact_mod_cast hf) hU hK hKU hε
  refine ⟨p, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have h := hp 0 zero_le_one x hx
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] using h
  · have h (u : EuclideanSpace ℝ ι → ℝ) : iteratedFDeriv ℝ 1 u x =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι) ℝ).symm (fderiv ℝ u x) := by
      ext m
      simp
    simpa only [h, ← map_sub, LinearIsometryEquiv.norm_map] using hp 1 le_rfl x hx
