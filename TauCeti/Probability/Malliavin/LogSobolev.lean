/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Malliavin.Derivative.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Entropy.Convergence
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate

/-!
# The logarithmic Sobolev inequality on the Sobolev space of an isonormal process

Let `W : H → Ω → ℝ` be an isonormal Gaussian process. For `F` in the Sobolev space `𝔻^{1,2}`, the
function `F² log F²` is integrable and
`E[F² log F²] - E[F²] log E[F²] ≤ 2 E‖DF‖²`,
where `DF` is the Malliavin derivative. The constant does not depend on `H`, and `H` need not be
complete or separable.

## Main results

* `TauCeti.norm_cylinderGrad_of_orthonormal`: along orthonormal directions, the norm of the
  gradient of a cylinder functional is the norm of the derivative of its profile.
* `TauCeti.IsIsonormal.entropy_sq_comp_wVec_le`: the inequality for a smooth cylinder functional.
* `TauCeti.IsIsonormal.integrable_sq_mul_log_and_entropy_sq_le_of_mem_malliavinGraph`: the
  inequality `Ent(F²) ≤ 2 ‖G‖²` for every pair `(F, G)` in the graph of the Malliavin derivative.
* `TauCeti.IsIsonormal.integral_sq_mul_log_le`: the inequality for `F` in `𝔻^{1,2}`, with the
  entropy written out.

## Implementation notes

The inequality in finite dimension is `TauCeti.Probability.logSobolevInequality_stdGaussian`. The
directions `h₁, …, hₙ` of a cylinder functional are linear combinations of an orthonormal basis
`e₁, …, eₘ` of their span, and the vector `(W e₁, …, W eₘ)` has the standard Gaussian law. So a
cylinder functional is a function of a standard Gaussian vector, whose derivative has the norm
of `DF`. The inequality passes to the closure of the graph by the closure theorem for entropy
bounds under `L²` convergence,
`MeasureTheory.Measure.integrable_norm_sq_mul_log_norm_sq_and_entropy_le_of_tendsto_eLpNorm`.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, (2.8.5) in the proof of Theorem 2.8.12, p. 51.
* V. I. Bogachev, *Gaussian Measures*, American Mathematical Society, 1998, Theorem 5.5.1, p. 226.
* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975), 1061–1083.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Topology

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- Along orthonormal directions `e`, the gradient of the cylinder functional `f (W e₁, …, W eₙ)`
has the norm of the derivative of `f` at `(W e₁, …, W eₙ)`. -/
theorem norm_cylinderGrad_of_orthonormal {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : H → Ω → ℝ) {e : ι → H} (he : Orthonormal ℝ e) (f : EuclideanSpace ℝ ι → ℝ) (ω : Ω) :
    ‖cylinderGrad W e f ω‖ = ‖fderiv ℝ f (wVec W e ω)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [(EuclideanSpace.basisFun ι ℝ).norm_dual, ← real_inner_self_eq_norm_sq, inner_cylinderGrad]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cylinderGrad_def, he.inner_right_fintype, EuclideanSpace.basisFun_apply, sq]

namespace IsIsonormal

/-- The logarithmic Sobolev inequality for a smooth cylinder functional along orthonormal
directions. -/
private theorem entropy_sq_comp_wVec_le_of_orthonormal (hW : IsIsonormal W P) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {e : ι → H} (he : Orthonormal ℝ e) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f.HasTemperateGrowth) :
    P.entropy (fun ω ↦ f (wVec W e ω) ^ 2) ≤ 2 * ∫ ω, ‖cylinderGrad W e f ω‖ ^ 2 ∂P := by
  have hX : HasLaw (wVec W e) (stdGaussian (EuclideanSpace ℝ ι)) P := by
    refine (hW.hasLaw_pi he).toLp_stdGaussian.congr (.of_forall fun ω ↦ ?_)
    ext i
    simp
  have hfc := hf.1.continuous
  have hf4 : MemLp f 4 (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hX.map_eq]
    exact (memLp_map_measure_iff hfc.aestronglyMeasurable hX.aemeasurable).2
      (hW.memLp_comp_wVec_of_hasTemperateGrowth e hf (by norm_num))
  have hdc : Continuous fun x ↦ ‖fderiv ℝ f x‖ := (hf.1.continuous_fderiv (by simp)).norm
  have hd : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hX.map_eq]
    refine (memLp_map_measure_iff hdc.aestronglyMeasurable hX.aemeasurable).2 ?_
    simpa only [Function.comp_def, ← norm_cylinderGrad_of_orthonormal W he] using
      (hW.memLp_cylinderGrad e hf ENNReal.ofNat_ne_top).norm
  have h := (Probability.logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)).apply f hf.1 hd
    (hf4.mono_exponent (by norm_num)).integrable_sq hf4.integrable_sq_mul_log_sq
  have hent : P.entropy (fun ω ↦ f (wVec W e ω) ^ 2) =
      (stdGaussian (EuclideanSpace ℝ ι)).entropy fun x ↦ f x ^ 2 :=
    MeasurePreserving.entropy_comp ⟨hW.measurable_wVec e, hX.map_eq⟩ (hfc.pow 2).aemeasurable
  rw [hent]
  simp only [norm_cylinderGrad_of_orthonormal W he]
  rw [mul_one] at h
  exact h.trans_eq (congrArg _ (hX.integral_comp (hdc.pow 2).aestronglyMeasurable).symm)

/-- **The logarithmic Sobolev inequality for cylinder functionals.** For `f` smooth with
derivatives of polynomial growth and any directions `k`, the functional `F = f (W k₁, …, W kₙ)`
satisfies `Ent(F²) ≤ 2 E‖DF‖²`. -/
theorem entropy_sq_comp_wVec_le (hW : IsIsonormal W P) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (k : ι → H) {f : EuclideanSpace ℝ ι → ℝ} (hf : f.HasTemperateGrowth) :
    P.entropy (fun ω ↦ f (wVec W k ω) ^ 2) ≤ 2 * ∫ ω, ‖cylinderGrad W k f ω‖ ^ 2 ∂P := by
  -- An orthonormal basis `e` of the span of the directions.
  let K := Submodule.span ℝ (Set.range k)
  have : FiniteDimensional ℝ K := .span_of_finite ℝ (Set.finite_range k)
  let b := stdOrthonormalBasis ℝ K
  let e : Fin (Module.finrank ℝ K) → H := fun j ↦ b j
  have he : Orthonormal ℝ e := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hk (i : ι) : ∑ j, ⟪e j, k i⟫ • e j = k i := by
    simpa [e] using congrArg (Subtype.val : K → H)
      (b.sum_repr' ⟨k i, Submodule.subset_span ⟨i, rfl⟩⟩)
  -- The linear map taking the coordinates along `e` to those along `k`.
  let A : EuclideanSpace ℝ (Fin (Module.finrank ℝ K)) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ∑ j, ⟪e j, k i⟫ • EuclideanSpace.proj j)
  have hA (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ K))) (i : ι) :
      A v i = ∑ j, ⟪e j, k i⟫ * v j := by
    simp [A]
  have hAk (g : H) : A (WithLp.toLp 2 fun j ↦ ⟪e j, g⟫) = WithLp.toLp 2 fun i ↦ ⟪k i, g⟫ := by
    ext i
    rw [hA]
    conv_rhs => rw [PiLp.toLp_apply, ← hk i, sum_inner]
    simp only [real_inner_smul_left]
  have hAW : ∀ᵐ ω ∂P, A (wVec W e ω) = wVec W k ω := by
    filter_upwards [ae_all_iff.2 fun i ↦
      hW.isLinearRandomField.apply_sum_smul Finset.univ (fun j ↦ ⟪e j, k i⟫) e] with ω hω
    ext i
    rw [hA, wVec_apply, ← hk i, hω i]
    simp only [wVec_apply, hk]
  have h := hW.entropy_sq_comp_wVec_le_of_orthonormal he (hf.comp A.hasTemperateGrowth)
  refine (Measure.entropy_congr_ae P ?_).trans_le (h.trans_eq (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [hAW] with ω hω
    rw [Function.comp_apply, hω]
  · filter_upwards [hAW] with ω hω
    rw [cylinderGrad_comp_continuousLinearMap W k e A hAk hω
      (hf.1.differentiable (by simp) _)]

/-- **The logarithmic Sobolev inequality on the graph of the Malliavin derivative.** For `(F, G)`
in the graph, `F² log F²` is integrable and `Ent(F²) ≤ 2 ‖G‖²`. -/
theorem integrable_sq_mul_log_and_entropy_sq_le_of_mem_malliavinGraph (hW : IsIsonormal W P)
    {x : Lp ℝ 2 P × Lp H 2 P} (hx : x ∈ malliavinGraph W P) :
    Integrable (fun ω ↦ x.1 ω ^ 2 * Real.log (x.1 ω ^ 2)) P ∧
      P.entropy (fun ω ↦ x.1 ω ^ 2) ≤ 2 * ‖x.2‖ ^ 2 := by
  have := hW.isProbabilityMeasure
  have hx' : x ∈ closure (smoothGraph W P) := coe_malliavinGraph (W := W) (P := P) ▸ hx
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hx'
  have h₁ : Tendsto (fun n ↦ (y n).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hlim
  have h₂ : Tendsto (fun n ↦ (y n).2) atTop (𝓝 x.2) := (continuous_snd.tendsto x).comp hlim
  have key (n : ℕ) : Integrable (fun ω ↦ (y n).1 ω ^ 2 * Real.log ((y n).1 ω ^ 2)) P ∧
      P.entropy (fun ω ↦ (y n).1 ω ^ 2) ≤ 2 * ‖(y n).2‖ ^ 2 := by
    obtain ⟨m, k, f, hf, hF, hG⟩ := mem_smoothGraph_iff.1 (hy n)
    refine ⟨MemLp.integrable_sq_mul_log_sq ((memLp_congr_ae hF).2
      (hW.memLp_comp_wVec_of_hasTemperateGrowth k hf (by norm_num))), ?_⟩
    have hent : (fun ω ↦ (y n).1 ω ^ 2) =ᵐ[P] fun ω ↦ f (wVec W k ω) ^ 2 := by
      filter_upwards [hF] with ω hω
      rw [hω]
    rw [Measure.entropy_congr_ae P hent, Lp.norm_sq_eq_integral_of_ae_eq hG]
    exact hW.entropy_sq_comp_wVec_le k hf
  simpa only [Real.norm_eq_abs, sq_abs] using
    P.integrable_norm_sq_mul_log_norm_sq_and_entropy_le_of_tendsto_eLpNorm
      (.of_forall fun n ↦ Lp.memLp (y n).1)
      (.of_forall fun n ↦ by simpa only [Real.norm_eq_abs, sq_abs] using (key n).1)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h₁)
      (.of_forall fun n ↦ by simpa only [Real.norm_eq_abs, sq_abs] using (key n).2)
      ((h₂.norm.pow 2).const_mul 2)

/-- **The logarithmic Sobolev inequality.** For `F ∈ 𝔻^{1,2}`, the function `F² log F²` is
integrable and `E[F² log F²] - E[F²] log E[F²] ≤ 2 E‖DF‖²`. -/
theorem integral_sq_mul_log_le (hW : IsIsonormal W P) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) :
    Integrable (fun ω ↦ F ω ^ 2 * Real.log (F ω ^ 2)) P ∧
      ∫ ω, F ω ^ 2 * Real.log (F ω ^ 2) ∂P -
          (∫ ω, F ω ^ 2 ∂P) * Real.log (∫ ω, F ω ^ 2 ∂P) ≤ 2 * ‖malliavinDeriv W P F‖ ^ 2 := by
  simpa only [Measure.entropy_def] using
    hW.integrable_sq_mul_log_and_entropy_sq_le_of_mem_malliavinGraph
      (mk_malliavinDeriv_mem_malliavinGraph hF)

end IsIsonormal

end TauCeti
