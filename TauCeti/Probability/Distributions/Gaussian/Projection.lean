/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Chi.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

import TauCeti.Analysis.InnerProductSpace.Projection.Perturbed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Orthogonal projections of standard Gaussian vectors

The projection of a standard Gaussian onto a subspace is standard Gaussian on that subspace.
Its squared norm therefore has chi-squared law with degrees of freedom equal to the dimension
of the subspace. Projections onto any family of mutually orthogonal subspaces are jointly
independent, as are their squared norms. The product-measure identities describe their joint
laws, and the `HasLaw` results transfer them to random vectors on any probability space.

On `EuclideanSpace ℝ ι`, a centred Gaussian law `N(0, S)` whose covariance quadratic form is
`‖P x‖²`, for the orthogonal projection `P` onto a subspace `K`, is the image of the standard
Gaussian under `P`, so its squared norm is chi-squared with `dim K` degrees of freedom; in
particular `N(0, I - u uᵀ)` for a unit vector `u` gives `k - 1` degrees of freedom.

Zero subspaces, zero-dimensional ambient spaces, and empty projection families are included.
No assumption that the subspaces span the ambient space is needed.

The proofs use Mathlib's standard Gaussian covariance and joint Gaussian independence criterion,
and the Gaussian radius identity `TauCeti.Probability.stdGaussian_map_norm`.

The projection-covariance results for `multivariateGaussian` are adapted from the lean-CKSD
project (<https://github.com/bjbraams/lean-CKSD>, `CKSD/Asymptotics/AsymptoticTheory.lean`,
private helper `multivariateGaussian_map_norm_sq_of_quadratic_eq`), here generalized from
`I - u uᵀ` to any covariance with projection quadratic form.

## Main results

* `Submodule.map_orthogonalProjectionOnto_stdGaussian`,
  `Submodule.map_norm_sq_starProjection_stdGaussian`: the projected standard Gaussian and the
  chi-squared law of its squared norm;
* `Submodule.lintegral_exp_mul_norm_starProjection_sq_stdGaussian`: the exponential moment
  `E exp (t ‖P_K ξ‖²) = (1 - 2 t) ^ (-dim K / 2)` for `t < 1 / 2`;
* `Submodule.integral_norm_starProjection_sq_stdGaussian`: `E ‖P_K ξ‖² = dim K`;
* `Submodule.integral_norm_sub_starProjection_sq_stdGaussian`,
  `Submodule.integral_norm_sub_starProjection_sq_stdGaussian_prod`: for the observation
  `Y = f + σ ξ` and an independent copy `Y' = f + σ ξ'`, the expected residual
  `E ‖Y - P_K Y‖² = ‖f - P_K f‖² + σ² (dim E - dim K)` and the expected prediction error
  `E ‖Y' - P_K Y‖² = ‖f - P_K f‖² + σ² (dim E + dim K)`;
* `TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian`: independence of the
  projections onto mutually orthogonal subspaces;
* `TauCeti.Probability.multivariateGaussian_zero_eq_map_starProjection_stdGaussian`,
  `TauCeti.Probability.map_norm_sq_multivariateGaussian_of_dotProduct_mulVec_eq`: a centred
  Gaussian law whose covariance form is `‖P x‖²` for an orthogonal projection `P` onto `K` is the
  image of the standard Gaussian under `P`, and its squared norm is chi-squared with `dim K`
  degrees of freedom;
* `TauCeti.Probability.map_norm_sq_multivariateGaussian_one_sub_vecMulVec`: for a unit vector
  `u`, the squared norm under `N(0, I - u uᵀ)` is chi-squared with `k - 1` degrees of freedom.

## References

* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Submodule

/-- Orthogonal projection of a standard Gaussian is standard Gaussian on the target subspace. -/
@[simp]
theorem map_orthogonalProjectionOnto_stdGaussian (K : Submodule ℝ E) :
    (stdGaussian E).map K.orthogonalProjectionOnto = stdGaussian K := by
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((stdGaussian E).map K.orthogonalProjectionOnto) t =
        charFun (stdGaussian E) (t : E) := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      simp
    _ = charFun (stdGaussian K) t := by
      rw [charFun_stdGaussian, charFun_stdGaussian]
      simp only [Submodule.norm_coe]

/-- The squared length of a standard Gaussian projected onto a subspace has chi-squared law
with degree equal to the rank of the projection. A zero subspace gives the point mass at zero. -/
@[simp]
theorem map_norm_sq_starProjection_stdGaussian (K : Submodule ℝ E) :
    (stdGaussian E).map (fun x ↦ ‖K.starProjection x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K) := by
  rw [← TauCeti.Probability.stdGaussian_map_norm_sq K,
    ← K.map_orthogonalProjectionOnto_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, Submodule.starProjection_apply, Submodule.norm_coe]

open scoped ENNReal

/-- **Exponential moments of a projected standard Gaussian vector**: for `t < 1 / 2`,
`E exp (t ‖P_K ξ‖²) = (1 - 2 t) ^ (-dim K / 2)`, the moment generating function of the
chi-squared law with `dim K` degrees of freedom at `t`. -/
theorem lintegral_exp_mul_norm_starProjection_sq_stdGaussian (K : Submodule ℝ E) {t : ℝ}
    (ht : t < 2⁻¹) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * ‖K.starProjection ξ‖ ^ 2)) ∂stdGaussian E =
      ENNReal.ofReal ((1 - 2 * t) ^ (-(Module.finrank ℝ K / 2 : ℝ))) := by
  set k := Module.finrank ℝ K
  have hint : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, Nat.cast_zero, TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]
      exact Set.mem_univ t
    · rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (by exact_mod_cast hk),
        one_div]
      exact ht
  have hlin : ∫⁻ x, ENNReal.ofReal (Real.exp (t * id x))
      ∂TauCeti.Probability.chiSquaredMeasure k = ENNReal.ofReal ((1 - 2 * t) ^ (-(k / 2 : ℝ))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
    exact congrArg ENNReal.ofReal
      (TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg k) ht)
  rw [← hlin, ← K.map_norm_sq_starProjection_stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [id]

/-- The expected squared length of a standard Gaussian vector projected onto a subspace is the
dimension of the subspace. -/
@[simp]
theorem integral_norm_starProjection_sq_stdGaussian (K : Submodule ℝ E) :
    ∫ ξ, ‖K.starProjection ξ‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ K := by
  rw [← TauCeti.Probability.integral_norm_sq_stdGaussian K,
    ← K.map_orthogonalProjectionOnto_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [starProjection_apply, Submodule.norm_coe]

/-- The squared length of a projected standard Gaussian vector is integrable. -/
theorem integrable_norm_starProjection_sq_stdGaussian (K : Submodule ℝ E) :
    Integrable (fun ξ ↦ ‖K.starProjection ξ‖ ^ 2) (stdGaussian E) :=
  (K.starProjection.comp_memLp' IsGaussian.memLp_two_id).integrable_norm_pow two_ne_zero

/-- The squared residual `‖Y - P_K Y‖²` of a projection estimator is integrable, for `Y = f + σ ξ`
with `ξ` standard Gaussian. -/
theorem integrable_norm_sub_starProjection_sq_stdGaussian (K : Submodule ℝ E) (f : E) (σ : ℝ) :
    Integrable (fun ξ ↦ ‖f + σ • ξ - K.starProjection (f + σ • ξ)‖ ^ 2) (stdGaussian E) := by
  have hY : MemLp (fun ξ ↦ f + σ • ξ) 2 (stdGaussian E) :=
    (memLp_const f).add (IsGaussian.memLp_two_id.const_smul σ)
  exact (hY.sub (K.starProjection.comp_memLp' hY)).integrable_norm_pow two_ne_zero

/-- The squared prediction error `‖Y' - P_K Y‖²` of a projection estimator is integrable, for
`Y = f + σ ξ` and `Y' = f + σ ξ'` with independent standard Gaussian vectors `ξ` and `ξ'`. -/
theorem integrable_norm_sub_starProjection_sq_stdGaussian_prod (K : Submodule ℝ E) (f : E)
    (σ : ℝ) :
    Integrable (fun q : E × E ↦ ‖f + σ • q.2 - K.starProjection (f + σ • q.1)‖ ^ 2)
      ((stdGaussian E).prod (stdGaussian E)) := by
  have h : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have h1 : MemLp (fun q : E × E ↦ q.1) 2 ((stdGaussian E).prod (stdGaussian E)) :=
    h.comp_fst _
  have h2 : MemLp (fun q : E × E ↦ q.2) 2 ((stdGaussian E).prod (stdGaussian E)) :=
    h.comp_snd _
  exact (((memLp_const f).add (h2.const_smul σ)).sub
    (K.starProjection.comp_memLp' ((memLp_const f).add (h1.const_smul σ)))).integrable_norm_pow
      two_ne_zero

/-- **Expected residual of a projection estimator**: for the observation `Y = f + σ ξ` with `ξ`
standard Gaussian, `E ‖Y - P_K Y‖² = ‖f - P_K f‖² + σ² (dim E - dim K)`. -/
theorem integral_norm_sub_starProjection_sq_stdGaussian (K : Submodule ℝ E) (f : E) (σ : ℝ) :
    ∫ ξ, ‖f + σ • ξ - K.starProjection (f + σ • ξ)‖ ^ 2 ∂stdGaussian E =
      ‖f - K.starProjection f‖ ^ 2 + σ ^ 2 * (Module.finrank ℝ E - Module.finrank ℝ K) := by
  have hid : Integrable id (stdGaussian E) := IsGaussian.integrable_id
  have hi : Integrable (fun ξ ↦ ⟪f - K.starProjection f, ξ⟫) (stdGaussian E) :=
    hid.const_inner _
  have hn : Integrable (fun ξ ↦ ‖ξ‖ ^ 2) (stdGaussian E) :=
    IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero
  have hK := K.integrable_norm_starProjection_sq_stdGaussian
  have h0 : ∫ ξ, ⟪f - K.starProjection f, ξ⟫ ∂stdGaussian E = 0 := by
    have h := integral_inner (𝕜 := ℝ) hid (f - K.starProjection f)
    simpa only [id_eq, integral_id_stdGaussian, inner_zero_right] using h
  simp only [norm_sub_starProjection_add_sq, map_smul, norm_smul, mul_pow, inner_smul_right,
    Real.norm_eq_abs, sq_abs]
  rw [integral_sub (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_add (by fun_prop) (by fun_prop)]
  simp only [integral_const, integral_const_mul, h0, integral_norm_starProjection_sq_stdGaussian,
    TauCeti.Probability.integral_norm_sq_stdGaussian, probReal_univ, one_smul]
  ring

/-- **Expected prediction error of a projection estimator**: for the observation `Y = f + σ ξ` and
an independent copy `Y' = f + σ ξ'`, with `ξ` and `ξ'` independent standard Gaussian vectors,
`E ‖Y' - P_K Y‖² = ‖f - P_K f‖² + σ² (dim E + dim K)`. -/
theorem integral_norm_sub_starProjection_sq_stdGaussian_prod (K : Submodule ℝ E) (f : E) (σ : ℝ) :
    ∫ q, ‖f + σ • q.2 - K.starProjection (f + σ • q.1)‖ ^ 2
        ∂(stdGaussian E).prod (stdGaussian E) =
      ‖f - K.starProjection f‖ ^ 2 + σ ^ 2 * (Module.finrank ℝ E + Module.finrank ℝ K) := by
  -- For fixed `ξ` the integral over `ξ'` is the case `K = ⊥` of the expected residual.
  have hin (ξ : E) : ∫ ξ', ‖f + σ • ξ' - K.starProjection (f + σ • ξ)‖ ^ 2 ∂stdGaussian E =
      ‖f - K.starProjection f‖ ^ 2 + σ ^ 2 * ‖K.starProjection ξ‖ ^ 2 +
        σ ^ 2 * Module.finrank ℝ E := by
    have h := integral_norm_sub_starProjection_sq_stdGaussian (⊥ : Submodule ℝ E)
      (f - K.starProjection (f + σ • ξ)) σ
    simp only [starProjection_bot, zero_apply, sub_zero, finrank_bot,
      Nat.cast_zero] at h
    simp only [add_sub_right_comm, h]
    rw [norm_sub_rev f (K.starProjection (f + σ • ξ)), norm_starProjection_add_sub_sq, map_smul,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hK := K.integrable_norm_starProjection_sq_stdGaussian
  rw [integral_prod _ (K.integrable_norm_sub_starProjection_sq_stdGaussian_prod f σ)]
  simp only [hin]
  rw [integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop)]
  simp only [integral_const, integral_const_mul, integral_norm_starProjection_sq_stdGaussian,
    probReal_univ, one_smul]
  ring

end Submodule

namespace TauCeti.Probability

variable {ι : Type*}

/-- A standard Gaussian's projections onto mutually orthogonal subspaces are jointly
independent, without requiring these subspaces to span the ambient space. -/
theorem iIndepFun_orthogonalProjectionOnto_stdGaussian (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    iIndepFun (fun i x ↦ (K i).orthogonalProjectionOnto x) (stdGaussian E) := by
  refine iIndepFun_iff_finset.2 fun s ↦ ?_
  let L := ContinuousLinearMap.pi fun i : s ↦ (K i).orthogonalProjectionOnto
  have hG := IsGaussian.hasGaussianLaw_id (μ := stdGaussian E) |>.map_fun L
  apply hG.iIndepFun_of_covariance_inner
  intro i j hij x y
  simp only [L, ContinuousLinearMap.pi_apply, id_eq]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  exact (hK (Subtype.val_injective.ne hij)).inner_eq x.property y.property

/-- The joint projection law is the product of the standard Gaussians on the subspaces. -/
theorem map_orthogonalProjectionOnto_stdGaussian_pi [Fintype ι] (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    (stdGaussian E).map (fun x i ↦ (K i).orthogonalProjectionOnto x) =
      Measure.pi (fun i ↦ stdGaussian (K i)) :=
  ((iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).hasLaw_pi
    (fun i ↦ ⟨by fun_prop, (K i).map_orthogonalProjectionOnto_stdGaussian⟩)).map_eq

/-- Squared lengths of mutually orthogonal Gaussian projections are jointly independent. -/
theorem iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian
    (K : ι → Submodule ℝ E) (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    iIndepFun (fun i x ↦ ‖(K i).orthogonalProjectionOnto x‖ ^ 2) (stdGaussian E) :=
  (iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).comp
    (fun i (x : K i) ↦ ‖x‖ ^ 2) (by fun_prop)

/-- Squared lengths of mutually orthogonal Gaussian projections have the product of the
chi-squared laws with the respective projection ranks. Zero ranks and empty families are allowed. -/
theorem map_norm_sq_orthogonalProjectionOnto_stdGaussian_pi [Fintype ι] (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    (stdGaussian E).map (fun x i ↦ ‖(K i).orthogonalProjectionOnto x‖ ^ 2) =
      Measure.pi (fun i ↦ chiSquaredMeasure (Module.finrank ℝ (K i))) :=
  ((iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian K hK).hasLaw_pi fun i ↦
    ⟨by fun_prop, (K i).map_norm_sq_starProjection_stdGaussian⟩).map_eq

section Multivariate

open scoped Matrix

variable [Fintype ι] [DecidableEq ι]

/-- A centred Gaussian law whose covariance quadratic form is `‖P x‖²`, for the orthogonal
projection `P` onto a subspace `K`, is the image of the standard Gaussian under `P`. -/
theorem multivariateGaussian_zero_eq_map_starProjection_stdGaussian {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hSK : ∀ x, WithLp.ofLp x ⬝ᵥ (S *ᵥ WithLp.ofLp x) = ‖K.starProjection x‖ ^ 2) :
    multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map K.starProjection := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Submodule.inner_starProjection_left_eq_right]
  rw [← charFun_apply, charFun_stdGaussian, hSK]
  simp [neg_div]

/-- **Gaussian vectors with projection covariance.** Under `N(0, S)` with `S` positive
semidefinite and covariance quadratic form `xᵀ S x = ‖P x‖²` for the orthogonal projection `P`
onto a subspace `K`, the squared norm `‖x‖²` has the chi-squared law with `dim K` degrees of
freedom. -/
theorem map_norm_sq_multivariateGaussian_of_dotProduct_mulVec_eq {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hSK : ∀ x, WithLp.ofLp x ⬝ᵥ (S *ᵥ WithLp.ofLp x) = ‖K.starProjection x‖ ^ 2) :
    (multivariateGaussian 0 S).map (fun x ↦ ‖x‖ ^ 2) =
      chiSquaredMeasure (Module.finrank ℝ K) := by
  rw [multivariateGaussian_zero_eq_map_starProjection_stdGaussian hS K hSK,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Submodule.map_norm_sq_starProjection_stdGaussian K

/-- For a unit vector `u`, under the Gaussian law `N(0, I - u uᵀ)`, whose covariance is the
orthogonal projection onto `u⊥`, the squared norm has the chi-squared law with `k - 1` degrees
of freedom, where `k` is the dimension. -/
theorem map_norm_sq_multivariateGaussian_one_sub_vecMulVec {u : EuclideanSpace ℝ ι}
    (hu : ‖u‖ = 1) :
    (multivariateGaussian 0 (1 - Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u))).map
        (fun x ↦ ‖x‖ ^ 2) = chiSquaredMeasure (Fintype.card ι - 1 : ℕ) := by
  set K : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ u)ᗮ
  have hK (x : EuclideanSpace ℝ ι) : ‖K.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, hu,
      @norm_sub_sq_real, norm_smul, real_inner_smul_right, hu, Real.norm_eq_abs, real_inner_comm]
    simp only [one_pow, mul_one, sq_abs, map_one]
    ring
  have hq (x : EuclideanSpace ℝ ι) : WithLp.ofLp x ⬝ᵥ
      ((1 - Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u)) *ᵥ WithLp.ofLp x) =
        ‖K.starProjection x‖ ^ 2 := by
    rw [hK, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.vecMulVec_mulVec,
      dotProduct_smul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, star_trivial, dotProduct_comm
      (WithLp.ofLp u)]
    simp only [dotProduct, sq]
  have hS : (1 - Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    · simpa [star_trivial] using (hq (WithLp.toLp 2 x)).symm ▸ sq_nonneg _
  have hfin : Module.finrank ℝ K = Fintype.card ι - 1 := by
    have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Subsingleton.elim u 0] at hu
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ ι) = (Fintype.card ι - 1) + 1) := ⟨by
      have : 0 < Fintype.card ι := Fintype.card_pos
      simp only [finrank_euclideanSpace]
      omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at hu)
  rw [map_norm_sq_multivariateGaussian_of_dotProduct_mulVec_eq hS K hq, hfin]

end Multivariate

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E}

/-- A standard Gaussian random vector projects to a standard Gaussian on each subspace. -/
theorem HasLaw.orthogonalProjectionOnto_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    (K : Submodule ℝ E) :
    HasLaw (fun ω ↦ K.orthogonalProjectionOnto (X ω)) (stdGaussian K) P :=
  (HasLaw.mk (by fun_prop) K.map_orthogonalProjectionOnto_stdGaussian).fun_comp hX

/-- The squared norm of a Gaussian projection has chi-squared law, including rank zero. -/
theorem HasLaw.norm_sq_orthogonalProjectionOnto_stdGaussian
    (hX : HasLaw X (stdGaussian E) P) (K : Submodule ℝ E) :
    HasLaw (fun ω ↦ ‖K.orthogonalProjectionOnto (X ω)‖ ^ 2)
      (chiSquaredMeasure (Module.finrank ℝ K)) P :=
  (hX.orthogonalProjectionOnto_stdGaussian K).norm_sq_stdGaussian

/-- The joint law of mutually orthogonal projections of a standard Gaussian random vector is
the product of the standard Gaussian laws on the subspaces. -/
theorem HasLaw.pi_orthogonalProjectionOnto_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    {ι : Type*} [Fintype ι] (K : ι → Submodule ℝ E) (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    HasLaw (fun ω i ↦ (K i).orthogonalProjectionOnto (X ω))
      (Measure.pi fun i ↦ stdGaussian (K i)) P :=
  (HasLaw.mk (by fun_prop) (map_orthogonalProjectionOnto_stdGaussian_pi K hK)).fun_comp hX

/-- Mutually orthogonal projections of a standard Gaussian random vector are jointly independent. -/
theorem HasLaw.iIndepFun_orthogonalProjectionOnto_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    {ι : Type*} (K : ι → Submodule ℝ E) (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    iIndepFun (fun i ω ↦ (K i).orthogonalProjectionOnto (X ω)) P := by
  let _ := hX.isProbabilityMeasure
  refine iIndepFun_iff_finset.2 fun s ↦ ?_
  exact (iIndepFun_iff_hasLaw_pi_pi
    (fun i : s ↦ hX.orthogonalProjectionOnto_stdGaussian (K i))).2
    (hX.pi_orthogonalProjectionOnto_stdGaussian (fun i : s ↦ K i)
      (fun _ _ hij ↦ hK (Subtype.val_injective.ne hij)))

/-- Projections of a standard Gaussian onto two orthogonal subspaces are independent. -/
theorem HasLaw.indepFun_orthogonalProjectionOnto_stdGaussian
    (hX : HasLaw X (stdGaussian E) P) {K L : Submodule ℝ E} (hKL : K ⟂ L) :
    IndepFun (fun ω ↦ K.orthogonalProjectionOnto (X ω))
      (fun ω ↦ L.orthogonalProjectionOnto (X ω)) P := by
  let V : Bool → Submodule ℝ E := fun b ↦ if b then L else K
  have hV : Pairwise fun i j ↦ V i ⟂ V j := by
    intro i j hij
    cases i <;> cases j <;> simp_all [V, hKL.symm]
  exact (hX.iIndepFun_orthogonalProjectionOnto_stdGaussian V hV).indepFun
    (i := false) (j := true) (by decide)

/-- Squared lengths of mutually orthogonal projections of a standard Gaussian random vector
are jointly independent. -/
theorem HasLaw.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian
    (hX : HasLaw X (stdGaussian E) P) {ι : Type*} (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    iIndepFun (fun i ω ↦ ‖(K i).orthogonalProjectionOnto (X ω)‖ ^ 2) P :=
  (hX.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).comp
    (fun i (x : K i) ↦ ‖x‖ ^ 2) (by fun_prop)

/-- The squared norms of mutually orthogonal projections of a standard Gaussian random vector
have the product of chi-squared laws, with degrees equal to the projection ranks. -/
theorem HasLaw.pi_norm_sq_orthogonalProjectionOnto_stdGaussian
    (hX : HasLaw X (stdGaussian E) P) {ι : Type*} [Fintype ι] (K : ι → Submodule ℝ E)
    (hK : Pairwise fun i j ↦ K i ⟂ K j) :
    HasLaw (fun ω i ↦ ‖(K i).orthogonalProjectionOnto (X ω)‖ ^ 2)
      (Measure.pi fun i ↦ chiSquaredMeasure (Module.finrank ℝ (K i))) P :=
  (HasLaw.mk (by fun_prop) (map_norm_sq_orthogonalProjectionOnto_stdGaussian_pi K hK)).fun_comp hX

end ProbabilityTheory
