/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Analysis.Matrix.SampleCovariance.Companion
public import TauCeti.Probability.Distributions.MarchenkoPastur.Companion
public import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Analysis.Matrix.Polarization
import TauCeti.Analysis.Matrix.Resolvent.Companion
import TauCeti.Analysis.Matrix.Resolvent.Outlier
import TauCeti.Analysis.Matrix.SampleCovariance.Measurable
import TauCeti.Analysis.Matrix.SampleCovariance.OperatorNorm
import TauCeti.Analysis.SpecificLimits.NatSub
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Probability.Independence.Matrix
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.Moments.SubGaussian.LinearForms
import TauCeti.Probability.RandomMatrix.QuadraticForm
import TauCeti.Probability.RandomMatrix.SampleCovariance.Edge
import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur
import TauCeti.Probability.StrongLaw
import TauCeti.Topology.Order.Lattice

/-!
# The companion of a sample covariance matrix in an independent direction

Let `Xₙ` be the top-left `q(n) × n` corner of one infinite array, where `q(n) / n → y > 0`. The
entries of the array are independent with a common centred law of unit second absolute moment and
finite fourth moment. The companion `Xₙᴴ Xₙ / n` (`TauCeti.sampleCovarianceCompanion`) of the sample
covariance `Xₙ Xₙᴴ / n` has the same largest eigenvalue, which tends to the edge `(1 + √y)²` of the
Marchenko–Pastur law `MP_y`. Let `uₙ = (v₀, …, v_{n - 1}) / √n`, where the `vⱼ` are i.i.d.
sub-Gaussian variables independent of `Xₙᴴ Xₙ / n`. Then almost surely the quadratic forms
`uₙᴴ (Xₙᴴ Xₙ / n - t)⁻¹ uₙ` tend to `E|v₀|² m(t)` at every real `t > (1 + √y)²`, where `m` is the
companion transform of `MP_y`. In spiked models the directions are the conjugates of finitely many
further rows of the data array, divided by `√n`, and these rows are excluded from the corner `Xₙ`.
The limit of the corresponding matrix of sesquilinear forms is `m(t) • 1`.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_sampleCovarianceCompanion`: the largest
  eigenvalue of the companion tends to `(1 + √y)²`.
* `TauCeti.Probability.ae_tendsto_normalizedResolventTrace_sampleCovarianceCompanion`: the
  normalized resolvent traces of the companion tend to the companion transform of `MP_y`.
* `ae_forall_tendsto_star_dotProduct_inv_sampleCovarianceCompanion_sub_smul_one_mulVec`, in the
  namespace `TauCeti.Probability`: the isotropic law in an independent direction, at every real
  point above the edge.
* `ae_forall_tendsto_conjTranspose_mul_inv_sampleCovarianceCompanion_sub_smul_one_mul`, in the same
  namespace: the isotropic law in the directions of finitely many further rows, for sub-Gaussian
  entries, at every real point above the edge.

## References

* J. Baik, J. W. Silverstein, *Eigenvalues of large sample covariance matrices of spiked
  population models*, J. Multivariate Anal. 97 (2006), 1382–1408.
* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : ℕ × ℕ → Ω → ℂ} {ν : Measure ℂ}
  {K : ℝ≥0} {y : ℝ≥0} {q : ℕ → ℕ}

/-- **The largest eigenvalue of the companion.** Let the entries of an array indexed by `ℕ × ℕ` be
independent complex variables with a common centred law `ν` of unit second absolute moment and
finite fourth moment. Let `q(n) / n → y > 0`, and let `Xₙ` be the top-left `q(n) × n` corner. Then
almost surely the largest eigenvalue of the companion `Xₙᴴ Xₙ / n` of the sample covariance tends to
the Marchenko–Pastur edge `(1 + √y)²`. -/
theorem ae_tendsto_iSup_eigenvalues_sampleCovarianceCompanion (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (h4 : MemLp id 4 ν) (hy : 0 < y) (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      ⨆ j, (isHermitian_sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n).eigenvalues j) atTop
        (𝓝 ((1 + √y) ^ 2)) := by
  obtain ⟨q', _, hev, hq'⟩ :=
    hq.exists_neZero_and_eventually_eq_of_natCast_div (NNReal.coe_pos.2 hy)
  filter_upwards [ae_tendsto_eigenvalues₀_zero_sampleCovariance hx hindep hmean hvar h4 hy hq']
    with ω hω
  refine hω.congr' (hev.mono fun n hn ↦ ?_)
  have hC : (1 / (Fintype.card (Fin n) : ℝ)) • ((Matrix.of fun (i : Fin (q' n)) (j : Fin n) ↦
      x (i, j) ω)ᴴ * Matrix.of fun (i : Fin (q' n)) (j : Fin n) ↦ x (i, j) ω) =
        sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n := by
    rw [sampleCovarianceCompanion_def, Fintype.card_fin, hn]
  rw [eigenvalues₀_zero_sampleCovariance, ← iSup_eigenvalues_smul_conjTranspose_mul_self _
    (hC ▸ isHermitian_sampleCovarianceCompanion _ _ _)]
  congr! 3

/-- **The resolvent trace of the companion.** Let the entries of an array indexed by `ℕ × ℕ` be
independent complex variables with a common centred law `ν` of unit second absolute moment. Let
`q(n) / n → y > 0`, and let `Xₙ` be the top-left `q(n) × n` corner. Then almost surely the
normalized trace of `(Xₙᴴ Xₙ / n - z)⁻¹` tends to the companion transform of `MP_y` at every
non-real point `z`. -/
theorem ae_tendsto_normalizedResolventTrace_sampleCovarianceCompanion (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦
      (sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z) atTop
        (𝓝 (marchenkoPasturCompanion y z)) := by
  obtain ⟨q', _, hev, hq'⟩ :=
    hq.exists_neZero_and_eventually_eq_of_natCast_div (NNReal.coe_pos.2 hy)
  filter_upwards [marchenkoPastur_ae hx hindep hmean hvar hy hq'] with ω hω z hz
  refine Tendsto.congr' (hev.mono fun n hn ↦ congrArg
    (fun r ↦ (sampleCovarianceCompanion (fun ij ↦ x ij ω) r n).normalizedResolventTrace z) hn) ?_
  -- Work with a nonempty column type.
  rw [← tendsto_add_atTop_iff_nat 1, marchenkoPasturCompanion_def]
  refine (tendsto_resolventTransform_sampleCovariance_companion (n := fun n ↦ n + 1) _
    ((tendsto_add_atTop_iff_nat 1).2 hq') ((tendsto_add_atTop_iff_nat 1).2 hω) hz).congr fun n ↦ ?_
  dsimp only
  rw [resolventTransform_spectralMeasure _ _ (IsHermitian.notMem_spectrum_of_im_ne_zero
    ((isHermitian_conjTranspose_mul_self _).smul (.all _)) hz), sampleCovarianceCompanion_def]

variable {v : ℕ → Ω → ℂ} {ν₀ : Measure ℂ}

/-- **The isotropic law for the companion in an independent direction.** Let the entries of an array
indexed by `ℕ × ℕ` be independent complex variables with a common centred law `ν` of unit second
absolute moment and finite fourth moment. Let `q(n) / n → y > 0`, and let `Xₙ` be the top-left
`q(n) × n` corner. Let `v₀, v₁, …` be independent sub-Gaussian complex variables with a common law
`ν₀` such that `(v₀, …, v_{n - 1})` is independent of the companion `Xₙᴴ Xₙ / n` for every `n`, and
let `uₙ` be this vector divided by `√n`. Then almost surely `uₙᴴ (Xₙᴴ Xₙ / n - t)⁻¹ uₙ` tends to
`E|v₀|² m(t)` at every real `t > (1 + √y)²`, where `m` is the companion transform of `MP_y`. -/
theorem ae_forall_tendsto_star_dotProduct_inv_sampleCovarianceCompanion_sub_smul_one_mulVec
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (h4 : MemLp id 4 ν) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) (hv : ∀ j, HasLaw (v j) ν₀ P)
    (hvind : iIndepFun v P) (hvsub : ∀ j, IsSubgaussianVector (v j) K P)
    (hxv : ∀ n, IndepFun (fun ω ↦ sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n)
      (fun ω (j : Fin n) ↦ v j ω) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦
      star (fun j : Fin n ↦ (((√n)⁻¹ : ℝ) : ℂ) * v j ω) ⬝ᵥ
        (sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n - (t : ℂ) • 1)⁻¹ *ᵥ
          fun j : Fin n ↦ (((√n)⁻¹ : ℝ) : ℂ) * v j ω) atTop
        (𝓝 (((∫ z, ‖z‖ ^ 2 ∂ν₀) * marchenkoPasturCompanion y t : ℝ) : ℂ)) := by
  have : IsProbabilityMeasure P := hvind.isProbabilityMeasure
  have : IsProbabilityMeasure ν₀ := (hv 0).isProbabilityMeasure_iff.1 ‹_›
  have hint : Integrable (fun z ↦ ‖z‖ ^ 2) ν₀ :=
    (((hv 0).isSubgaussianVector_id_iff.2 (hvsub 0)).memLp 2).integrable_norm_pow two_ne_zero
  -- The law holds simultaneously at the non-real points of a countable dense set `D`.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hD : ∀ᵐ ω ∂P, ∀ z ∈ D, z.im ≠ 0 → Tendsto (fun n ↦
      star (fun j : Fin n ↦ (((√n)⁻¹ : ℝ) : ℂ) * v j ω) ⬝ᵥ
        (sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n - z • 1)⁻¹ *ᵥ
          (fun j : Fin n ↦ (((√n)⁻¹ : ℝ) : ℂ) * v j ω) - ((∫ z, ‖z‖ ^ 2 ∂ν₀ : ℝ) : ℂ) *
            (sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z)
          atTop (𝓝 0) := by
    refine (ae_ball_iff hDc).2 fun z _ ↦ eventually_imp_distrib_left.2 fun hz ↦ ?_
    exact ae_tendsto_star_dotProduct_inv_sub_smul_one_mulVec_sub_mul_normalizedResolventTrace
      (v := fun _ ↦ ∫ z, ‖z‖ ^ 2 ∂ν₀) (fun n ↦ hvind.precomp Fin.val_injective) (fun _ j ↦ hvsub j)
      (fun _ j ↦ (hv j).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop))
      (fun n ↦ (measurable_sampleCovarianceCompanion (q n) n).comp_aemeasurable
        (aemeasurable_pi_iff.2 fun ij ↦ (hx ij).aemeasurable))
      (fun n ↦ .of_forall fun ω ↦ isHermitian_sampleCovarianceCompanion _ (q n) n) hxv hz
  filter_upwards [hD,
    ae_tendsto_iSup_eigenvalues_sampleCovarianceCompanion hx hindep hmean hvar h4 hy hq,
    ae_tendsto_normalizedResolventTrace_sampleCovarianceCompanion hx hindep hmean hvar hy hq,
    ae_tendsto_sum_norm_inv_sqrt_smul_sq hv (fun _ _ h ↦ hvind.indepFun h) hint]
    with ω hωD hedge htrace hnorm t ht
  simp only [Complex.real_smul] at hnorm
  -- Pass from the upper half-plane to the real axis above the edge.
  let U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : (𝓝[U ∩ D] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <|
    closure_minimal (hDd.open_subset_closure_inter hU) isClosed_closure
      (by simp [U, Complex.closure_setOfPred_lt_im])
  have hcont : ContinuousAt (marchenkoPasturCompanion y : ℂ → ℂ) (t : ℂ) :=
    (hasDerivAt_marchenkoPasturCompanion (by simpa using notMem_support_marchenkoPastur_of_lt ht)
      (Complex.ofReal_ne_zero.2 (pos_of_one_add_sqrt_sq_lt ht).ne')).continuousAt
  rw [Complex.ofReal_mul, ← marchenkoPasturCompanion_ofReal]
  refine tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds
    (fun n ↦ isHermitian_sampleCovarianceCompanion (fun ij ↦ x ij ω) (q n) n)
    (l' := 𝓝[U ∩ D] (t : ℂ))
    (hnorm.eventually (ge_mem_nhds (lt_add_one _)))
    (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup hedge) ht nhdsWithin_le_nhds
    (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    ((hcont.tendsto.const_mul _).mono_left nhdsWithin_le_nhds)
  have h := (hωD z hz.2 (ne_of_gt hz.1)).add
    ((htrace z (ne_of_gt hz.1)).const_mul ((∫ z, ‖z‖ ^ 2 ∂ν₀ : ℝ) : ℂ))
  simpa only [sub_add_cancel, zero_add] using h

/-! ### The isotropic law in the direction of finitely many rows -/

section Rows

variable {r : ℕ}

/-- The combinations of the first `r` rows of the array with coefficients `a` have a common law in
all columns, with second moment `∑ i, ‖a i‖ ^ 2`. -/
private lemma exists_hasLaw_sum_star_mul (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (a : Fin r → ℂ) :
    ∃ ν₀ : Measure ℂ, (∀ j : ℕ, HasLaw (fun ω ↦ ∑ i : Fin r, star (x (i, j) ω) * a i) ν₀ P) ∧
      ∫ z, ‖z‖ ^ 2 ∂ν₀ = ∑ i, ‖a i‖ ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hstar : Measurable (star : ℂ → ℂ) := continuous_star.measurable
  have hcol (j : ℕ) := (Prod.mk_left_injective j).comp (Fin.val_injective (n := r))
  have hlaw (j : ℕ) := iIndepFun.hasLaw_sum_mul (X := fun (i : Fin r) ω ↦ star (x (i, j) ω))
    (s := Finset.univ) ((hindep.precomp ((hcol j).comp Subtype.val_injective)).comp (fun _ ↦ star)
      fun _ ↦ hstar) (fun i _ ↦ (hasLaw_map hstar.aemeasurable).fun_comp (hx (i, j))) a
  simp only [mul_comm (a _)] at hlaw
  refine ⟨_, hlaw, ?_⟩
  have h1 (i : Fin r) : ∫ ω, ‖x (i, 0) ω‖ ^ 2 ∂P = 1 :=
    ((hx (i, 0)).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)).trans hvar
  rw [← (hlaw 0).integral_comp (by fun_prop)]
  exact (integral_norm_sum_star_mul_sq_of_pairwise_indepFun (fun i _ ↦ (hsub (_, 0)).memLp 2)
    (fun i _ ↦ (hsub (_, 0)).integral_eq_zero)
    (fun _ _ _ _ ↦ (hindep.precomp (hcol 0)).indepFun) a).trans
      (Finset.sum_congr rfl fun i _ ↦ (congrArg _ (h1 i)).trans (mul_one _))

/-- The companion of the rows `r, r + 1, …` of the array is independent of the combinations of its
first `r` rows. -/
private lemma indepFun_sampleCovarianceCompanion_sum_star_mul (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (a : Fin r → ℂ) (s n : ℕ) :
    IndepFun (fun ω ↦ sampleCovarianceCompanion (fun ij ↦ x (ij.1 + r, ij.2) ω) s n)
      (fun ω (j : Fin n) ↦ ∑ i : Fin r, star (x (i, j) ω) * a i) P :=
  (hindep.indepFun_rows_sum_star_mul (fun ij ↦ (hx ij).aemeasurable) continuous_star.measurable
    (f := (· + r)) (g := Fin.val) (s := Finset.univ) (fun k i _ ↦ by omega) a).comp
      (ψ := fun (z : ℕ → ℂ) (j : Fin n) ↦ z j) (measurable_sampleCovarianceCompanion s n)
      (by fun_prop)

/-- **The isotropic law for the companion in the direction of finitely many independent rows.** Let
the entries of an array indexed by `ℕ × ℕ` be independent sub-Gaussian complex variables with a
common law of unit second absolute moment. Let `q(n) / n → y > 0`, let `Xₙ` be the `q(n) × n` matrix
of the first `n` entries of the rows `r, …, r + q(n) - 1`, and let `Uₙ` be the `n × r` matrix whose
columns are the conjugates of the first `n` entries of the rows `0, …, r - 1`, divided by `√n`.
Then almost surely `Uₙᴴ (Xₙᴴ Xₙ / n - t)⁻¹ Uₙ` tends to `m(t) • 1` at every real `t > (1 + √y)²`,
where `m` is the companion transform of `MP_y`. -/
theorem ae_forall_tendsto_conjTranspose_mul_inv_sampleCovarianceCompanion_sub_smul_one_mul
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦
      (Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω))ᴴ *
        (sampleCovarianceCompanion (fun ij ↦ x (ij.1 + r, ij.2) ω) (q n) n - (t : ℂ) • 1)⁻¹ *
          Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)) atTop
        (𝓝 (((marchenkoPasturCompanion y t : ℝ) : ℂ) • 1)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hx (0, 0)).isProbabilityMeasure_iff.1 ‹_›
  have hν : IsSubgaussianVector id K ν := (hx (0, 0)).isSubgaussianVector_id_iff.2 (hsub (0, 0))
  have hinj : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + r, ij.2) :=
    (add_left_injective r).prodMap Function.injective_id
  have hcol (k : ℕ) := (Prod.mk_left_injective k).comp (Fin.val_injective (n := r))
  have hrows := (Fin.val_injective (n := r)).prodMap (Function.injective_id (α := ℕ))
  choose ν₀ hlaw hsq using exists_hasLaw_sum_star_mul (r := r) hx hindep hvar hsub
  let a (i j : Fin r) (c : ℂ) : Fin r → ℂ := Pi.single i 1 + c • Pi.single j 1
  have hdir := ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    (ae_ball_iff (Set.toFinite ({0, 1, Complex.I} : Set ℂ)).countable).2 fun c _ ↦
      ae_forall_tendsto_star_dotProduct_inv_sampleCovarianceCompanion_sub_smul_one_mulVec
        (fun ij ↦ hx _) (hindep.precomp hinj) hν.integral_eq_zero hvar (hν.memLp 4) hy hq
        (hlaw (a i j c)) ((hindep.precomp hrows).iIndepFun_sum_star_mul
          (fun ij ↦ (hx _).aemeasurable) continuous_star.measurable Finset.univ (a i j c))
        (fun k ↦ (hindep.precomp (hcol k)).isSubgaussianVector_sum_star_mul
          (fun i _ ↦ hsub (i, k)) _) fun n ↦
            indepFun_sampleCovarianceCompanion_sum_star_mul hx hindep (a i j c) (q n) n
  filter_upwards [hdir] with ω hω t ht
  refine tendsto_of_forall_tendsto_star_dotProduct_mulVec fun i j c hc ↦ ?_
  have h := hω i j c hc t ht
  have hd (n : ℕ) : (fun k : Fin n ↦ (((√n)⁻¹ : ℝ) : ℂ) *
      ∑ l : Fin r, star (x (l, k) ω) * a i j c l) =
      (Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)) *ᵥ
        a i j c := by
    funext k
    simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, mul_assoc]
  rw [hsq, Complex.ofReal_mul, ← RCLike.ofReal_eq_complex_ofReal,
    ofReal_sum_norm_sq_eq_dotProduct_star_self, mul_comm] at h
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact h.congr fun n ↦ (congrArg (fun u ↦ star u ⬝ᵥ _ *ᵥ u) (hd n)).trans
    (Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec _ _ _ _ _).symm

end Rows

end TauCeti.Probability
