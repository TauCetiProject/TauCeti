/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Eigenmap.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Laplacian
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Normalized spherical eigenmaps

An orthonormal basis of the degree-`d` spherical harmonics on `Sᵐ` gives a smooth map
into Euclidean space by evaluation. For `m ≥ 1` and `d ≥ 1`, rescaling this map by
`√(m Vol(Sᵐ) / (λ N))`, where `λ = d (d + m - 1)` and `N` is the size of the basis,
makes its differential preserve the round metric. Its image lies on the sphere of
radius `√(m / λ)`, and its Euclidean mean curvature vector is `-(λ / m)` times
its position. Thus the metric and mean curvature normalizations agree.

The construction uses the sum-of-squares and derivative identities of the spherical
harmonic space. The mean curvature equation uses the coordinate Laplacian formula for
Euclidean isometric immersions. All statements concern the Euclidean-valued map;
no manifold structure on a sphere of a different radius is installed here.
-/

public section

open Bundle Manifold MeasureTheory Metric Module Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold.Eigenmap

variable {m d : ℕ} {ι : Type*} [Fintype ι]

local notation "Sₘ" => sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
local notation "volₘ" => riemannianVolume (𝓡 m) Sₘ

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Evaluation in an orthonormal harmonic basis, normalized to preserve the round metric
in positive degree and positive source dimension. -/
def normalizedMap (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (x : Sₘ) :
    EuclideanSpace ℝ ι :=
  √((m : ℝ) * (volₘ).real univ /
    ((d : ℝ) * (d + m - 1) * Fintype.card ι)) •
      WithLp.toLp 2 (fun i ↦ toContinuousMap m d (b i) x)

/-- The coordinates of the normalized evaluation map. -/
@[simp]
theorem normalizedMap_apply (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (x : Sₘ) (i : ι) :
    normalizedMap b x i =
      √((m : ℝ) * (volₘ).real univ /
        ((d : ℝ) * (d + m - 1) * Fintype.card ι)) * toContinuousMap m d (b i) x :=
  (rfl)

private theorem eigenvalue_pos (hm : 1 ≤ m) (hd : 1 ≤ d) :
    0 < (d : ℝ) * (d + m - 1) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (by linarith) (by linarith)

/-- The normalized evaluation map is smooth. This also holds for degree zero. -/
theorem contMDiff_normalizedMap (b : OrthonormalBasis ι ℝ (harmonicsL2 m d))
    {k : ℕ∞ω} : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ ι) k (normalizedMap b) := by
  have h : ContMDiff (𝓡 m) 𝓘(ℝ, ι → ℝ) k
      (fun x : Sₘ ↦ fun i ↦ toContinuousMap m d (b i) x) :=
    contMDiff_pi_module_iff.mpr fun i ↦ contMDiff_toContinuousMap m d (b i)
  exact ((√((m : ℝ) * (volₘ).real univ /
    ((d : ℝ) * (d + m - 1) * Fintype.card ι)) •
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap).contMDiff.comp h)

/-- The differential of the normalized map, coordinate by coordinate. -/
theorem mvfderiv_normalizedMap_apply (b : OrthonormalBasis ι ℝ (harmonicsL2 m d))
    (x : Sₘ) (v : TangentSpace (𝓡 m) x) (i : ι) :
    mvfderiv (𝓡 m) (normalizedMap b) x v i =
      √((m : ℝ) * (volₘ).real univ /
        ((d : ℝ) * (d + m - 1) * Fintype.card ι)) *
          mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v := by
  have hproj := (EuclideanSpace.proj i).mvfderiv_comp_apply
    ((contMDiff_normalizedMap b (k := 1)).mdifferentiableAt one_ne_zero) v
  have heq : EuclideanSpace.proj i ∘ normalizedMap b =
      √((m : ℝ) * (volₘ).real univ /
        ((d : ℝ) * (d + m - 1) * Fintype.card ι)) •
          ⇑(toContinuousMap m d (b i)) := by
    ext y
    exact normalizedMap_apply b y i
  rw [heq, mvfderiv_const_smul_field] at hproj
  exact hproj.symm

/-- The image has squared radius `m / (d (d + m - 1))`. -/
theorem norm_normalizedMap_sq
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (x : Sₘ) :
    ‖normalizedMap b x‖ ^ 2 = (m : ℝ) / ((d : ℝ) * (d + m - 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [normalizedMap]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [normalizedMap]
  have hN : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis) ▸ finrank_harmonicsL2_pos m d hm
  have hEig := eigenvalue_pos hm hd
  set c : ℝ := √((m : ℝ) * (volₘ).real univ /
    ((d : ℝ) * (d + m - 1) * Fintype.card ι)) with hc
  calc
    ‖normalizedMap b x‖ ^ 2 = c ^ 2 * ∑ i, toContinuousMap m d (b i) x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.inner_apply, normalizedMap_apply, ← hc]
      ring
    _ = _ := by
      rw [hc, Real.sq_sqrt (by positivity), sum_toContinuousMap_sq_eq_card_div_volume]
      field_simp [(eigenvalue_pos hm hd).ne', hN.ne',
        (measureReal_univ_pos (μ := volₘ)).ne']

/-- The differential preserves the round metric. -/
theorem inner_mvfderiv_normalizedMap (hd : 1 ≤ d)
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (x : Sₘ)
    (v w : TangentSpace (𝓡 m) x) :
    ⟪mvfderiv (𝓡 m) (normalizedMap b) x v,
      mvfderiv (𝓡 m) (normalizedMap b) x w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdim : finrank ℝ (TangentSpace (𝓡 0) x) = 0 := by
      rw [TauCeti.finrank_tangentSpace]
      simp
    obtain rfl : v = 0 := finrank_zero_iff_forall_zero.mp hdim v
    simp
  have hN : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis) ▸ finrank_harmonicsL2_pos m d hm
  have hEig := eigenvalue_pos hm hd
  set c : ℝ := √((m : ℝ) * (volₘ).real univ /
    ((d : ℝ) * (d + m - 1) * Fintype.card ι)) with hc
  calc
    _ = c ^ 2 * ∑ i, mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x v *
        mvfderiv (𝓡 m) (toContinuousMap m d (b i)) x w := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.inner_apply, mvfderiv_normalizedMap_apply, mvfderiv_normalizedMap_apply, ← hc]
      ring
    _ = _ := by
      rw [hc, Real.sq_sqrt (by positivity), sum_mvfderiv_mul_mvfderiv]
      field_simp [(eigenvalue_pos hm hd).ne', hN.ne',
        (measureReal_univ_pos (μ := volₘ)).ne',
        (Nat.cast_ne_zero.mpr (by omega : m ≠ 0) : (m : ℝ) ≠ 0),
        (mul_ne_zero_iff.mp (eigenvalue_pos hm hd).ne').2]

/-- The image lies at radius `√(m / λ)`, with `λ = d (d + m - 1)`. -/
@[simp]
theorem norm_normalizedMap
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (x : Sₘ) :
    ‖normalizedMap b x‖ = √((m : ℝ) / ((d : ℝ) * (d + m - 1))) := by
  rw [← norm_normalizedMap_sq b x, Real.sqrt_sq (norm_nonneg _)]

/-- The normalized evaluation map is a smooth immersion in positive degree. -/
theorem isImmersion_normalizedMap (hd : 1 ≤ d)
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) :
    IsImmersion (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ (normalizedMap b) := by
  apply (contMDiff_normalizedMap b).isImmersion_of_injective_mfderiv (by simp)
  intro x
  rw [← injective_mvfderiv_iff]
  exact ((mvfderiv (𝓡 m) (normalizedMap b) x).toLinearMap.isometryOfInner
    (inner_mvfderiv_normalizedMap hd b x)).injective

/-- Each coordinate of the normalized map satisfies the degree-`d` spherical eigen-equation. -/
theorem laplaceBeltrami_normalizedMap_apply
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (x : Sₘ) (i : ι) :
    laplaceBeltrami (𝓡 m) (fun y ↦ normalizedMap b y i) x =
      -((d : ℝ) * (d + m - 1)) * normalizedMap b x i := by
  have heq : (fun y ↦ normalizedMap b y i) =
      √((m : ℝ) * (volₘ).real univ /
        ((d : ℝ) * (d + m - 1) * Fintype.card ι)) •
          ⇑(toContinuousMap m d (b i)) := funext fun y ↦ normalizedMap_apply b y i
  rw [heq, laplaceBeltrami_smul _ _ (contMDiff_toContinuousMap m d (b i) (k := 2)),
    laplaceBeltrami_toContinuousMap, normalizedMap_apply]
  ring

/-- The Euclidean mean curvature is `-(λ / m) F`, with `λ = d (d + m - 1)`.
In positive degree and dimension the coefficient is the reciprocal of the squared radius
of the image sphere. In dimension zero both sides vanish. -/
theorem immersionMeanCurvatureVector_normalizedMap (hd : 1 ≤ d)
    (b : OrthonormalBasis ι ℝ (harmonicsL2 m d)) (x : Sₘ) :
    (immersionMeanCurvatureVector (I := 𝓡 m)
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
        (normalizedMap b) x : EuclideanSpace ℝ ι) =
      -((d : ℝ) * (d + m - 1) / m) • normalizedMap b x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, div_zero, neg_zero, zero_smul]
    exact immersionMeanCurvatureVector_eq_zero_of_finrank_eq_zero (by simp)
  classical
  apply (immersionMeanCurvatureVector_eq_neg_smul_iff_laplaceBeltrami_inner_eq_neg_mul
    (contMDiff_normalizedMap b (k := 2) x)
    (Filter.Eventually.of_forall fun y v w ↦
      (inner_mvfderiv_normalizedMap hd b y v w).symm)
    (by simpa using (by omega : m ≠ 0)) _).mpr
  intro e
  have hs (i : ι) : ContMDiff (𝓡 m) 𝓘(ℝ) 2 (fun y ↦ normalizedMap b y i) :=
    (EuclideanSpace.proj i).contMDiff.comp (contMDiff_normalizedMap b)
  have heq : (fun y ↦ ⟪normalizedMap b y, e⟫_ℝ) =
      ∑ i, e i • (fun y ↦ normalizedMap b y i) := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, Real.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq, (𝓡 m).laplaceBeltrami_sum _ (fun i _ ↦ (hs i).const_smul (e i)) x]
  simp_rw [laplaceBeltrami_smul _ _ (hs _), laplaceBeltrami_normalizedMap_apply]
  simp only [finrank_euclideanSpace_fin]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hm0, PiLp.inner_apply, Finset.mul_sum]
  simp only [Real.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

end TauCeti.Manifold.Eigenmap
