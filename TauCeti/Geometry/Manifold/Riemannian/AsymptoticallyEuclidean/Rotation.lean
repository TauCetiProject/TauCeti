/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Rotating the coordinates of an asymptotically Euclidean end

A change between two asymptotically Euclidean parametrizations of the same end is a linear
isometry `A` followed by a translation, up to lower order terms
(`TauCeti.exists_isSymbolAtInfinity_sub_of_pullback`). This file treats the linear isometry: the
coordinate ADM flux, and hence the mass, of an end does not change when its coordinates are
rotated by `A`.

Write `aₖᵢ = (A eᵢ)ₖ` for the matrix of `A` in the standard basis `eᵢ`, an orthogonal matrix. In
the coordinates `x ↦ A x` the metric coefficients `g_ij` become
`g'ᵢⱼ(x) = Σₖₗ aₖᵢ gₖₗ(A x) aₗⱼ`. By the chain rule the vector field
`Vⱼ = Σᵢ (∂ᵢ gᵢⱼ - ∂ⱼ gᵢᵢ)` of the flux integrand transforms as a vector,
`V'ⱼ(x) = Σₗ aₗⱼ Vₗ(A x)`, since both its divergence part and its trace part are contractions of the
derivative of `g` against the orthonormal frame `A eᵢ`. Pairing with the unit normal `x / |x|`,
the flux density of `g'` at `x` is the flux density of `g` at `A x`
(`TauCeti.coordinateFluxIntegrand_comp_linearIsometryEquiv`). As `A` preserves the spheres about
the origin and their area measure, the normalized fluxes of `g'` and `g` agree at every radius
(`TauCeti.normalizedCoordinateFlux_comp_linearIsometryEquiv`).

On a Riemannian manifold, the coefficients pulled back along `φ ∘ L`, for any continuous linear
map `L` of `ℝⁿ`, are those of `φ` transformed in this way
(`TauCeti.pullbackMetricCoeff_comp_continuousLinearMap`). The parametrization
`φ ∘ A` of an asymptotically Euclidean end `φ` of order `t` is again an end of order `t` on the
same exterior (`TauCeti.IsAsymptoticallyEuclideanEnd.comp_linearIsometryEquiv`, and conversely
`TauCeti.isAsymptoticallyEuclideanEnd_comp_linearIsometryEquiv_iff`), with the flux of
`φ` at every radius beyond the excised ball
(`TauCeti.IsAsymptoticallyEuclideanEnd.normalizedCoordinateFlux_comp_linearIsometryEquiv`), so
with the mass of `φ`
(`IsAsymptoticallyEuclideanEnd.tendsto_normalizedCoordinateFlux_comp_linearIsometryEquiv_iff`).

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §4.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), Theorem 9.6.
-/

public section

open Bundle Function Manifold MeasureTheory Metric Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {n : ℕ}

/-! ### The matrix of a linear isometry -/

/-- The matrix `aₖᵢ = (A eᵢ)ₖ` of a linear isometry `A` of `ℝⁿ` has transpose the matrix of
`A⁻¹`: `aₖᵢ = ⟪A eᵢ, eₖ⟫ = ⟪eᵢ, A⁻¹ eₖ⟫`. -/
private theorem linearIsometryEquiv_apply_single_eq_symm
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    A (EuclideanSpace.single i 1) k = A.symm (EuclideanSpace.single k 1) i := by
  have h := A.inner_map_eq_flip (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul, conj_trivial] using h

/-- The columns of the matrix `aₖᵢ = (A eᵢ)ₖ` of a linear isometry `A` of `ℝⁿ` are orthonormal:
`Σₖ aₖᵢ aₖⱼ = ⟪A eᵢ, A eⱼ⟫ = δᵢⱼ`. -/
private theorem sum_linearIsometryEquiv_apply_single_mul
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∑ k, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) k =
      if i = j then 1 else 0 := by
  have h := A.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left, PiLp.single_apply] at h
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- A linear isometry of `ℝⁿ` maps the exterior of a ball about the origin into itself. -/
private theorem mapsTo_linearIsometryEquiv_compl_closedBall
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    MapsTo A (closedBall 0 R)ᶜ (closedBall 0 R)ᶜ := fun x hx ↦ by
  rwa [mem_compl_iff, mem_closedBall_zero_iff, A.norm_map, ← mem_closedBall_zero_iff]

/-! ### The flux in rotated coordinates -/

/-- The vector field `Vⱼ = Σᵢ (∂ᵢ g'ᵢⱼ - ∂ⱼ g'ᵢᵢ)` of the rotated coefficients
`g'ᵢⱼ(x) = Σₖₗ aₖᵢ gₖₗ(A x) aₗⱼ` at `x`: its divergence part is `Σₗ aₗⱼ Σₖ ∂ₖ gₖₗ(A x)` and its
trace part is `Σₖ D gₖₖ(A x) (A eⱼ)`. -/
private theorem sum_fderiv_sub_fderiv_comp_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) (A x)) (j : Fin n) :
    ∑ i, (fderiv ℝ (fun y ↦ ∑ k, ∑ l, A (EuclideanSpace.single i 1) k * g (A y) k l *
        A (EuclideanSpace.single j 1) l) x (EuclideanSpace.single i 1) -
      fderiv ℝ (fun y ↦ ∑ k, ∑ l, A (EuclideanSpace.single i 1) k * g (A y) k l *
        A (EuclideanSpace.single i 1) l) x (EuclideanSpace.single j 1)) =
      ∑ k, ∑ l, A (EuclideanSpace.single j 1) l *
          fderiv ℝ (fun y ↦ g y k l) (A x) (EuclideanSpace.single k 1) -
        ∑ k, fderiv ℝ (fun y ↦ g y k k) (A x) (A (EuclideanSpace.single j 1)) := by
  -- The chain rule: `∂ₘ g'ᵢⱼ(x) = Σₖₗ aₖᵢ aₗⱼ D gₖₗ(A x) (A eₘ)`.
  have hd (i j m : Fin n) : fderiv ℝ (fun y ↦ ∑ k, ∑ l, A (EuclideanSpace.single i 1) k *
      g (A y) k l * A (EuclideanSpace.single j 1) l) x (EuclideanSpace.single m 1) =
        ∑ k, ∑ l, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l *
          fderiv ℝ (fun y ↦ g y k l) (A x) (A (EuclideanSpace.single m 1)) := by
    have hk (k l : Fin n) : HasFDerivAt (fun y ↦ g (A y) k l)
        ((fderiv ℝ (fun y ↦ g y k l) (A x)).comp
          (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _)) x :=
      (hg k l).hasFDerivAt.comp x A.toContinuousLinearEquiv.hasFDerivAt
    rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ HasFDerivAt.fun_sum
      (u := Finset.univ) fun l _ ↦ ((hk k l).const_mul _).mul_const _).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      ring
  -- `Σᵢ aₖᵢ T (A eᵢ) = T eₖ` for a linear form `T`, as `aₖᵢ = ⟪eᵢ, A⁻¹ eₖ⟫`.
  have hrow (k : Fin n) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
      ∑ i, A (EuclideanSpace.single i 1) k * T (A (EuclideanSpace.single i 1)) =
        T (EuclideanSpace.single k 1) := by
    have h := (T.comp (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _))
      |>.apply_eq_sum_single (A.symm (EuclideanSpace.single k 1))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply] at h
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h.symm
    rw [linearIsometryEquiv_apply_single_eq_symm, smul_eq_mul]
  -- The rows of `a` are orthonormal: `Σᵢ aₖᵢ aₗᵢ = δₖₗ`.
  have hrows (k l : Fin n) : ∑ i, A (EuclideanSpace.single i 1) k *
      A (EuclideanSpace.single i 1) l = if k = l then 1 else 0 := by
    simp only [linearIsometryEquiv_apply_single_eq_symm A _ k,
      linearIsometryEquiv_apply_single_eq_symm A _ l]
    exact sum_linearIsometryEquiv_apply_single_mul A.symm k l
  simp only [hd, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hrow k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hrows, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-- **The flux density in rotated coordinates.** For a linear isometry `A` of `ℝⁿ` with matrix
`aₖᵢ = (A eᵢ)ₖ`, the flux density of the coefficients `Σₖₗ aₖᵢ gₖₗ(A x) aₗⱼ` at `x` is the flux
density of `g` at `A x`, when the coefficients `g` are differentiable at `A x`. -/
theorem coordinateFluxIntegrand_comp_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) (A x)) :
    coordinateFluxIntegrand (fun y i j ↦ ∑ k, ∑ l,
        A (EuclideanSpace.single i 1) k * g (A y) k l * A (EuclideanSpace.single j 1) l) x =
      coordinateFluxIntegrand g (A x) := by
  rw [coordinateFluxIntegrand_def, coordinateFluxIntegrand_def, A.norm_map]
  simp only [sum_fderiv_sub_fderiv_comp_linearIsometryEquiv A hg, Finset.sum_sub_distrib,
    sub_mul]
  congr 1
  · -- The divergence parts agree, as the coordinates of `A x` are `(A x)ₗ = Σⱼ aₗⱼ xⱼ`.
    have hAx (l : Fin n) : A x l = ∑ j, A (EuclideanSpace.single j 1) l * x j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
      simp [mul_comm]
    simp only [hAx, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · -- The trace parts are both `Σₖ D gₖₖ(A x) (A x) / |x|`.
    have h3 (T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
        ∑ j, T (A (EuclideanSpace.single j 1)) * (x j / ‖x‖) = T (A x) / ‖x‖ := by
      have h := (T.comp (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _))
        |>.apply_eq_sum_single x
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
      rw [h, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]; ring
    have h4 (T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
        ∑ j, T (EuclideanSpace.single j 1) * (A x j / ‖x‖) = T (A x) / ‖x‖ := by
      rw [T.apply_eq_sum_single (A x), Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]; ring
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [h3, h4]

/-- **The flux in rotated coordinates.** For a linear isometry `A` of `ℝⁿ` with matrix
`aₖᵢ = (A eᵢ)ₖ`, the coefficients `Σₖₗ aₖᵢ gₖₗ(A x) aₗⱼ` have the normalized flux of `g` at
radius `r`, when the coefficients `g` are differentiable on the sphere of radius `r`. -/
theorem normalizedCoordinateFlux_comp_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {r : ℝ}
    (hg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ i j,
      DifferentiableAt ℝ (fun y ↦ g y i j) x) :
    normalizedCoordinateFlux (fun y i j ↦ ∑ k, ∑ l,
        A (EuclideanSpace.single i 1) k * g (A y) k l * A (EuclideanSpace.single j 1) l) r =
      normalizedCoordinateFlux g r := by
  -- `A` preserves the sphere of radius `r` and its area measure.
  have hA := (A.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1))
    |>.setIntegral_preimage_emb A.toIsometryEquiv.toHomeomorph.measurableEmbedding
      (coordinateFluxIntegrand g) (sphere 0 r)
  rw [LinearIsometryEquiv.coe_toIsometryEquiv, A.preimage_sphere, map_zero] at hA
  rw [normalizedCoordinateFlux_def, normalizedCoordinateFlux_def, ← hA,
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
      coordinateFluxIntegrand_comp_linearIsometryEquiv A (hg (A x) (by simpa using hx))]

/-! ### Rotating an end -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Pulled-back coefficients in linearly changed coordinates.** For a continuous linear map `L`
of `ℝⁿ` with matrix `aₖᵢ = (L eᵢ)ₖ`, the metric coefficients pulled back along `φ ∘ L` at `x` are
`g'ᵢⱼ = Σₖₗ aₖᵢ gₖₗ(L x) aₗⱼ`, where `g` are those pulled back along `φ`, when `φ` is
differentiable at `L x`. -/
theorem pullbackMetricCoeff_comp_continuousLinearMap
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → M} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (L x)) (i j : Fin n) :
    pullbackMetricCoeff I (φ ∘ L) x i j = ∑ k, ∑ l,
      L (EuclideanSpace.single i 1) k * pullbackMetricCoeff I φ (L x) k l *
        L (EuclideanSpace.single j 1) l := by
  have hv (v : EuclideanSpace ℝ (Fin n)) : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (φ ∘ L) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (L x) (L v) := by
    rw [(hφ.hasMFDerivAt.comp x L.hasMFDerivAt).mfderiv]
    -- The derivative of `φ ∘ L` is `dφ ∘ L`, with `L` read as a map of tangent spaces. The tangent
    -- spaces of `ℝⁿ` are `ℝⁿ` only after unfolding `TangentSpace`, which `comp_apply` cannot do, so
    -- `rfl` evaluates the composite, as in Mathlib's `mfderiv_comp_apply`.
    rfl
  -- Expand `dφ (L v)` in the partial derivatives `dφ eₖ`, as a vector of the tangent space. The
  -- tangent space `TangentSpace I (φ (L x))` is the model space `E` by definition, and naming `E`
  -- lets `apply_eq_sum_single` find its module structure.
  have hL (v : EuclideanSpace ℝ (Fin n)) : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (L x) (L v) =
      ∑ k, (L v k • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (L x) (EuclideanSpace.single k 1) :
        TangentSpace I (φ (L x))) :=
    ContinuousLinearMap.apply_eq_sum_single (A := E) _ (L v)
  rw [pullbackMetricCoeff_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, hv,
    hv, hL, hL]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    pullbackMetricCoeff_apply, EuclideanSpace.basisFun_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

namespace IsAsymptoticallyEuclideanEnd

variable {t R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}

/-- On the exterior, the coefficients of an end precomposed with a linear isometry `A` of `ℝⁿ`
are `Σₖₗ aₖᵢ gₖₗ(A x) aₗⱼ`. -/
private theorem pullbackMetricCoeff_comp_linearIsometryEquiv
    (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closedBall 0 R)ᶜ) (i j : Fin n) :
    pullbackMetricCoeff I (φ ∘ A) x i j = ∑ k, ∑ l,
      A (EuclideanSpace.single i 1) k * pullbackMetricCoeff I φ (A x) k l *
        A (EuclideanSpace.single j 1) l := by
  have hL := pullbackMetricCoeff_comp_continuousLinearMap (I := I)
    (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (φ := φ) (x := x)
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hL
  exact hL (h.mdifferentiableAt (mapsTo_linearIsometryEquiv_compl_closedBall A R hx)) i j

/-- The derivatives of order `m ≤ 2` of the coefficients `g'ᵢⱼ - δᵢⱼ` of an end precomposed with
a linear isometry `A` decay like `‖x‖^(-t-m)`: on the exterior they are
`Σₖₗ aₖᵢ (gₖₗ - δₖₗ)(A x) aₗⱼ`, as the columns of the matrix `a` of `A` are orthonormal. -/
private theorem exists_norm_iteratedFDeriv_comp_linearIsometryEquiv_le
    (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, ∀ m ≤ 2, ∀ (i j : Fin n),
      ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖iteratedFDeriv ℝ m
        (fun y ↦ (pullbackMetricCoeff I (φ ∘ A) y - 1) i j) x‖ ≤ C * ‖x‖ ^ (-t - m) := by
  have hmaps := mapsTo_linearIsometryEquiv_compl_closedBall A R
  have hopen : IsOpen ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ) :=
    isClosed_closedBall.isOpen_compl
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le
  refine ⟨n * (n * C), fun m hm i j x hx ↦ ?_⟩
  have hev : (fun y ↦ (pullbackMetricCoeff I (φ ∘ A) y - 1) i j) =ᶠ[𝓝 x] fun y ↦ ∑ k, ∑ l,
      (A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) •
        ((fun z ↦ (pullbackMetricCoeff I φ z - 1) k l) ∘ A) y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [Matrix.sub_apply, h.pullbackMetricCoeff_comp_linearIsometryEquiv A hy, Matrix.one_apply,
      ← sum_linearIsometryEquiv_apply_single_mul A i j]
    simp only [Function.comp_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, mul_sub,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hcd (k l : Fin n) :
      ContDiffAt ℝ m ((fun z ↦ (pullbackMetricCoeff I φ z - 1) k l) ∘ A) x :=
    ((((h.contDiffOn_pullbackMetricCoeff k l).sub contDiffOn_const).contDiffAt
      (hopen.mem_nhds (hmaps hx))).of_le (by exact_mod_cast hm)).comp x A.contDiff.contDiffAt
  -- The entries of `a` are at most `1` in absolute value.
  have hc (k l : Fin n) :
      ‖A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l‖ ≤ 1 := by
    have h1 (i k : Fin n) : |A (EuclideanSpace.single i 1) k| ≤ 1 :=
      (EuclideanSpace.abs_apply_le_norm _ k).trans (by simp)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (h1 i k) (h1 j l) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_sum_apply fun k _ ↦
    ContDiffAt.sum fun l _ ↦ (hcd k l).const_smul _]
  simp only [iteratedFDeriv_fun_sum_apply fun l _ ↦ (hcd _ l).const_smul _,
    iteratedFDeriv_const_smul_apply' (hcd _ _)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖∑ l, (A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) •
          iteratedFDeriv ℝ m ((fun z ↦ (pullbackMetricCoeff I φ z - 1) k l) ∘ A) x‖
      ≤ ∑ _k : Fin n, ∑ _l : Fin n, C * ‖x‖ ^ (-t - m) := by
        refine Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun l _ ↦ ?_
        rw [norm_smul, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hc k l)).trans ?_
        simpa using hC m hm k l (A x) (hmaps hx)
    _ = n * (n * C) * ‖x‖ ^ (-t - m) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Rotating an end.** Precomposing an asymptotically Euclidean end of order `t` with a linear
isometry `A` of `ℝⁿ` gives an end of order `t` on the exterior of the same ball. -/
theorem comp_linearIsometryEquiv (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsAsymptoticallyEuclideanEnd I t R (φ ∘ A) := by
  have hmaps := mapsTo_linearIsometryEquiv_compl_closedBall A R
  refine
    { radius_pos := h.radius_pos
      dim_pos := h.dim_pos
      contMDiffOn := h.contMDiffOn.comp (contMDiff_iff_contDiff.2 A.contDiff).contMDiffOn hmaps
      injOn := h.injOn.comp A.injective.injOn hmaps
      isInvertible_mfderiv := fun x hx ↦ ?_
      contDiffOn_pullbackMetricCoeff := fun i j ↦ ?_
      exists_norm_iteratedFDeriv_le := h.exists_norm_iteratedFDeriv_comp_linearIsometryEquiv_le A }
  · rw [((h.mdifferentiableAt (hmaps hx)).hasMFDerivAt.comp x
      A.toContinuousLinearEquiv.hasMFDerivAt).mfderiv]
    exact (h.isInvertible_mfderiv _ (hmaps hx)).comp ContinuousLinearMap.isInvertible_equiv
  · exact (ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
      (contDiffOn_const.mul ((h.contDiffOn_pullbackMetricCoeff k l).comp
        A.contDiff.contDiffOn hmaps)).mul contDiffOn_const).congr fun y hy ↦
      h.pullbackMetricCoeff_comp_linearIsometryEquiv A hy i j

/-- **The flux of a rotated end.** Precomposing an asymptotically Euclidean end with a linear
isometry `A` of `ℝⁿ` does not change its coordinate ADM flux at any radius `r` beyond the excised
ball. -/
theorem normalizedCoordinateFlux_comp_linearIsometryEquiv
    (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : R < r) :
    normalizedCoordinateFlux (pullbackMetricCoeff I (φ ∘ A)) r =
      normalizedCoordinateFlux (pullbackMetricCoeff I φ) r := by
  have hext (x : EuclideanSpace ℝ (Fin n)) (hx : R < ‖x‖) : x ∈ (closedBall 0 R)ᶜ := by simpa
  rw [normalizedCoordinateFlux_congr_of_eqOn (fun x hx ↦ funext₂ fun i j ↦
      h.pullbackMetricCoeff_comp_linearIsometryEquiv A (hext x hx) i j) hr]
  refine TauCeti.normalizedCoordinateFlux_comp_linearIsometryEquiv A fun x hx i j ↦ ?_
  have hx' := hext x (by rw [mem_sphere_zero_iff_norm.1 hx]; exact hr)
  exact ((h.contDiffOn_pullbackMetricCoeff i j).differentiableOn (by norm_num) x hx')
    |>.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hx')

/-- **The mass does not change under a rotation of the coordinates.** The coordinate ADM flux of
an asymptotically Euclidean end precomposed with a linear isometry `A` of `ℝⁿ` tends to `m`
exactly when that of the end does. -/
theorem tendsto_normalizedCoordinateFlux_comp_linearIsometryEquiv_iff
    (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {m : ℝ} :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I (φ ∘ A))) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ)) atTop (𝓝 m) :=
  tendsto_congr' <| (eventually_gt_atTop R).mono fun _ hr ↦
    h.normalizedCoordinateFlux_comp_linearIsometryEquiv A hr

end IsAsymptoticallyEuclideanEnd

/-- Precomposing with a linear isometry of `ℝⁿ` neither creates nor destroys asymptotically
Euclidean ends. -/
theorem isAsymptoticallyEuclideanEnd_comp_linearIsometryEquiv_iff
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {t R : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → M} :
    IsAsymptoticallyEuclideanEnd I t R (φ ∘ A) ↔ IsAsymptoticallyEuclideanEnd I t R φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearIsometryEquiv A⟩
  have h' := h.comp_linearIsometryEquiv A.symm
  rwa [comp_assoc, A.self_comp_symm, comp_id] at h'

end TauCeti
