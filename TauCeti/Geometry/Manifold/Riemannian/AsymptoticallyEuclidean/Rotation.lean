/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.InnerProductSpace.Euclidean.LinearIsometryEquiv
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.Ball.LinearIsometry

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
(`LinearIsometryEquiv.coordinateFluxIntegrand_pullback`). As `A` preserves the spheres about
the origin and their area measure, the normalized fluxes of `g'` and `g` agree at every radius
where the coefficients are differentiable on the sphere
(`LinearIsometryEquiv.normalizedCoordinateFlux_pullback`).

On a Riemannian manifold, the coefficients pulled back along `φ ∘ L`, for any continuous linear
map `L` of `ℝⁿ`, are those of `φ` transformed in this way
(`TauCeti.pullbackMetricCoeff_comp_of_differentiableAt`). The parametrization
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

namespace LinearIsometryEquiv

open TauCeti

variable {n : ℕ}

/-! ### Orthogonal invariance of the ADM flux -/

/-- **Orthogonal invariance of the flux density.** Pulling back metric coefficients `g` by a
linear isometric equivalence `A` evaluates `coordinateFluxIntegrand` at `A x`. -/
theorem coordinateFluxIntegrand_pullback
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ k l, DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) :
    coordinateFluxIntegrand (coordinatePullback A g) x = coordinateFluxIntegrand g (A x) := by
  let D : Fin n → Fin n → Fin n → ℝ :=
    fun q k l ↦ fderiv ℝ (fun z ↦ g z k l) (A x) (EuclideanSpace.single q 1)
  have h1 : ∑ j, (∑ i, ∑ k, ∑ l, ∑ q, D q k l * A (EuclideanSpace.single i 1) q *
        A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) * (x j / ‖x‖) =
      ∑ l, (∑ k, D k k l) * (A x l / ‖x‖) := by
    rw [← A.sum_mul_apply_single_mul_apply_single_mul_div_norm x D]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  have h2 : ∑ j, (∑ i, ∑ k, ∑ l, ∑ q, D q k l * A (EuclideanSpace.single j 1) q *
        A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single i 1) l) * (x j / ‖x‖) =
      ∑ q, (∑ k, D q k k) * (A x q / ‖x‖) := by
    rw [← A.sum_mul_apply_single_mul_apply_single_mul_div_norm x (fun r s t ↦ D t r s)]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [coordinateFluxIntegrand_def, coordinateFluxIntegrand_def, A.norm_map]
  have hder := ContinuousLinearMap.fderiv_coordinatePullback
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (g := g) (x := x) hg
  simp only [LinearIsometryEquiv.coe_coe''] at hder
  simp_rw [hder, Finset.sum_sub_distrib, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) h1 h2

/-- **Orthogonal invariance of the normalized ADM flux.** Pulling back metric coefficients `g` by
a linear isometric equivalence `A` preserves the normalized ADM flux at every radius `r` on whose
sphere `g` is differentiable. -/
theorem normalizedCoordinateFlux_pullback
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {r : ℝ}
    (hg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ k l,
      DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) :
    normalizedCoordinateFlux (coordinatePullback A g) r = normalizedCoordinateFlux g r := by
  have hmp := A.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  have hpre : (A.toIsometryEquiv : _ → _) ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) r =
      sphere 0 r := by
    ext x; simp
  rw [normalizedCoordinateFlux_def, normalizedCoordinateFlux_def,
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
      A.coordinateFluxIntegrand_pullback (hg x hx),
    ← hpre]
  congr 1
  simpa using hmp.setIntegral_preimage_emb A.toIsometryEquiv.toHomeomorph.measurableEmbedding
    (coordinateFluxIntegrand g) (sphere 0 r)

end LinearIsometryEquiv

namespace TauCeti

variable {n : ℕ}

/-! ### Rotating an end -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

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
  rw [pullbackMetricCoeff_comp_of_differentiableAt (ψ := A)
    (h.mdifferentiableAt (A.toLinearIsometry.mapsTo_compl_closedBall_zero R hx))
    A.toContinuousLinearMap.differentiableAt]
  refine (A.coordinatePullback_apply (pullbackMetricCoeff I φ) x i j).trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- The derivatives of order `m ≤ 2` of the coefficients `g'ᵢⱼ - δᵢⱼ` of an end precomposed with
a linear isometry `A` decay like `‖x‖^(-t-m)`: on the exterior they are
`Σₖₗ aₖᵢ (gₖₗ - δₖₗ)(A x) aₗⱼ`, as the columns of the matrix `a` of `A` are orthonormal. -/
private theorem exists_norm_iteratedFDeriv_comp_linearIsometryEquiv_le
    (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, ∀ m ≤ 2, ∀ (i j : Fin n),
      ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖iteratedFDeriv ℝ m
        (fun y ↦ (pullbackMetricCoeff I (φ ∘ A) y - 1) i j) x‖ ≤ C * ‖x‖ ^ (-t - m) := by
  have hmaps : MapsTo A (closedBall 0 R)ᶜ (closedBall 0 R)ᶜ :=
    A.toLinearIsometry.mapsTo_compl_closedBall_zero R
  have hopen : IsOpen ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ) :=
    isClosed_closedBall.isOpen_compl
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le
  refine ⟨n * (n * C), fun m hm i j x hx ↦ ?_⟩
  have hev : (fun y ↦ (pullbackMetricCoeff I (φ ∘ A) y - 1) i j) =ᶠ[𝓝 x] fun y ↦ ∑ k, ∑ l,
      (A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) •
        ((fun z ↦ (pullbackMetricCoeff I φ z - 1) k l) ∘ A) y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [Matrix.sub_apply, h.pullbackMetricCoeff_comp_linearIsometryEquiv A hy, Matrix.one_apply,
      ← A.toLinearIsometry.sum_apply_single_mul_apply_single i j]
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
  have hmaps : MapsTo A (closedBall 0 R)ᶜ (closedBall 0 R)ᶜ :=
    A.toLinearIsometry.mapsTo_compl_closedBall_zero R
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
  have hcoeff (x : EuclideanSpace ℝ (Fin n)) (hx : R < ‖x‖) :
      pullbackMetricCoeff I (φ ∘ A) x = coordinatePullback A (pullbackMetricCoeff I φ) x :=
    pullbackMetricCoeff_comp_of_differentiableAt
      (h.mdifferentiableAt (A.toLinearIsometry.mapsTo_compl_closedBall_zero R (hext x hx)))
      A.toContinuousLinearMap.differentiableAt
  rw [normalizedCoordinateFlux_congr_of_eqOn hcoeff hr]
  refine A.normalizedCoordinateFlux_pullback fun x hx i j ↦ ?_
  have hx' := hext (A x) (by rw [A.norm_map, mem_sphere_zero_iff_norm.1 hx]; exact hr)
  exact ((h.contDiffOn_pullbackMetricCoeff i j).differentiableOn (by norm_num) (A x) hx')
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
