/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The rough Laplacian of the Hermitian part of a two-form for a non-parallel `J`

Let `V` be a Riemannian vector bundle over a Riemannian manifold `M` with a metric connection
`∇`, and let `J` and `K` be skew-adjoint endomorphism fields of `V`. On the tangent bundle of an
almost Hermitian manifold, `J` is the almost complex structure and `K` the skew endomorphism of a
two-form `F`, `F(v, w) = ⟪K v, w⟫`; then the Hermitian part `B(v, w) = (F(v, J w) + F(w, J v)) / 2`
of `F` is the symmetric endomorphism field

`B = -(J ∘ K + K ∘ J) / 2`,

since `F(v, J v) = ⟪K v, J v⟫ = -⟪J K v, v⟫ = -⟪(J K + K J) v, v⟫ / 2`. In Taubes's analysis of the
large-parameter Seiberg–Witten equations on a symplectic four-manifold, `F` is the real curvature
form of the connection on the twisting line, and the lower bound `B ≥ -C g` is the Hermitian
curvature theorem: through the least eigenvalue `⟪ω, F⟫ / 2 - |F⁻| / √2` of `B`, it gives the
refined bound on the anti-self-dual curvature. Hamilton's maximum principle for symmetric tensors
(`CovariantDerivative.IsMetricCompatible.forall_le_inner_apply_self_of_inner_roughLaplacian_pos`)
proves `B ≥ -C g` from the sign of `⟪(∇*∇B) v, v⟫` at the minimizing unit eigenvectors.

When `J` is parallel, `∇*∇B` is the Hermitian part `-(J ∘ ∇*∇K + ∇*∇K ∘ J) / 2` of the rough
Laplacian of `F`, which the curvature equation computes. On an almost Kähler manifold that is not
Kähler, `J` is not parallel for the Levi-Civita connection, and the Leibniz rule for the rough
Laplacian of a composition (`CovariantDerivative.roughLaplacian_clm_comp`) gives

`∇*∇(J K + K J) = (J ∇*∇K + ∇*∇K J) + ((∇*∇J) K + K (∇*∇J)) - 2 ∑ᵢ ((∇ᵢJ)(∇ᵢK) + (∇ᵢK)(∇ᵢJ))`

for every orthonormal basis `eᵢ` of the tangent space
(`CovariantDerivative.roughLaplacian_comp_add_comp`). So the derivatives of `J` enter only through
terms of order zero and one in `K`, bounded in dimension `n` by
(`CovariantDerivative.norm_roughLaplacian_comp_add_comp_sub_le`)

`|∇*∇(J K + K J) - (J ∇*∇K + ∇*∇K J)| ≤ 2 |∇*∇J| |K| + 4 n |∇J| |∇K|`.

Hamilton's maximum principle then needs the differential inequality only for the Hermitian part
of `∇*∇K`, with this error added. On a compact boundaryless manifold, if at every unit vector `v`
minimizing `-⟪(J K + K J) w, w⟫ / 2` over the unit sphere bundle, with value below `-C`,

`|∇*∇J| |K| + 2 n |∇J| |∇K| < -⟪(J ∇*∇K + ∇*∇K J) v, v⟫ / 2`,

then `-⟪(J K + K J) u, u⟫ / 2 ≥ -C |u|²` everywhere
(`CovariantDerivative.IsMetricCompatible.forall_le_neg_inner_comp_add_comp_apply_self_div_two`).
For the tangent bundle with the Levi-Civita connection the parallel extensions it asks for are
`TauCeti.Manifold.exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero`. The computation of
the Hermitian part of `∇*∇K` from the curvature, Dirac and Weitzenböck equations is separate.

## Main results

* `CovariantDerivative.roughLaplacian_comp_add_comp`: the rough Laplacian of `J K + K J`.
* `CovariantDerivative.norm_roughLaplacian_comp_add_comp_sub_le`: the bound on the terms with
  derivatives of `J`.
* `CovariantDerivative.IsMetricCompatible.forall_le_neg_inner_comp_add_comp_apply_self_div_two`:
  Hamilton's maximum principle for the Hermitian part `-(J K + K J) / 2` with a non-parallel `J`.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 4 (the maximum principle for symmetric tensors).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Proposition 3.4.
-/

public section

open Bundle FiberBundle Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))

section Algebraic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {J K : Π x : M, V x →L[ℝ] V x}

/-- **The rough Laplacian of `J K + K J`.** For smooth endomorphism fields `J` and `K` and an
orthonormal basis `eᵢ` of the tangent space at `x`,
`∇*∇(J K + K J) = (J ∇*∇K + ∇*∇K J) + ((∇*∇J) K + K (∇*∇J)) - 2 ∑ᵢ ((∇ᵢJ)(∇ᵢK) + (∇ᵢK)(∇ᵢJ))`.
The first group is the term for a parallel `J`. -/
theorem roughLaplacian_comp_add_comp
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov.hom cov).roughLaplacian covT (fun y ↦ (J y).comp (K y) + (K y).comp (J y)) x =
      (J x).comp ((cov.hom cov).roughLaplacian covT K x) +
          ((cov.hom cov).roughLaplacian covT K x).comp (J x) +
        (((cov.hom cov).roughLaplacian covT J x).comp (K x) +
          (K x).comp ((cov.hom cov).roughLaplacian covT J x)) -
        (2 : ℝ) • ∑ i, ((cov.hom cov J x (b i)).comp (cov.hom cov K x (b i)) +
          (cov.hom cov K x (b i)).comp (cov.hom cov J x (b i))) := by
  have h := roughLaplacian_add (cov.hom cov) covT (hJ.clm_bundle_comp hK)
    (hK.clm_bundle_comp hJ) x
  rw [Pi.add_def] at h
  rw [h, roughLaplacian_clm_comp covT cov cov cov hJ hK x b,
    roughLaplacian_clm_comp covT cov cov cov hK hJ x b, Finset.sum_add_distrib]
  module

end Algebraic

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {J K : Π x : M, V x →L[ℝ] V x}

/-- **The terms of `∇*∇(J K + K J)` with derivatives of `J`.** For smooth endomorphism fields `J`
and `K` over a Riemannian manifold of dimension `n`,
`|∇*∇(J K + K J) - (J ∇*∇K + ∇*∇K J)| ≤ 2 |∇*∇J| |K| + 4 n |∇J| |∇K|`, with operator norms on the
right. In particular the difference vanishes where `J` is parallel to second order. -/
theorem norm_roughLaplacian_comp_add_comp_sub_le
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (x : M) :
    ‖(cov.hom cov).roughLaplacian covT (fun y ↦ (J y).comp (K y) + (K y).comp (J y)) x -
        ((J x).comp ((cov.hom cov).roughLaplacian covT K x) +
          ((cov.hom cov).roughLaplacian covT K x).comp (J x))‖ ≤
      2 * ‖(cov.hom cov).roughLaplacian covT J x‖ * ‖K x‖ +
        4 * finrank ℝ E * ‖cov.hom cov J x‖ * ‖cov.hom cov K x‖ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set ΔJ := (cov.hom cov).roughLaplacian covT J x
  set DJ := cov.hom cov J x
  set DK := cov.hom cov K x
  rw [roughLaplacian_comp_add_comp covT cov hJ hK x b, add_sub_assoc, add_sub_cancel_left]
  -- Each term of the sum has norm at most `2 |∇J| |∇K|`, as the `eᵢ` are unit vectors.
  have hD (D : TangentSpace I x →L[ℝ] V x →L[ℝ] V x) (i) : ‖D (b i)‖ ≤ ‖D‖ :=
    (D.le_opNorm _).trans_eq (by rw [b.orthonormal.1 i, mul_one])
  have hterm (i) : ‖(DJ (b i)).comp (DK (b i)) + (DK (b i)).comp (DJ (b i))‖ ≤
      2 * (‖DJ‖ * ‖DK‖) := by
    calc _ ≤ ‖DJ (b i)‖ * ‖DK (b i)‖ + ‖DK (b i)‖ * ‖DJ (b i)‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ ‖DJ‖ * ‖DK‖ + ‖DK‖ * ‖DJ‖ := by gcongr <;> exact hD _ i
      _ = _ := by ring
  have hsum : ‖∑ i, ((DJ (b i)).comp (DK (b i)) + (DK (b i)).comp (DJ (b i)))‖ ≤
      finrank ℝ E * (2 * (‖DJ‖ * ‖DK‖)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      TauCeti.finrank_tangentSpace]
  have hΔ : ‖ΔJ.comp (K x) + (K x).comp ΔJ‖ ≤ 2 * ‖ΔJ‖ * ‖K x‖ := by
    calc _ ≤ ‖ΔJ‖ * ‖K x‖ + ‖K x‖ * ‖ΔJ‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ = _ := by ring
  calc _ ≤ ‖ΔJ.comp (K x) + (K x).comp ΔJ‖ +
        ‖(2 : ℝ) • ∑ i, ((DJ (b i)).comp (DK (b i)) + (DK (b i)).comp (DJ (b i)))‖ :=
        norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_smul, Real.norm_two]
        nlinarith

end Normed

end CovariantDerivative

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J K : Π x : M, V x →L[ℝ] V x}

/-- **Hamilton's maximum principle for the Hermitian part with a non-parallel `J`.** On a compact
boundaryless Riemannian manifold of dimension `n`, let `V` be a Riemannian bundle with a metric
connection in which every vector extends to a smooth section parallel at its base point, such as
the tangent bundle with the Levi-Civita connection, and let `J` and `K` be smooth skew-adjoint
endomorphism fields of `V`. Suppose that at every unit vector `v ∈ V x` minimizing
`-⟪(J K + K J) w, w⟫ / 2` over all unit vectors `w` of the bundle, with value below `-C`, the
Hermitian part of `∇*∇K` dominates the terms with derivatives of `J`:
`|∇*∇J| |K| + 2 n |∇J| |∇K| < -⟪(J ∇*∇K + ∇*∇K J) v, v⟫ / 2`. Then
`-C |u|² ≤ -⟪(J K + K J) u, u⟫ / 2` for every `u`, that is, the Hermitian part is at least `-C`.
When `J` is parallel the left side of the hypothesis vanishes. -/
theorem forall_le_neg_inner_comp_add_comp_apply_self_div_two (hcov : cov.IsMetricCompatible)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (hJs : ∀ x (u w : V x), ⟪J x u, w⟫ = -⟪u, J x w⟫)
    (hKs : ∀ x (u w : V x), ⟪K x u, w⟫ = -⟪u, K x w⟫)
    (hpar : ∀ x (v : V x), ∃ s : Π y : M, V y, CMDiff ∞ (T% s) ∧ s x = v ∧ cov s x = 0)
    {C : ℝ} (hΔ : ∀ x (v : V x), ‖v‖ = 1 →
      (∀ y (w : V y), ‖w‖ = 1 →
        -⟪((J x).comp (K x) + (K x).comp (J x)) v, v⟫ / 2 ≤
          -⟪((J y).comp (K y) + (K y).comp (J y)) w, w⟫ / 2) →
      -⟪((J x).comp (K x) + (K x).comp (J x)) v, v⟫ / 2 < -C →
      ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) J x‖ * ‖K x‖ +
          2 * finrank ℝ E * ‖cov.hom cov J x‖ * ‖cov.hom cov K x‖ <
        -⟪((J x).comp ((cov.hom cov).roughLaplacian (leviCivitaConnection I M) K x) +
          ((cov.hom cov).roughLaplacian (leviCivitaConnection I M) K x).comp (J x)) v, v⟫ / 2)
    (x : M) : ∀ u : V x, -C * ‖u‖ ^ 2 ≤ -⟪((J x).comp (K x) + (K x).comp (J x)) u, u⟫ / 2 := by
  intro u
  set LC := leviCivitaConnection I M
  -- The Hermitian part `A = -(J K + K J) / 2` is a smooth field of symmetric endomorphisms.
  set A : Π x : M, V x →L[ℝ] V x :=
    (-(1 / 2) : ℝ) • fun x ↦ (J x).comp (K x) + (K x).comp (J x) with hA_def
  have hA_apply (x) (u : V x) :
      ⟪A x u, u⟫ = -⟪((J x).comp (K x) + (K x).comp (J x)) u, u⟫ / 2 := by
    simp only [hA_def, Pi.smul_apply, smul_apply, real_inner_smul_left]
    ring
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)) :=
    ((hJ.clm_bundle_comp hK).add_section (hK.clm_bundle_comp hJ)).const_smul_section
  have hsym (x : M) : (A x : V x →ₗ[ℝ] V x).IsSymmetric := by
    intro u w
    simp only [hA_def, ContinuousLinearMap.coe_coe, Pi.smul_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, hJs x _ w, hKs x _ w]
    rw [hKs x u, hJs x u]
    ring
  have h := hcov.forall_le_inner_apply_self_of_inner_roughLaplacian_pos hA hsym hpar (C := C)
    (fun x v hv hmin hlt ↦ ?_) x u
  · rwa [hA_apply] at h
  -- At a minimizing unit vector, `⟪(∇*∇A) v, v⟫ > 0` by the hypothesis and the error bound.
  rw [hA_apply] at hlt
  have hlt' := hΔ x v hv (fun y w hw ↦ by simpa only [hA_apply] using hmin y w hw) hlt
  set D := (cov.hom cov).roughLaplacian LC (fun y ↦ (J y).comp (K y) + (K y).comp (J y)) x -
    ((J x).comp ((cov.hom cov).roughLaplacian LC K x) +
      ((cov.hom cov).roughLaplacian LC K x).comp (J x))
  have hD : ‖D‖ ≤ _ := norm_roughLaplacian_comp_add_comp_sub_le LC cov hJ hK x
  have hDv : ⟪D v, v⟫ ≤ ‖D‖ := by
    calc _ ≤ ‖D v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖D‖ * ‖v‖ * ‖v‖ := by gcongr; exact D.le_opNorm v
      _ = ‖D‖ := by rw [hv, mul_one, mul_one]
  have hΔA : (cov.hom cov).roughLaplacian LC A x = (-(1 / 2) : ℝ) •
      ((J x).comp ((cov.hom cov).roughLaplacian LC K x) +
        ((cov.hom cov).roughLaplacian LC K x).comp (J x) + D) := by
    rw [hA_def, roughLaplacian_const_smul, add_sub_cancel]
  rw [hΔA, smul_apply, real_inner_smul_left, add_apply, inner_add_left]
  linarith

end CovariantDerivative.IsMetricCompatible
