/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.HermitianPart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The rough Laplacian of a two-form and of its skew endomorphism

Let `V` be a Riemannian vector bundle with a metric connection `∇`, let `φ` be a field of real
two-forms on `V`, and let `K` be the field of endomorphisms metric-dual to it,
`φ(u, w) = ⟪K u, w⟫`; then `K` is skew-adjoint. On an almost Hermitian manifold with `V` the
tangent bundle and `φ = F` the real curvature form of a connection on a line bundle, `K` is the
skew endomorphism of `F`, and the Hermitian part `B(v, w) = (F(v, J w) + F(w, J v)) / 2` of `F`
is the symmetric endomorphism `-(J K + K J) / 2` of
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.HermitianPart`.

Since the metric is parallel, the identification `φ ↔ K` commutes with covariant
differentiation. For the connections induced on two-forms
(`CovariantDerivative.continuousAlternatingMap`) and on endomorphisms (`CovariantDerivative.hom`):

* `(∇_a φ)(u, w) = ⟪(∇_a K) u, w⟫`
  (`CovariantDerivative.IsMetricCompatible.continuousAlternatingMap_apply_eq_inner`);
* `∇²φ(a, v)(u, w) = ⟪∇²K(a, v) u, w⟫` for any connection on the tangent bundle
  (`CovariantDerivative.IsMetricCompatible.`
  `secondCovariantDerivative_continuousAlternatingMap_apply_eq_inner`);
* `(∇*∇φ)(u, w) = ⟪(∇*∇K) u, w⟫`
  (`CovariantDerivative.IsMetricCompatible.roughLaplacian_continuousAlternatingMap_apply_eq_inner`).

For a skew-adjoint `J` the Hermitian part of `K` is read off `φ` along `J`,
`-⟪(J K + K J) u, u⟫ / 2 = φ(u, J u)`, and likewise for `∇*∇K` and `∇*∇φ`. So Hamilton's maximum
principle for the Hermitian part with a non-parallel `J`
(`CovariantDerivative.IsMetricCompatible.forall_le_neg_inner_comp_add_comp_apply_self_div_two`)
can be stated with the rough Laplacian of the form itself: if at every unit vector `v` minimizing
`φ(w, J w)` over all unit vectors `w` of the bundle, with value below `-C`,

`|∇*∇J| |K| + 2 n |∇J| |∇K| < (∇*∇φ)(v, J v)`,

then `φ(u, J u) ≥ -C |u|²` everywhere
(`CovariantDerivative.IsMetricCompatible.forall_le_apply_vecCons_self_apply`). In Taubes's
analysis of the large-parameter Seiberg–Witten equations on a symplectic four-manifold, the
curvature equation computes `(∇*∇F)(v, J v)` through the Weitzenböck formula for closed two-forms
(`CovariantDerivative.roughLaplacian_continuousAlternatingMap_apply_of_mextDeriv_eq_zero`), and
this lower bound on `F(u, J u)` is the Hermitian curvature theorem.

## Main results

* `CovariantDerivative.IsMetricCompatible.roughLaplacian_continuousAlternatingMap_apply_eq_inner`:
  the rough Laplacian of a two-form is that of its skew endomorphism.
* `CovariantDerivative.IsMetricCompatible.forall_le_apply_vecCons_self_apply`: Hamilton's maximum
  principle for `φ(·, J ·)`, with hypothesis on `(∇*∇φ)(v, J v)`.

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

namespace CovariantDerivative.IsMetricCompatible

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V}
  {φ : Π x : M, V x [⋀^Fin 2]→L[ℝ] ℝ} {K : Π x : M, V x →L[ℝ] V x}

/-- **The covariant derivative of a two-form is that of its skew endomorphism.** For a metric
connection `∇` on a Riemannian bundle `V`, a field of two-forms `φ` and a field of endomorphisms `K`
with `φ(u, w) = ⟪K u, w⟫`, both differentiable at `x`, the connections induced on two-forms and on
endomorphisms satisfy `(∇_a φ)(u, w) = ⟪(∇_a K) u, w⟫`. -/
theorem continuousAlternatingMap_apply_eq_inner (hcov : cov.IsMetricCompatible)
    (hrel : ∀ y (u w : V y), φ y ![u, w] = ⟪K y u, w⟫) {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial M ℝ z) y (φ y)) x)
    (hK : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)) x)
    (a : TangentSpace I x) (u w : V x) :
    cov.continuousAlternatingMap (Fin 2) (trivial ℝ) φ x a ![u, w] =
      ⟪cov.hom cov K x a u, w⟫ := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w
  obtain ⟨X, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  have hUx : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hWx : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hs : ∀ i, MDiffAt (T% (![U, W] i)) x := by
    intro i
    fin_cases i
    exacts [hUx, hWx]
  have h₁ := covariantDerivative_continuousAlternatingMap_apply cov (trivial ℝ) hφ hs (X x)
  simp only [Matrix.vec2_apply_apply, trivial_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.update_vec2_zero, Matrix.update_vec2_one] at h₁
  have hfun : (fun y ↦ φ y ![U y, W y]) = fun y ↦ ⟪K y (U y), W y⟫ := funext fun y ↦ hrel y _ _
  have h₂ := hcov.mvfderiv_inner_eq X (σ := fun y ↦ K y (U y)) (hK.clm_bundle_apply hUx) hWx
  have h₃ := covariantDerivative_clm_apply cov cov hK hUx (X x)
  simp only at h₂
  rw [hfun, h₂, h₃, hrel, hrel, inner_add_left] at h₁
  linarith

/-- **The second covariant derivative of a two-form is that of its skew endomorphism.** For a
smooth metric connection `∇` on a Riemannian bundle `V`, any connection `∇ᵀ` on the tangent
bundle, and smooth fields of two-forms `φ` and endomorphisms `K` with `φ(u, w) = ⟪K u, w⟫`, the
second covariant derivatives satisfy `∇²φ(a, v)(u, w) = ⟪∇²K(a, v) u, w⟫`. -/
theorem secondCovariantDerivative_continuousAlternatingMap_apply_eq_inner
    (hcov : cov.IsMetricCompatible) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hrel : ∀ y (u w : V y), φ y ![u, w] = ⟪K y u, w⟫)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial M ℝ z) y (φ y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (x : M) (a v : TangentSpace I x) (u w : V x) :
    (cov.continuousAlternatingMap (Fin 2) (trivial ℝ)).secondCovariantDerivative covT φ x a v
        ![u, w] =
      ⟪(cov.hom cov).secondCovariantDerivative covT K x a v u, w⟫ := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hφY := (contMDiff_continuousAlternatingMap cov (trivial ℝ) hφ).clm_bundle_apply hY
  have hKY := (cov.hom cov).contMDiff_apply hY hK
  have hrelY (y : M) (u w : V y) :
      cov.continuousAlternatingMap (Fin 2) (trivial ℝ) φ y (Y y) ![u, w] =
        ⟪cov.hom cov K y (Y y) u, w⟫ :=
    continuousAlternatingMap_apply_eq_inner hcov hrel ((hφ y).mdifferentiableAt (by simp))
      ((hK y).mdifferentiableAt (by simp)) (Y y) u w
  rw [secondCovariantDerivative_apply _ covT hφ x hY a,
    secondCovariantDerivative_apply _ covT hK x hY a]
  simp only [sub_apply, inner_sub_left]
  rw [continuousAlternatingMap_apply_eq_inner hcov hrelY ((hφY x).mdifferentiableAt (by simp))
      ((hKY x).mdifferentiableAt (by simp)) a u w,
    continuousAlternatingMap_apply_eq_inner hcov hrel ((hφ x).mdifferentiableAt (by simp))
      ((hK x).mdifferentiableAt (by simp)) (covT Y x a) u w]

/-- **The rough Laplacian of a two-form is that of its skew endomorphism.** For a smooth metric
connection `∇` on a Riemannian bundle `V` over a Riemannian manifold, any connection `∇ᵀ` on the
tangent bundle, and smooth fields of two-forms `φ` and endomorphisms `K` with
`φ(u, w) = ⟪K u, w⟫`, the rough Laplacians satisfy `(∇*∇φ)(u, w) = ⟪(∇*∇K) u, w⟫`. -/
theorem roughLaplacian_continuousAlternatingMap_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hcov : cov.IsMetricCompatible) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hrel : ∀ y (u w : V y), φ y ![u, w] = ⟪K y u, w⟫)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial M ℝ z) y (φ y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (x : M) (u w : V x) :
    (cov.continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian covT φ x ![u, w] =
      ⟪(cov.hom cov).roughLaplacian covT K x u, w⟫ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [roughLaplacian_eq_sum _ covT φ x b, roughLaplacian_eq_sum _ covT K x b]
  simp only [neg_apply, sum_apply, inner_neg_left, sum_inner,
    secondCovariantDerivative_continuousAlternatingMap_apply_eq_inner hcov covT hrel hφ hK]

end Derivative

section MaximumPrinciple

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
  {φ : Π x : M, V x [⋀^Fin 2]→L[ℝ] ℝ} {J K : Π x : M, V x →L[ℝ] V x}

/-- **Hamilton's maximum principle for `φ(·, J ·)` with a non-parallel `J`.** On a compact
boundaryless Riemannian manifold of dimension `n`, let `V` be a Riemannian bundle with a metric
connection in which every vector extends to a smooth section parallel at its base point, such as
the tangent bundle with the Levi-Civita connection. Let `J` be a smooth skew-adjoint endomorphism
field and `φ` a smooth field of two-forms with smooth skew endomorphism `K`,
`φ(u, w) = ⟪K u, w⟫`. Suppose that at every unit vector `v ∈ V x` minimizing `φ(w, J w)` over all
unit vectors `w` of the bundle, with value below `-C`, the rough Laplacian of `φ` dominates the
terms with derivatives of `J`: `|∇*∇J| |K| + 2 n |∇J| |∇K| < (∇*∇φ)(v, J v)`. Then
`-C |u|² ≤ φ(u, J u)` for every `u`. -/
theorem forall_le_apply_vecCons_self_apply (hcov : cov.IsMetricCompatible)
    (hrel : ∀ y (u w : V y), φ y ![u, w] = ⟪K y u, w⟫)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial M ℝ z) y (φ y)))
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (hJs : ∀ x (u w : V x), ⟪J x u, w⟫ = -⟪u, J x w⟫)
    (hpar : ∀ x (v : V x), ∃ s : Π y : M, V y, CMDiff ∞ (T% s) ∧ s x = v ∧ cov s x = 0)
    {C : ℝ} (hΔ : ∀ x (v : V x), ‖v‖ = 1 →
      (∀ y (w : V y), ‖w‖ = 1 → φ x ![v, J x v] ≤ φ y ![w, J y w]) →
      φ x ![v, J x v] < -C →
      ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) J x‖ * ‖K x‖ +
          2 * finrank ℝ E * ‖cov.hom cov J x‖ * ‖cov.hom cov K x‖ <
        (cov.continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
          (leviCivitaConnection I M) φ x ![v, J x v])
    (x : M) (u : V x) : -C * ‖u‖ ^ 2 ≤ φ x ![u, J x u] := by
  -- For a two-form `ψ` with endomorphism `L`, the Hermitian part of `L` is read off `ψ(·, J ·)`.
  have key (x : M) (ψ : V x [⋀^Fin 2]→L[ℝ] ℝ) (L : V x →L[ℝ] V x)
      (h : ∀ p q, ψ ![p, q] = ⟪L p, q⟫) (u : V x) :
      -⟪((J x).comp L + L.comp (J x)) u, u⟫ / 2 = ψ ![u, J x u] := by
    have h₁ : ⟪J x (L u), u⟫ = -ψ ![u, J x u] := by rw [hJs, h, real_inner_comm]
    have h₂ : ⟪L (J x u), u⟫ = -ψ ![u, J x u] := by
      rw [← h, ContinuousAlternatingMap.apply_vecCons_swap]
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left, h₁, h₂]
    ring
  have hKs (x : M) (u w : V x) : ⟪K x u, w⟫ = -⟪u, K x w⟫ := by
    rw [← hrel, ContinuousAlternatingMap.apply_vecCons_swap, hrel, real_inner_comm]
  have hB (y : M) (w : V y) :
      -⟪((J y).comp (K y) + (K y).comp (J y)) w, w⟫ / 2 = φ y ![w, J y w] :=
    key y (φ y) (K y) (hrel y) w
  refine (hcov.forall_le_neg_inner_comp_add_comp_apply_self_div_two hJ hK hJs hKs hpar
    (fun x v hv hmin hlt ↦ ?_) x u).trans_eq (hB x u)
  simp only [hB] at hmin hlt
  rw [key x _ _ fun p q ↦ roughLaplacian_continuousAlternatingMap_apply_eq_inner hcov
    (leviCivitaConnection I M) hrel hφ hK x p q]
  exact hΔ x v hv hmin hlt

end MaximumPrinciple

end CovariantDerivative.IsMetricCompatible
