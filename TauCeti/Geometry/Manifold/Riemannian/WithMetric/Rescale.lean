/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Orthonormal bases on the copy of a manifold carrying a rescaled metric

Let `g` be a Riemannian metric on `M` and `f > 0` a function. Dividing an orthonormal basis of
`T_x M` for `g` by `√(f x)` gives one for `f g`
(`TauCeti.WithMetric.exists_orthonormalBasis_rescale`). The two bases live on the copies
`TauCeti.WithMetric` of `M` carrying `g` and `f g`, and are compared through the differentials of
`TauCeti.WithMetric.ofWithMetric`. This is
`Bundle.ContMDiffRiemannianMetric.exists_orthonormalBasis_rescale` read on the copies.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- If the inner product of `M` is `g`, the differential of `ofWithMetric` is a linear isometric
equivalence from the tangent spaces of the copy of `M` carrying `g` to those of `M`. -/
theorem exists_linearIsometryEquiv_eq_mfderiv_ofWithMetric
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), inner ℝ v w = g.inner x v w) (x : M) :
    ∃ e : TangentSpace I (toWithMetric g x) ≃ₗᵢ[ℝ] TangentSpace I x,
      ∀ v, e v = mfderiv I I ofWithMetric (toWithMetric g x) v := by
  have h := (riemannianIsometryOfInner g hg).isLocalRiemannianIsometry
  rw [coe_riemannianIsometryOfInner] at h
  exact h.exists_linearIsometryEquiv_eq_mfderiv (toWithMetric g x)

/-- Dividing an orthonormal basis of the tangent space at `x` for `g` by `√(f x)` gives an
orthonormal basis for the rescaled metric `f g`, on the copies of `M` carrying `g` and `f g`. -/
theorem exists_orthonormalBasis_rescale {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) n f}
    {hf_pos : ∀ x, 0 < f x} {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I (toWithMetric g x))) :
    ∃ b' : OrthonormalBasis ι ℝ (TangentSpace I (toWithMetric (g.rescale f hf hf_pos) x)),
      ∀ i, mfderiv I I ofWithMetric (toWithMetric (g.rescale f hf hf_pos) x) (b' i) =
        (√(f x))⁻¹ • mfderiv I I ofWithMetric (toWithMetric g x) (b i) := by
  -- Read `b` on `M` with the metric `g`, rescale it there, and read the result on the copy of `M`
  -- carrying `f g`.
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩; OrthonormalBasis ι ℝ (TangentSpace I x)),
      ∀ i, b₀ i = mfderiv I I ofWithMetric (toWithMetric g x) (b i) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    obtain ⟨e, he⟩ := exists_linearIsometryEquiv_eq_mfderiv_ofWithMetric g.inner_riemannianBundle x
    exact ⟨b.map e, fun i ↦ by rw [OrthonormalBasis.map_apply, he]⟩
  obtain ⟨b₁, hb₁⟩ := g.exists_orthonormalBasis_rescale hf hf_pos b₀
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_eq_mfderiv_ofWithMetric
    (g.rescale f hf hf_pos).inner_riemannianBundle x
  refine ⟨b₁.map e.symm, fun i ↦ ?_⟩
  rw [← he, OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply, hb₁, hb₀]

end TauCeti.WithMetric
