/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Topology.VectorBundle.GrassmannBundle.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace
import TauCeti.Topology.VectorBundle.GrassmannBundle.ImagePlane
import TauCeti.Topology.VectorBundle.GrassmannBundle.Product

/-!
# The Grassmann bundles of a Euclidean space and of its open subsets

A Euclidean space `E` and an open subset `W` of `E`, with the restricted metric, are Riemannian
manifolds all of whose tangent spaces are `E`. So a point of the Grassmann bundle is a pair of a
point and a `k`-plane of `E`:

* `TauCeti.grassmannBundle.vectorSpaceHomeomorph E k : G_k(TE) ≃ₜ E × G(E, k)`;
* `TauCeti.grassmannBundle.opensHomeomorph W k : G_k(TW) ≃ₜ W × G(E, k)`.

The base point and the plane of the point that corresponds to a pair are given by
`TauCeti.grassmannBundle.vectorSpaceHomeomorph_symm_apply`,
`TauCeti.grassmannBundle.proj_opensHomeomorph_symm_apply` and
`TauCeti.grassmannBundle.coe_opensHomeomorph_symm_apply_snd`.

A `C¹` immersion of `W` into a Riemannian manifold `M` maps the `k`-planes of `E` at the points of
`W` to `k`-planes tangent to `M`, and this map `W × G(E, k) → G_k(TM)` is continuous
(`TauCeti.grassmannBundle.exists_continuous_imagePlane_opens`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §38.
-/

public section

noncomputable section

open Bundle Function Manifold TopologicalSpace
open scoped Manifold

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-! ### A Euclidean space -/

private theorem conj_fromTangentSpaceₗᵢ [CompleteSpace E] (x : E)
    (P : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    (fromTangentSpaceₗᵢ x).conjStarAlgEquiv P = (P : E →L[ℝ] E) := by
  ext v
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, fromTangentSpaceₗᵢ_apply,
    fromTangentSpaceₗᵢ_symm_apply]
  -- `NormedSpace.fromTangentSpace x` is the identity of `E`.
  rfl

/-- The identification of `T_x E` with `E` does not change a plane. -/
theorem coe_grassmannianCongr_fromTangentSpaceₗᵢ_symm [CompleteSpace E] (x : E)
    (P : Euclidean.grassmannian ℝ E k) :
    (((fromTangentSpaceₗᵢ x).grassmannianCongr k).symm P).val = (P : E →L[ℝ] E) := by
  have h := congrArg Subtype.val
    (((fromTangentSpaceₗᵢ x).grassmannianCongr k).apply_symm_apply P)
  rw [LinearIsometryEquiv.coe_grassmannianCongr_apply, conj_fromTangentSpaceₗᵢ] at h
  exact h

variable (E k) in
/-- **The Grassmann bundle of a Euclidean space.** The tangent spaces of `E` are `E`, so `G_k(TE)`
is `E × G(E, k)`. -/
def vectorSpaceHomeomorph [CompleteSpace E] :
    grassmannBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) k ≃ₜ
      E × Euclidean.grassmannian ℝ E k :=
  homeomorphProd k fromTangentSpaceₗᵢ (fun _ _ ↦ by simp [TangentBundle.trivializationAt_baseSet])
    fun x₀ x v ↦ (Manifold.trivializationAt_model_space_symmL x₀ x v).trans
      (fromTangentSpaceₗᵢ_symm_apply x v).symm

/-- The point of `E` of a pair of `G_k(TE)`. -/
@[simp]
theorem vectorSpaceHomeomorph_apply_fst [CompleteSpace E]
    (p : grassmannBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) k) :
    (vectorSpaceHomeomorph E k p).1 = p.val.proj :=
  homeomorphProd_apply_fst ..

/-- The plane of `E` of a pair `(x, P)` of `G_k(TE)` is `P`, read in `E = T_x E`. -/
@[simp]
theorem coe_vectorSpaceHomeomorph_apply_snd [CompleteSpace E]
    (p : grassmannBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) k) :
    ((vectorSpaceHomeomorph E k p).2 : E →L[ℝ] E) = (p.val.snd : E →L[ℝ] E) :=
  (coe_homeomorphProd_apply_snd ..).trans (conj_fromTangentSpaceₗᵢ _ _)

/-- A pair `(x, P)`, as a point of `G_k(TE)`. -/
@[simp]
theorem vectorSpaceHomeomorph_symm_apply [CompleteSpace E] (x : E)
    (P : Euclidean.grassmannian ℝ E k) :
    (vectorSpaceHomeomorph E k).symm (x, P) = fiberIncl E (TangentSpace 𝓘(ℝ, E) : E → Type _) k x
      (((fromTangentSpaceₗᵢ x).grassmannianCongr k).symm P) :=
  homeomorphProd_symm_apply ..

/-! ### An open subset -/

variable {W : Opens E}

/-- The identification of `T_x W` with `E` is the identity of `E`. -/
private theorem opens_fromTangentSpaceₗᵢ_apply (x : W) (v : TangentSpace 𝓘(ℝ, E) x) :
    ((Manifold.tangentSpaceOpenLinearIsometryEquiv W x).trans (fromTangentSpaceₗᵢ (x : E))) v =
      (v : E) := by
  rw [LinearIsometryEquiv.trans_apply, Manifold.coe_tangentSpaceOpenLinearIsometryEquiv,
    Manifold.tangentSpaceOpenEquiv_apply]
  exact fromTangentSpaceₗᵢ_apply (x : E) v

/-- **The Grassmann bundle of an open subset of Euclidean space.** The tangent spaces of `W ⊆ E`
are `E`, so `G_k(TW)` is `W × G(E, k)`. -/
def opensHomeomorph [CompleteSpace E] (W : Opens E) (k : ℕ) :
    grassmannBundle E (TangentSpace 𝓘(ℝ, E) : W → Type _) k ≃ₜ
      W × Euclidean.grassmannian ℝ E k :=
  homeomorphProd k
    (fun x ↦ (Manifold.tangentSpaceOpenLinearIsometryEquiv W x).trans (fromTangentSpaceₗᵢ (x : E)))
    (Manifold.mem_trivializationAt_opens_model_space_baseSet (𝕜 := ℝ))
    fun x₀ x v ↦ (Manifold.trivializationAt_opens_model_space_symmL x₀ x v).trans
      ((LinearIsometryEquiv.eq_symm_apply _).2 (opens_fromTangentSpaceₗᵢ_apply x v))

/-- The point of `W` of a pair of `G_k(TW)`. -/
@[simp]
theorem opensHomeomorph_apply_fst [CompleteSpace E]
    (p : grassmannBundle E (TangentSpace 𝓘(ℝ, E) : W → Type _) k) :
    (opensHomeomorph W k p).1 = p.val.proj :=
  homeomorphProd_apply_fst ..

/-- The plane of `E` of a pair `(x, P)` of `G_k(TW)` is `P`, read in `E = T_x W`. -/
@[simp]
theorem coe_opensHomeomorph_apply_snd [CompleteSpace E]
    (p : grassmannBundle E (TangentSpace 𝓘(ℝ, E) : W → Type _) k) :
    ((opensHomeomorph W k p).2 : E →L[ℝ] E) = (p.val.snd : E →L[ℝ] E) := by
  refine (coe_homeomorphProd_apply_snd ..).trans ?_
  ext v
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, opens_fromTangentSpaceₗᵢ_apply]
  exact congrArg (p.val.snd : E →L[ℝ] E)
    ((LinearIsometryEquiv.symm_apply_eq _).2 (opens_fromTangentSpaceₗᵢ_apply _ v).symm)

/-- The base point of the point of `G_k(TW)` of a pair `(x, P)` is `x`. -/
@[simp]
theorem proj_opensHomeomorph_symm_apply [CompleteSpace E] (q : W × Euclidean.grassmannian ℝ E k) :
    ((opensHomeomorph W k).symm q).val.proj = q.1 := by
  rw [← opensHomeomorph_apply_fst, Homeomorph.apply_symm_apply]

/-- The plane of the point of `G_k(TW)` of a pair `(x, P)` is `P`, read in `E = T_x W`. -/
@[simp]
theorem coe_opensHomeomorph_symm_apply_snd [CompleteSpace E]
    (q : W × Euclidean.grassmannian ℝ E k) :
    (((opensHomeomorph W k).symm q).val.snd : E →L[ℝ] E) = (q.2 : E →L[ℝ] E) := by
  rw [← coe_opensHomeomorph_apply_snd, Homeomorph.apply_symm_apply]

/-! ### Immersions of an open subset -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E]

/-- A `C¹` immersion `g` of an open subset `W` of a Euclidean space `E` into `M` induces a
continuous map from `W × G(E, k)` to `G_k(TM)`, which sends `(y, Q)` to `(g y, dg_y(Q))`. -/
theorem exists_continuous_imagePlane_opens (W : Opens E) {g : W → M}
    (hg : ContMDiff 𝓘(ℝ, E) I 1 g) (hi : ∀ y, Injective (mfderiv 𝓘(ℝ, E) I g y)) :
    ∃ h : W × Euclidean.grassmannian ℝ E k → grassmannBundle F (TangentSpace I : M → Type _) k,
      Continuous h ∧ ∀ q, (h q).val.proj = g q.1 ∧
        ((h q).val.snd.range : Submodule ℝ F) =
          (q.2 : E →L[ℝ] E).range.map (mfderiv 𝓘(ℝ, E) I g q.1 : E →L[ℝ] F).toLinearMap := by
  have hJ (p : grassmannBundle E (TangentSpace 𝓘(ℝ, E) : W → Type _) k) :
      jacobian g (mfderiv 𝓘(ℝ, E) I g) p ≠ 0 := (jacobian_pos (hi _)).ne'
  refine ⟨fun q ↦ imagePlane F g (mfderiv 𝓘(ℝ, E) I g)
    ⟨(opensHomeomorph W k).symm q, hJ _⟩, ?_, fun q ↦ ?_⟩
  · have hc : Continuous (imagePlane (F := E) (k := k) F g (mfderiv 𝓘(ℝ, E) I g)) :=
      continuous_imagePlane (A := mfderiv 𝓘(ℝ, E) I g) hg.continuous
        fun y ↦ (hg y).continuousAt_inCoordinates_mfderiv
    exact hc.comp ((opensHomeomorph W k).symm.continuous.subtype_mk _)
  · set p := (opensHomeomorph W k).symm q
    have hq₁ : p.val.proj = q.1 := proj_opensHomeomorph_symm_apply q
    have hq₂ : (p.val.snd : E →L[ℝ] E) = (q.2 : E →L[ℝ] E) :=
      coe_opensHomeomorph_symm_apply_snd q
    have hp := coe_imagePlane_apply (F' := F) g (mfderiv 𝓘(ℝ, E) I g) ⟨p, hJ p⟩
    have h : (mfderiv 𝓘(ℝ, E) I g p.val.proj ∘L p.val.snd).range.starProjection.range =
        p.val.snd.range.map (mfderiv 𝓘(ℝ, E) I g p.val.proj).toLinearMap := by
      rw [Submodule.range_starProjection, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.range_comp]
    refine ⟨(congrArg TotalSpace.proj hp).trans (congrArg g hq₁), ?_⟩
    -- The tangent spaces of `M` are `F` and those of `W` are `E`, at every point. So the planes
    -- over different points can be compared in `F`, and the base points and the planes replaced in
    -- turn.
    have h₁ := congrArg (fun A : E →L[ℝ] F ↦ (p.val.snd : E →L[ℝ] E).range.map A.toLinearMap)
      (mfderiv_congr_point (I := 𝓘(ℝ, E)) (I' := I) (f := g) hq₁)
    have h₂ := congrArg (fun Q : E →L[ℝ] E ↦
      Q.range.map (mfderiv 𝓘(ℝ, E) I g q.1 : E →L[ℝ] F).toLinearMap) hq₂
    have h₀ := congrArg (β := Submodule ℝ F) (fun r : TotalSpace (F →L[ℝ] F) fun x : M ↦
      TangentSpace I x →L[ℝ] TangentSpace I x ↦ r.snd.range) hp
    exact h₀.trans (h.trans (h₁.trans h₂))

end TauCeti.grassmannBundle
