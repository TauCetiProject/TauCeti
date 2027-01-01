/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ModelFiber
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule

/-!
# Smooth fibre metrics and changes of the model fibre

A `C^n` Riemannian metric on a vector bundle `V` stays `C^n` when the model fibre `F` of `V` is
replaced by a continuously linearly equivalent space `G`
(`IsContMDiffRiemannianBundle.ofModelFiberContinuousLinearEquiv`). The fibres and their inner
products do not change, and the charts of the new structure are those of `V` followed by
`L : F ≃L[ℝ] G` on the fibres, so in coordinates the metric is only precomposed with the constant
map `L⁻¹` in both arguments.

This lets one assume that the model fibre of a bundle with a smooth metric is a Euclidean space. For
a complex bundle with a `C^n` Hermitian metric,
`IsContMDiffRiemannianBundle.exists_euclideanSpace_modelFiber` provides the bundle structure with
model fibre `EuclideanSpace ℂ (Fin (finrank ℂ F))` and the complex-linear identification of the
`C^n` sections.
-/

public section

open Bundle Topology
open scoped Manifold ContDiff

variable {EB H B F G : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EB H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] {n : ℕ∞ω} [TopologicalSpace (TotalSpace G V)]

/-- **A change of the model fibre preserves `C^n` metrics.** If the fibres of a vector bundle `V`
carry inner products forming a `C^n` metric for the model fibre `F`, then they form a `C^n` metric
for the bundle structure with model fibre `G` transported along a continuous linear equivalence
`L : F ≃L[ℝ] G`. -/
theorem IsContMDiffRiemannianBundle.ofModelFiberContinuousLinearEquiv
    [IsContMDiffRiemannianBundle I n F V] (L : F ≃L[ℝ] G)
    (hi : IsInducing fun p : TotalSpace G V ↦ TotalSpace.mk' F p.proj p.snd) :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    letI : VectorBundle ℝ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    IsContMDiffRiemannianBundle I n G V := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  let : VectorBundle ℝ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  obtain ⟨g, hg, hgV⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := n) (F := F)
    (E := V)
  refine ⟨⟨g, fun x ↦ ?_, hgV⟩⟩
  have h := hg x
  rw [contMDiffAt_hom_bundle] at h ⊢
  -- In the charts at `x`, the metric for `G` is the metric for `F` with both arguments read
  -- through `L⁻¹`.
  let A : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] G →L[ℝ] G →L[ℝ] ℝ := L.arrowCongr (L.arrowCongr (.refl ℝ ℝ))
  refine ⟨contMDiffAt_id, (A.contMDiff.contMDiffAt.comp x h.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x)] with y hy
  have hy' : y ∈ (trivializationAt G V x).baseSet := by
    rwa [FiberBundle.trivializationAt_ofModelFiberHomeomorph,
      Trivialization.transModelFiber_baseSet]
  -- The chart for `G` at `x` is the chart for `F` followed by `L` on the fibres.
  have hs (u : G) :
      (trivializationAt G V x).symm y u = (trivializationAt F V x).symm y (L.symm u) := by
    have h := (trivializationAt G V x).symm_apply_apply_mk hy'
      ((trivializationAt F V x).symm y (L.symm u))
    rwa [FiberBundle.trivializationAt_ofModelFiberHomeomorph_snd,
      ContinuousLinearEquiv.coe_toHomeomorph, Trivialization.apply_mk_symm _ hy,
      L.apply_symm_apply] at h
  ext v w
  rw [Function.comp_apply, inCoordinates_apply_eq₂ (F₁ := G) (F₂ := G) hy' hy' (Set.mem_univ _)]
  simp only [A, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply]
  rw [inCoordinates_apply_eq₂ (F₁ := F) (F₂ := F) hy hy (Set.mem_univ _), hs, hs]

/-- **A Euclidean model fibre.** A complex bundle `V` of finite rank with a `C^n` Hermitian metric
and model fibre `F` is also a `C^n` bundle with model fibre `EuclideanSpace ℂ (Fin (finrank ℂ F))`,
and its metric is `C^n` for that structure too. The fibres do not change, and the two structures
have the same `C^n` sections; `S` is their identification. -/
theorem IsContMDiffRiemannianBundle.exists_euclideanSpace_modelFiber {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle n F V I]
    (hV : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
      IsContMDiffRiemannianBundle I n F V) :
    let G := EuclideanSpace ℂ (Fin (Module.finrank ℂ F))
    ∃ (_ : TopologicalSpace (TotalSpace G V)) (_ : FiberBundle G V) (_ : VectorBundle ℝ G V)
      (_ : VectorBundle ℂ G V) (_ : ContMDiffVectorBundle n G V I)
      (S : Cₛ^n⟮I; G, V⟯ ≃ₗ[ℂ] Cₛ^n⟮I; F, V⟯),
      (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
       IsContMDiffRiemannianBundle I n G V) ∧ ∀ u x, S u x = u x := by
  intro G
  let L : F ≃L[ℂ] G := .ofFinrankEq (by simp [G])
  -- `L` as a real equivalence. Unlike `ContinuousLinearEquiv.restrictScalars'`, this has the
  -- underlying map of `L` by definition, so both give the same fibre bundle structure.
  let L' : F ≃L[ℝ] G := (L.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  let := TauCeti.totalSpaceModelFiberInduced F G V
  have hi := TauCeti.isInducing_totalSpaceModelFiberInduced F G V
  let : FiberBundle G V := .ofModelFiberHomeomorph F L.toHomeomorph hi
  have : VectorBundle ℝ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L' hi
  have : VectorBundle ℂ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  have hsmooth (u : ∀ x, V x) :=
    contMDiff_modelFiber_section_iff (J := I) (I := I) (n := n) L' hi (f := id) (s := u)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv L' hi,
    { toFun u := ⟨u, (hsmooth u).1 u.contMDiff⟩
      invFun u := ⟨u, (hsmooth u).2 u.contMDiff⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl },
    (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
     IsContMDiffRiemannianBundle.ofModelFiberContinuousLinearEquiv L' hi), fun _ _ ↦ rfl⟩
