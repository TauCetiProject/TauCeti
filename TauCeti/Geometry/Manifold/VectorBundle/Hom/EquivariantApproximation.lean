/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Smooth equivariant isomorphisms of complex bundles

A continuous complex-linear isomorphism that intertwines smooth real structures can be
replaced by a smooth complex-linear isomorphism intertwining the same structures. We use
strict positivity relative to the original isomorphism and a continuous real fibre metric
to give convex sets consisting of invertible maps. We impose positivity both at the given
point and after conjugating to its partner. Consequently averaging a smooth approximation
with its conjugate preserves invertibility.

## Main result

* `TauCeti.exists_contMDiff_equivariant_complexBundleEquiv`: smooth replacement of a continuous
  complex bundle isomorphism that intertwines smooth conjugate-linear involutions.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap FiberBundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {M F G : Type*} {V W : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, AddCommGroup (W x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℝ (W x)]

private abbrev homApply (G : Type*) (A : ∀ x, V x →L[ℝ] W x)
    (z : TotalSpace F V) : TotalSpace G W := ⟨z.proj, A z.proj z.snd⟩

private abbrev liftApply (F : Type*) {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (z : TotalSpace F V) : TotalSpace F V := ⟨τ z.proj, J z.proj z.snd⟩

private def conjugateHom {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x)) (A : ∀ x, V x →L[ℝ] W x) (x : M) :
    V x →L[ℝ] W x :=
  (K x).symm.toContinuousLinearMap.comp ((A (τ x)).comp (J x).toContinuousLinearMap)

private theorem homApply_conjugateHom {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x)) (hK : Involutive (liftApply G K))
    (A : ∀ x, V x →L[ℝ] W x) :
    (homApply (F := F) G (conjugateHom J K A)) = liftApply G K ∘ homApply G A ∘ liftApply F J := by
  funext z
  apply hK.injective
  simp only [Function.comp_apply]
  rw [hK (homApply G A (liftApply F J z))]
  change (⟨τ z.proj, K z.proj (conjugateHom J K A z.proj z.snd)⟩ : TotalSpace G W) =
    ⟨τ z.proj, A (τ z.proj) (J z.proj z.snd)⟩
  simp [conjugateHom]

private theorem conjugateHom_involutive {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x)) (hJ : Involutive (liftApply F J))
    (hK : Involutive (liftApply G K)) : Involutive (conjugateHom J K) := by
  intro A
  funext x
  ext v
  apply TotalSpace.mk_injective (F := G) x
  change homApply G (conjugateHom J K (conjugateHom J K A)) (⟨x, v⟩ : TotalSpace F V) = _
  rw [congrFun (homApply_conjugateHom J K hK (conjugateHom J K A)),
    Function.comp_apply, Function.comp_apply, congrFun (homApply_conjugateHom J K hK A)]
  simp only [Function.comp_apply]
  rw [hJ (⟨x, v⟩ : TotalSpace F V), hK (homApply G A (⟨x, v⟩ : TotalSpace F V))]

private theorem conjugateHom_apply_lifted {τ : M → M}
    (J : ∀ x, V x ≃L[ℝ] V (τ x)) (K : ∀ x, W x ≃L[ℝ] W (τ x))
    (hJ : Involutive (liftApply F J)) (hK : Involutive (liftApply G K))
    (A : ∀ x, V x →L[ℝ] W x) (x : M) (v : V x) :
    conjugateHom J K A (τ x) (J x v) = K x (A x v) := by
  apply TotalSpace.mk_injective (F := G) (τ x)
  have h := congrFun (homApply_conjugateHom J K hK A) (liftApply F J ⟨x, v⟩)
  simp only [Function.comp_apply] at h
  rw [hJ (⟨x, v⟩ : TotalSpace F V)] at h
  exact h

private theorem relativePositive_bijective {x : M} [FiniteDimensional ℝ (V x)] (f : V x ≃L[ℝ] W x)
    (g : V x →L[ℝ] V x →L[ℝ] ℝ) {A : V x →L[ℝ] W x}
    (hA : ∀ v, v ≠ 0 → 0 < g (f.symm (A v)) v) : Bijective A := by
  have hker : ∀ v, A v = 0 → v = 0 := by
    intro v hv
    by_contra hn
    simpa [hv] using hA v hn
  have hinj : Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.2 hker)
  have hcomp : Surjective (f.symm.toLinearEquiv.toLinearMap.comp A.toLinearMap) :=
    LinearMap.surjective_of_injective (f.symm.injective.comp hinj)
  refine ⟨hinj, fun w ↦ ?_⟩
  obtain ⟨v, hv⟩ := hcomp (f.symm w)
  exact ⟨v, f.symm.injective hv⟩

section FibreAlgebra

variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

omit [∀ x, ContinuousSMul ℝ (W x)] in
private theorem conjugateHom_add {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x)) (A B : ∀ x, V x →L[ℝ] W x) (x : M) :
    conjugateHom J K (A + B) x = conjugateHom J K A x + conjugateHom J K B x := by
  ext v
  simp [conjugateHom]

omit [∀ x, IsTopologicalAddGroup (W x)] in
private theorem conjugateHom_smul {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x)) (c : ℝ) (A : ∀ x, V x →L[ℝ] W x) (x : M) :
    conjugateHom J K (c • A) x = c • conjugateHom J K A x := by
  ext v
  simp [conjugateHom]

private def transferHom {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x)) (x : M) :
    (V x →L[ℝ] W x) →ₗ[ℝ] (V (τ x) →L[ℝ] W (τ x)) where
  toFun A := (K x).toContinuousLinearMap.comp (A.comp (J x).symm.toContinuousLinearMap)
  map_add' A B := by ext v; simp
  map_smul' c A := by ext v; simp

private theorem transferHom_eq {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x)) (hJ : Involutive (liftApply F J))
    (hK : Involutive (liftApply G K)) (A : ∀ x, V x →L[ℝ] W x) (x : M) :
    transferHom J K x (A x) = conjugateHom J K A (τ x) := by
  ext w
  obtain ⟨v, rfl⟩ := (J x).surjective w
  simp [transferHom, conjugateHom_apply_lifted J K hJ hK A x v]

private theorem convex_relativePositive (f : V x ≃L[ℝ] W x) (g : V x →L[ℝ] V x →L[ℝ] ℝ) :
    Convex ℝ {A : V x →L[ℝ] W x | ∀ v, v ≠ 0 → 0 < g (f.symm (A v)) v} := by
  rintro A hA B hB a b ha hb hab v hv
  change 0 < g (f.symm ((a • A + b • B) v)) v
  simp only [add_apply, smul_apply, map_add, map_smul]
  have hpos : 0 < a ∨ 0 < b := by
    by_contra! h
    linarith [h.1, h.2]
  rcases hpos with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hA v hv)) (mul_nonneg hb (hB v hv).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hA v hv).le) (mul_pos h (hB v hv))

end FibreAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℝ (W x)]
  [TopologicalSpace (TotalSpace F V)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle F V] [FiberBundle G W] [VectorBundle ℝ F V] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]

private abbrev homTotal (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V W : M → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, AddCommGroup (W x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℝ (W x)] :=
  TotalSpace (F →L[ℝ] G) (fun x ↦ V x →L[ℝ] W x)

private abbrev homSection (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (A : ∀ x, V x →L[ℝ] W x) (x : M) :
    homTotal F G V W := ⟨x, A x⟩

omit [FiniteDimensional ℝ X] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ G] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I] in
private theorem contMDiff_conjugateHom {τ : M → M} (J : ∀ x, V x ≃L[ℝ] V (τ x))
    (K : ∀ x, W x ≃L[ℝ] W (τ x))
    (hJ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ (liftApply F J))
    (hK : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G)) ∞ (liftApply G K))
    (hKi : Involutive (liftApply G K)) (A : ∀ x, V x →L[ℝ] W x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G A)) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G (conjugateHom J K A)) := by
  apply (contMDiff_hom_bundle_iff (F₁ := F) (F₂ := G) _).2
  change ContMDiff _ _ _ (homApply G (conjugateHom J K A))
  rw [homApply_conjugateHom J K hKi A]
  exact hK.comp (((contMDiff_hom_bundle_iff (F₁ := F) (F₂ := G) A).1 hA).comp hJ)

omit [T2Space M] [SigmaCompactSpace M] in
private theorem continuous_relativeForm (f : ∀ x, V x ≃L[ℝ] W x)
    (hf : Continuous (homApply (F := F) G (fun x ↦ (f x).toContinuousLinearMap)))
    (g : ContinuousRiemannianMetric F V) (A : ∀ x, V x →L[ℝ] W x)
    (hA : Continuous (homSection F G A)) :
    Continuous (homSection F (F →L[ℝ] ℝ) (fun x ↦
      (g.inner x).comp ((f x).symm.toContinuousLinearMap.comp (A x)))) := by
  have hf' : Continuous (homSection G F (fun x ↦ (f x).symm.toContinuousLinearMap)) :=
    (continuous_hom_bundle_iff (F₁ := G) (F₂ := F) _).2 (continuous_bundle_symm f hf)
  exact g.continuous.clm_bundle_comp (hf'.clm_bundle_comp hA)

omit [T2Space M] [SigmaCompactSpace M] in
private theorem eventually_relativePositive (f : ∀ x, V x ≃L[ℝ] W x)
    (hf : Continuous (homApply (F := F) G (fun x ↦ (f x).toContinuousLinearMap)))
    (g : ContinuousRiemannianMetric F V) (A : ∀ x, V x →L[ℝ] W x)
    (hA : Continuous (homSection F G A)) {x : M} (hx : ∀ v, v ≠ 0 → 0 < g.inner x
      ((f x).symm (A x v)) v) :
    ∀ᶠ y in 𝓝 x, ∀ v, v ≠ 0 → 0 < g.inner y ((f y).symm (A y v)) v :=
  (continuous_relativeForm f hf g A hA).continuousAt.preimage_mem_nhds
    ((isOpen_setOf_forall_bilinear_bundle_apply_self_pos (F := F) (V := V)).mem_nhds hx)

omit [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I] in
private theorem exists_contMDiff_approxHom {τ : M → M}
    (J : ∀ x, V x ≃L[ℝ] V (τ x)) (K : ∀ x, W x ≃L[ℝ] W (τ x))
    (hJ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ (liftApply F J))
    (hK : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G)) ∞ (liftApply G K))
    (hJi : Involutive (liftApply F J)) (hKi : Involutive (liftApply G K))
    (f : ∀ x, V x ≃L[ℝ] W x) (g : ContinuousRiemannianMetric F V)
    (hf : Continuous (homApply (F := F) G (fun x ↦ (f x).toContinuousLinearMap)))
    (hτ : Continuous τ) (hEq : ∀ x v, f (τ x) (J x v) = K x (f x v))
    (S : ∀ x, Submodule ℝ (V x →L[ℝ] W x))
    (hlocal : ∀ x, ∃ A : ∀ y, V y →L[ℝ] W y,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G A) ∧
      A x = (f x).toContinuousLinearMap ∧ ∀ y, A y ∈ S y) :
    ∃ A : ∀ x, V x →L[ℝ] W x,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G A) ∧
      (∀ x, A x ∈ S x) ∧
      (∀ x v, v ≠ 0 → 0 < g.inner x ((f x).symm (A x v)) v) ∧
      ∀ x v, v ≠ 0 → 0 < g.inner (τ x)
        ((f (τ x)).symm (conjugateHom J K A (τ x) v)) v := by
  let P (x : M) : Set (V x →L[ℝ] W x) :=
    {A | ∀ v, v ≠ 0 → 0 < g.inner x ((f x).symm (A v)) v}
  let t (x : M) := (P x ∩ (transferHom J K x) ⁻¹' P (τ x)) ∩ (S x : Set _)
  have hP (x : M) : Convex ℝ (P x) := convex_relativePositive (f x) (g.inner x)
  have ht (x : M) : Convex ℝ (t x) :=
    ((hP x).inter ((hP (τ x)).linear_preimage (transferHom J K x))).inter (S x).convex
  have hloc (x : M) : ∃ U ∈ 𝓝 x, ∃ A : ∀ y, V y →L[ℝ] W y,
      ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G A) U ∧
      ∀ y ∈ U, A y ∈ t y := by
    obtain ⟨A, hA, hAx, hS⟩ := hlocal x
    have h₁ : A x ∈ P x := fun v hv ↦ by simpa [hAx] using g.pos x v hv
    have h₂ : conjugateHom J K A (τ x) ∈ P (τ x) := by
      intro v hv
      obtain ⟨w, rfl⟩ := (J x).surjective v
      rw [conjugateHom_apply_lifted J K hJi hKi, hAx]
      simpa [← hEq x w] using g.pos (τ x) (J x w) hv
    have hloc₁ : ∀ᶠ y in 𝓝 x, A y ∈ P y :=
      eventually_relativePositive f hf g A hA.continuous h₁
    have hloc₂ : ∀ᶠ y in 𝓝 x, conjugateHom J K A (τ y) ∈ P (τ y) :=
      hτ.continuousAt.eventually_mem (eventually_relativePositive f hf g _
        (contMDiff_conjugateHom J K hJ hK hKi A hA).continuous h₂)
    refine ⟨{y | A y ∈ t y}, ?_, A, hA.contMDiffOn, fun _ hy ↦ hy⟩
    filter_upwards [hloc₁, hloc₂] with y hy₁ hy₂
    exact ⟨⟨hy₁, by simpa only [mem_preimage, transferHom_eq J K hJi hKi] using hy₂⟩, hS y⟩
  obtain ⟨A, hA⟩ := exists_contMDiffSection_forall_mem_convex_of_local I
    (fun x ↦ V x →L[ℝ] W x) t ht hloc
  refine ⟨A, A.contMDiff, fun x ↦ (hA x).2, fun x ↦ (hA x).1.1, fun x ↦ ?_⟩
  exact transferHom_eq J K hJi hKi A x ▸ (hA x).1.2

omit [ContMDiffVectorBundle ∞ G W I] in
private theorem exists_contMDiff_equivariantHom {τ : M → M}
    (J : ∀ x, V x ≃L[ℝ] V (τ x)) (K : ∀ x, W x ≃L[ℝ] W (τ x))
    (hJ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ (liftApply F J))
    (hK : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G)) ∞ (liftApply G K))
    (hJi : Involutive (liftApply F J)) (hKi : Involutive (liftApply G K))
    (f : ∀ x, V x ≃L[ℝ] W x)
    (hf : Continuous (homApply (F := F) G (fun x ↦ (f x).toContinuousLinearMap)))
    (hτ : Continuous τ) (hEq : ∀ x v, f (τ x) (J x v) = K x (f x v))
    (S : ∀ x, Submodule ℝ (V x →L[ℝ] W x))
    (hS : ∀ A : ∀ x, V x →L[ℝ] W x, (∀ x, A x ∈ S x) → ∀ x, conjugateHom J K A x ∈ S x)
    (hlocal : ∀ x, ∃ A : ∀ y, V y →L[ℝ] W y,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G A) ∧
      A x = (f x).toContinuousLinearMap ∧ ∀ y, A y ∈ S y) :
    ∃ A : ∀ x, V x →L[ℝ] W x,
      ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞ (homApply (F := F) G A) ∧
      (∀ x, A x ∈ S x) ∧ (∀ x, Bijective (A x)) ∧ ∀ x v, A (τ x) (J x v) = K x (A x v) := by
  obtain ⟨g₀⟩ :=
    nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  let g := g₀.toContinuousRiemannianMetric
  obtain ⟨A, hA, hAS, hp, hcp⟩ :=
    exists_contMDiff_approxHom J K hJ hK hJi hKi f g hf hτ hEq S hlocal
  let C := conjugateHom J K A
  let B : ∀ x, V x →L[ℝ] W x := (2⁻¹ : ℝ) • (A + C)
  have hC : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G C) :=
    contMDiff_conjugateHom J K hJ hK hKi A hA
  have hτi : Involutive τ := fun x ↦ congrArg TotalSpace.proj (hJi (⟨x, 0⟩ : TotalSpace F V))
  have hBS (x : M) : B x ∈ S x := (S x).smul_mem _ ((S x).add_mem (hAS x) (hS A hAS x))
  have hB : conjugateHom J K B = B := by
    funext x
    dsimp only [B]
    rw [conjugateHom_smul, conjugateHom_add, conjugateHom_involutive J K hJi hKi A]
    exact congrArg ((2⁻¹ : ℝ) • ·) (add_comm _ _)
  refine ⟨B, (contMDiff_hom_bundle_iff B).1 ((hA.add_section hC).const_smul_section), hBS,
    fun x ↦ ?_, fun x v ↦ ?_⟩
  · have hfin := VectorBundle.finiteDimensional ℝ F V x
    apply relativePositive_bijective (f x) (g.inner x)
    have hcpos (y : M) : ∀ v, v ≠ 0 → 0 < g.inner y ((f y).symm (C y v)) v :=
      by
        obtain ⟨z, rfl⟩ := hτi.surjective y
        exact hcp z
    have h := (convex_relativePositive (f x) (g.inner x)) (hp x) (hcpos x)
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa [B, Pi.smul_apply, Pi.add_apply, smul_add] using h
  · simpa only [hB] using (conjugateHom_apply_lifted J K hJi hKi B x v)

section Complex

variable [NormedSpace ℂ F] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ G]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℂ (W x)]
  [VectorBundle ℂ F V] [VectorBundle ℂ G W]

private def complexLinearHom (x : M) : Submodule ℝ (V x →L[ℝ] W x) where
  carrier := {A | ∀ v, A (Complex.I • v) = Complex.I • A v}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    intro v
    simp only [add_apply, hA v, hB v, smul_add]
  smul_mem' c A hA := by
    intro v
    simp only [smul_apply, hA v, smul_comm c Complex.I]

omit [FiniteDimensional ℝ X] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ G] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I] in
private theorem contMDiff_complexLinearPart (A : ∀ x, V x →L[ℝ] W x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G A)) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (homSection F G fun x ↦ (A x).complexLinearPart.restrictScalars ℝ) := by
  let C (x : M) : V x →L[ℝ] W x := (Complex.smulIEquiv (W x)).toContinuousLinearMap.comp
    ((A x).comp (Complex.smulIEquiv (V x)).toContinuousLinearMap)
  have hI₁ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V ↦ TotalSpace.mk' F z.proj (Complex.I • z.snd)) :=
    contMDiff_const.smul_totalSpace contMDiff_id
  have hI₂ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace G W ↦ TotalSpace.mk' G z.proj (Complex.I • z.snd)) :=
    contMDiff_const.smul_totalSpace contMDiff_id
  have hc : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G C) :=
    (contMDiff_hom_bundle_iff C).2 <|
      (hI₂.comp (((contMDiff_hom_bundle_iff A).1 hA).comp hI₁)).congr fun z ↦ by
        simp [C, Function.comp_apply]
  apply ((hA.sub_section hc).const_smul_section (a := (2⁻¹ : ℝ))).congr
  intro x
  congr 1
  ext v
  simp [C]

omit [SigmaCompactSpace M] [FiniteDimensional ℝ G] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
private theorem exists_contMDiff_complexLinearHom_eq (x : M) (P : V x →L[ℂ] W x) :
    ∃ A : ∀ y, V y →L[ℝ] W y,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (homSection F G A) ∧
      A x = P.restrictScalars ℝ ∧ ∀ y, A y ∈ complexLinearHom (V := V) (W := W) y := by
  obtain ⟨A, hA, hAx⟩ := FiberBundle.exists_contMDiff_section_eq
    (V := fun y ↦ V y →L[ℝ] W y) I (F →L[ℝ] G) ∞ (P.restrictScalars ℝ)
  refine ⟨fun y ↦ (A y).complexLinearPart.restrictScalars ℝ,
    contMDiff_complexLinearPart A hA, ?_, fun y v ↦ (A y).complexLinearPart.map_smul _ v⟩
  simp only [hAx, complexLinearPart_restrictScalars]

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℂ (W x)] in
private theorem conjugateHom_mem_complexLinearHom {τ : M → M}
    (J : ∀ x, V x ≃L[ℝ] V (τ x)) (K : ∀ x, W x ≃L[ℝ] W (τ x))
    (hJ : ∀ x v, J x (Complex.I • v) = -(Complex.I • J x v))
    (hK : ∀ x v, K x (Complex.I • v) = -(Complex.I • K x v))
    (A : ∀ x, V x →L[ℝ] W x) (hA : ∀ x, A x ∈ complexLinearHom (V := V) (W := W) x)
    (x : M) : conjugateHom J K A x ∈ complexLinearHom (V := V) (W := W) x := by
  intro v
  apply (K x).injective
  rw [hK]
  change K x ((K x).symm (A (τ x) (J x (Complex.I • v)))) =
    -(Complex.I • K x ((K x).symm (A (τ x) (J x v))))
  rw [(K x).apply_symm_apply, (K x).apply_symm_apply, hJ, map_neg, hA (τ x) (J x v)]

omit [FiniteDimensional ℝ G]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℂ (W x)] in
/-- A continuous complex-linear bundle isomorphism intertwining two smooth conjugate-linear
involutions over the same base map admits a smooth complex-linear replacement intertwining the
same involutions. Its inverse is smooth on the native total spaces. Conjugate linearity of the
real-linear lifts is expressed by anticommutation with multiplication by `I`. -/
theorem exists_contMDiff_equivariant_complexBundleEquiv {τ : M → M}
    (J : ∀ x, V x ≃L[ℝ] V (τ x)) (K : ∀ x, W x ≃L[ℝ] W (τ x))
    (hJ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V ↦ TotalSpace.mk' F (τ z.proj) (J z.proj z.snd)))
    (hK : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace G W ↦ TotalSpace.mk' G (τ z.proj) (K z.proj z.snd)))
    (hJi : Involutive (fun z : TotalSpace F V ↦ TotalSpace.mk' F (τ z.proj) (J z.proj z.snd)))
    (hKi : Involutive (fun z : TotalSpace G W ↦ TotalSpace.mk' G (τ z.proj) (K z.proj z.snd)))
    (hJI : ∀ x v, J x (Complex.I • v) = -(Complex.I • J x v))
    (hKI : ∀ x v, K x (Complex.I • v) = -(Complex.I • K x v))
    (f : ∀ x, V x ≃L[ℂ] W x)
    (hf : Continuous (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (f z.proj z.snd)))
    (hEq : ∀ x v, f (τ x) (J x v) = K x (f x v)) :
    ∃ A : ∀ x, V x ≃L[ℂ] W x,
      ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
        (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (A z.proj z.snd)) ∧
      ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : TotalSpace G W ↦ TotalSpace.mk' F z.proj ((A z.proj).symm z.snd)) ∧
      ∀ x v, A (τ x) (J x v) = K x (A x v) := by
  classical
  by_cases hM : Nonempty M
  · have : ∀ x, IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup ℝ F V
    have : ∀ x, IsTopologicalAddGroup (W x) := VectorBundle.isTopologicalAddGroup ℝ G W
    have : ∀ x, ContinuousSMul ℝ (V x) := VectorBundle.continuousSMul ℝ F V
    have : ∀ x, ContinuousSMul ℝ (W x) := VectorBundle.continuousSMul ℝ G W
    have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
    have : ∀ x, ContinuousSMul ℂ (W x) := VectorBundle.continuousSMul ℂ G W
    let fR (x : M) := (f x).restrictScalars' ℝ
    have : FiniteDimensional ℝ G := by
      obtain ⟨x⟩ := hM
      have := VectorBundle.finiteDimensional ℝ F V x
      have := (fR x).toLinearEquiv.finiteDimensional
      exact (VectorBundle.continuousLinearEquivAt ℝ G W x).toLinearEquiv.finiteDimensional
    have hzero : Continuous (zeroSection F V) := Trivialization.continuous_zeroSection ℝ
    have hτ : Continuous τ := (continuous_proj F V).comp (hJ.continuous.comp hzero)
    have hfR : Continuous (homApply (F := F) G (fun x ↦ (fR x).toContinuousLinearMap)) := by
      apply hf.congr
      intro z
      exact congrArg (TotalSpace.mk' G z.proj)
        (congrFun (ContinuousLinearEquiv.coe_restrictScalars' ℝ (f z.proj)) z.snd).symm
    have hEqR : ∀ x v, fR (τ x) (J x v) = K x (fR x v) := by
      simpa only [fR, ContinuousLinearEquiv.coe_restrictScalars'] using hEq
    obtain ⟨A, hA, hAS, hbij, hAeq⟩ := exists_contMDiff_equivariantHom J K hJ hK hJi hKi
      fR hfR hτ hEqR (complexLinearHom (V := V) (W := W))
      (conjugateHom_mem_complexLinearHom J K hJI hKI) (fun x ↦ by
        simpa only [fR, ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars'] using
          (exists_contMDiff_complexLinearHom_eq (I := I) (F := F) (G := G) x
            (f x).toContinuousLinearMap))
    let R (x : M) : V x ≃L[ℝ] W x := by
      let := FiberBundle.t2Space F V x
      let := FiberBundle.t2Space G W x
      let := VectorBundle.finiteDimensional ℝ F V x
      exact (LinearEquiv.ofBijective (A x).toLinearMap (hbij x)).toContinuousLinearEquiv
    have hRI (x : M) : ∀ v, R x (Complex.I • v) = Complex.I • R x v := hAS x
    refine ⟨fun x ↦ (R x).complexOfMapISmul (hRI x), ?_, ?_, ?_⟩
    · exact hA.congr fun z ↦ congrArg (TotalSpace.mk' G z.proj)
        ((R z.proj).complexOfMapISmul_apply (hRI z.proj) z.snd)
    · exact (contMDiff_bundle_symm R hA).congr fun z ↦ congrArg (TotalSpace.mk' F z.proj)
        ((R z.proj).complexOfMapISmul_symm_apply (hRI z.proj) z.snd)
    · intro x v
      calc
        (R (τ x)).complexOfMapISmul (hRI (τ x)) (J x v) = R (τ x) (J x v) :=
          (R (τ x)).complexOfMapISmul_apply (hRI (τ x)) (J x v)
        _ = K x (R x v) := hAeq x v
        _ = K x ((R x).complexOfMapISmul (hRI x) v) :=
          congrArg (K x) ((R x).complexOfMapISmul_apply (hRI x) v).symm
  · exact ⟨fun x ↦ (hM ⟨x⟩).elim, fun z ↦ (hM ⟨z.proj⟩).elim,
      fun z ↦ (hM ⟨z.proj⟩).elim, fun x ↦ (hM ⟨x⟩).elim⟩

end Complex

end TauCeti
