/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# Sections along a bundle projection that are parallel along the fibres

Let `p : V → M` be a vector bundle, `B` another vector bundle over `M` and `cov` a covariant
derivative on `B`. A section `σ` of `B` along `p` assigns to `z : V` a vector of `B (p z)`; it is a
section of the pullback bundle `p *ᵖ B`. On a tangent vector annihilated by the differential of the
base map, covariant differentiation along that map does not depend on `cov`
(`CovariantDerivative.alongMap_apply_of_mfderiv_eq_zero`): the Christoffel term vanishes. Since the
fibres of `p` are vector spaces, a differentiable `σ` with vanishing covariant derivative on the
vertical vectors `ker dp` is constant on each fibre, and conversely:

* over `ℝ` or `ℂ`, a differentiable section `σ` along `p` is parallel on vertical vectors exactly
  when it is the pullback `z ↦ s (p z)` of a section `s` of `B`
  (`CovariantDerivative.forall_alongMap_proj_eq_zero_iff`);
* for `n ≠ 0`, a `Cⁿ` section along `p` is parallel on vertical vectors exactly when it is the
  pullback of a `Cⁿ` section of `B`
  (`CovariantDerivative.forall_alongMap_proj_eq_zero_iff_exists_contMDiff`).

For the cotangent bundle these are the sections covariantly constant along the vertical
polarization.

## References

* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
-/

public section

open Bundle FiberBundle TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  (cov : CovariantDerivative I F₀ B)

/-- On a tangent vector annihilated by the differential of the base map, covariant differentiation
along the map is the derivative of the coordinate reading, for every covariant derivative. -/
theorem alongMap_apply_of_mfderiv_eq_zero
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
    {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N]
    (f : N → M) (σ : ∀ y, B (f y)) {y : N} {v : TangentSpace J y}
    (hv : mfderiv J I f y v = 0) :
    cov.alongMap J f σ y v =
      (trivializationAt F₀ B (f y)).symmL 𝕜 (f y)
        (mvfderiv J (sectionCoord 𝕜 (F := F₀) f σ (f y)) y v) := by
  rw [alongMap_apply, hv, map_zero, add_zero]

section Projection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [IsRCLikeNormedField 𝕜] {σ : ∀ z : TotalSpace F V, B z.proj}

/-- **Vertically parallel sections are constant on a fibre.** If a section `σ` of `B` along the
projection of a vector bundle `V` is differentiable at every point of the fibre of `V` over `x` and
its covariant derivative vanishes on the vertical vectors there, then on that fibre `σ` takes its
value at the zero vector. -/
theorem apply_mk_eq_apply_mk_zero_of_alongMap_proj_eq_zero {x : M}
    (hσ : ∀ a : V x, MDifferentiableAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F₀))
      (fun z : TotalSpace F V ↦ TotalSpace.mk' F₀ z.proj (σ z)) (TotalSpace.mk' F x a))
    (h : ∀ a : V x,
      ∀ v ∈ (mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) (TotalSpace.mk' F x a)).ker,
        cov.alongMap (I.prod 𝓘(𝕜, F)) (π F V) σ (TotalSpace.mk' F x a) v = 0) (b : V x) :
    σ (TotalSpace.mk' F x b) = σ (TotalSpace.mk' F x 0) := by
  have hx : x ∈ (trivializationAt F₀ B x).baseSet := mem_baseSet_trivializationAt F₀ B x
  -- The coordinate reading of `σ` in the trivialization of `B` at `x` is differentiable at the
  -- points of the fibre over `x`, and its derivative vanishes on vertical vectors.
  have hc (a : V x) : MDifferentiableAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, F₀)
      (sectionCoord 𝕜 (F := F₀) (V := B) (π F V) σ x) (TotalSpace.mk' F x a) :=
    mdifferentiableAt_sectionCoord (V := B) (π F V) σ (hσ a) hx
  have hd (a : V x) :
      ∀ v ∈ (mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) (TotalSpace.mk' F x a)).ker,
        mvfderiv (I.prod 𝓘(𝕜, F)) (sectionCoord 𝕜 (F := F₀) (V := B) (π F V) σ x)
          (TotalSpace.mk' F x a) v = 0 := by
    intro v hv
    have hv' : mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) (TotalSpace.mk' F x a) v = 0 := by
      rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    have h₀ : (trivializationAt F₀ B x).symmL 𝕜 x
        (mvfderiv (I.prod 𝓘(𝕜, F)) (sectionCoord 𝕜 (F := F₀) (V := B) (π F V) σ x)
          (TotalSpace.mk' F x a) v) = 0 :=
      (cov.alongMap_apply_of_mfderiv_eq_zero (π F V) σ hv').symm.trans (h a v hv)
    have h₁ := congrArg ((trivializationAt F₀ B x).continuousLinearMapAt 𝕜 x) h₀
    rwa [(trivializationAt F₀ B x).continuousLinearMapAt_symmL hx, map_zero] at h₁
  have key := apply_mk_eq_apply_zeroSection_of_mvfderiv_eq_zero (IB := I) hc hd b
  -- The coordinate reading over `x` determines `σ` there.
  exact ((symmL_sectionCoord (𝕜 := 𝕜) (F := F₀) (π F V) σ x (TotalSpace.mk' F x b) hx).symm.trans
    (congrArg ((trivializationAt F₀ B x).symmL 𝕜 x) key)).trans
      (symmL_sectionCoord (𝕜 := 𝕜) (F := F₀) (π F V) σ x (TotalSpace.mk' F x 0) hx)

/-- **Vertically parallel sections are pullbacks.** A differentiable section `σ` of `B` along the
projection of a vector bundle has vanishing covariant derivative on all vertical vectors exactly
when it is the pullback of a section of `B`. In particular the condition does not depend on the
covariant derivative. -/
theorem forall_alongMap_proj_eq_zero_iff
    (hσ : MDifferentiable (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F₀))
      (fun z : TotalSpace F V ↦ TotalSpace.mk' F₀ z.proj (σ z))) :
    (∀ z, ∀ v ∈ (mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) z).ker,
        cov.alongMap (I.prod 𝓘(𝕜, F)) (π F V) σ z v = 0) ↔
      ∃ s : ∀ x, B x, σ = fun z : TotalSpace F V ↦ s z.proj := by
  constructor
  · intro h
    refine ⟨fun x ↦ σ (TotalSpace.mk' F x 0), funext ?_⟩
    rintro ⟨x, b⟩
    exact cov.apply_mk_eq_apply_mk_zero_of_alongMap_proj_eq_zero
      (fun a ↦ hσ (TotalSpace.mk' F x a)) (fun a ↦ h (TotalSpace.mk' F x a)) b
  · rintro ⟨s, rfl⟩ z v hv
    have hv' : mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) z v = 0 := by
      rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    -- `s` is the restriction of its pullback to the zero section, hence differentiable.
    have hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F₀))
        (fun x ↦ TotalSpace.mk' F₀ x (s x)) z.proj :=
      (hσ (zeroSection F V z.proj)).comp z.proj
        ((Bundle.contMDiff_zeroSection (n := 1) 𝕜 V).mdifferentiableAt one_ne_zero)
    refine (DFunLike.congr_fun (cov.alongMap_pullback (J := I.prod 𝓘(𝕜, F)) (π F V)
      (mdifferentiableAt_proj V) hs) v).trans ?_
    rw [ContinuousLinearMap.comp_apply, hv', map_zero]

/-- **Vertically parallel `Cⁿ` sections are pullbacks of `Cⁿ` sections.** For `n ≠ 0`, a `Cⁿ`
section `σ` of `B` along the projection of a vector bundle has vanishing covariant derivative on
all vertical vectors exactly when it is the pullback of a `Cⁿ` section of `B`. -/
theorem forall_alongMap_proj_eq_zero_iff_exists_contMDiff {n : ℕ∞ω} (hn : n ≠ 0)
    (hσ : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F₀)) n
      (fun z : TotalSpace F V ↦ TotalSpace.mk' F₀ z.proj (σ z))) :
    (∀ z, ∀ v ∈ (mfderiv (I.prod 𝓘(𝕜, F)) I (π F V) z).ker,
        cov.alongMap (I.prod 𝓘(𝕜, F)) (π F V) σ z v = 0) ↔
      ∃ s : ∀ x, B x, ContMDiff I (I.prod 𝓘(𝕜, F₀)) n (fun x ↦ TotalSpace.mk' F₀ x (s x)) ∧
        σ = fun z : TotalSpace F V ↦ s z.proj := by
  rw [cov.forall_alongMap_proj_eq_zero_iff (hσ.mdifferentiable hn)]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, hσ.comp (Bundle.contMDiff_zeroSection 𝕜 V), rfl⟩
  · rintro ⟨s, -, h⟩
    exact ⟨s, h⟩

end Projection

end CovariantDerivative
