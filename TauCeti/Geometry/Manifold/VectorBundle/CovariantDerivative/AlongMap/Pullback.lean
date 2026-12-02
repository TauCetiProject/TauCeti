/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
/-!
# The pullback of a covariant derivative

For a continuous map `f : N → M` and a covariant derivative `cov` on a vector bundle `B` over
`M`, a section of the pullback bundle `f *ᵖ B` is a section of `B` along `f`, and covariant
differentiation along `f` (`CovariantDerivative.alongMap`) is a covariant derivative on
`f *ᵖ B`: `CovariantDerivative.pullback cov f`. For an isometric immersion `f` of Riemannian
manifolds and the Levi-Civita connection of the target, this is the pullback ambient connection
on `f *ᵖ TM` from which the second fundamental form, the shape operator and the normal
connection are obtained.

The differentiability hypotheses of a covariant derivative concern the total-space section
`T% σ` of the pullback bundle. In the preferred trivialization of the pullback bundle, which is the
pullback of the preferred trivialization of `B` at `f x`, its coordinate reading agrees near `x`
with the coordinate reading `sectionCoord` used by `alongMap`
(`TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback`). Hence the
additivity and Leibniz laws of `alongMap` give those of the pullback. Over the reals, the pullback
of a smooth connection along a smooth map is smooth
(`CovariantDerivative.contMDiffCovariantDerivative_pullback`), since covariant differentiation
along a map loses one derivative of the section and of the map
(`CovariantDerivative.contMDiffAt_alongMap_apply`).

## Main declarations

* `CovariantDerivative.pullback`: the pullback of a covariant derivative along a continuous map.
* `CovariantDerivative.pullback_apply`: it is covariant differentiation along the map.
* `CovariantDerivative.pullback_apply_comp`: on a pulled-back section it is the ambient covariant
  derivative composed with the differential of the map.
* `CovariantDerivative.contMDiffCovariantDerivative_pullback`: the pullback of a smooth connection
  along a smooth map is smooth.

## References

* C. Bär, [*Differential Geometry*, Section 2.4, Proposition 2.4.4]
  (https://www.math.uni-potsdam.de/fileadmin/user_upload/Prof-Geometrie/Dokumente/Lehre/Lehrmaterialien/DiffGeo.pdf):
  covariant differentiation of vector fields along maps.
-/

public section
open Bundle
open scoped Manifold Topology
noncomputable section
namespace CovariantDerivative
open TauCeti.Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N]

variable (cov : CovariantDerivative I F₀ B) (f : C(N, M))

/-- The pullback of a covariant derivative `cov` on `B` along a continuous map `f`: the covariant
derivative on the pullback bundle `f *ᵖ B` given by covariant differentiation along `f`. -/
def pullback : CovariantDerivative J F₀ ((f : N → M) *ᵖ B) where
  toFun σ x := cov.alongMap J f σ x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ ↦ cov.alongMap_add f _ _
        (mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f hσ)
        (mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f hσ')
      leibniz := fun hσ hg _ ↦ cov.alongMap_smul f _ _ hg
        (mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f hσ) }

/-- The pullback of a covariant derivative is covariant differentiation along the map. -/
@[simp]
theorem pullback_apply (σ : ∀ x, ((f : N → M) *ᵖ B) x) (x : N) :
    cov.pullback (J := J) f σ x = cov.alongMap J f σ x :=
  (rfl)

/-- For a map differentiable at `x` and a section of `B` differentiable into the total space at
`f x`, the pullback covariant derivative of the pulled-back section is the covariant derivative of
the section composed with the differential of the map. -/
theorem pullback_apply_comp {X : ∀ y, B y} {x : N} (hf : MDifferentiableAt J I f x)
    (hX : MDifferentiableAt I (I.prod 𝓘(𝕜, F₀)) (T% X) (f x)) :
    cov.pullback (J := J) f (fun y ↦ X (f y)) x = (cov X (f x)).comp (mfderiv J I f x) :=
  cov.alongMap_pullback f hf hX

/-! ### Smoothness -/

section Smooth

open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] [ContMDiffVectorBundle ∞ F₀ B I]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- **The pullback of a smooth connection along a smooth map is smooth**: it sends smooth sections
of `f *ᵖ B` to smooth sections of `Hom(TN, f *ᵖ B)`. -/
theorem contMDiffCovariantDerivative_pullback (cov : CovariantDerivative I F₀ B)
    [ContMDiffCovariantDerivative cov ∞] {f : C(N, M)} (hf : ContMDiff J I ∞ f) :
    ContMDiffCovariantDerivative (cov.pullback (J := J) f) ∞ := by
  have := Bundle.Pullback.contMDiffVectorBundle (F := F₀) (E := B) (IB' := J) hf
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun X hX x ↦ ?_
  -- Read the sections of `f *ᵖ B` as sections of `B` along `f`. The two `simpa` steps below only
  -- rewrite the smoothness index `∞ + 1` as `∞`.
  have hσ' : ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) ∞
      (fun y ↦ TotalSpace.mk' F₀ (E := B) (f y) (σ y)) x :=
    ((Bundle.Pullback.contMDiffAt_iff f (hf x)).1
      (by simpa only [ENat.coe_top_add_one] using hσ x)).2
  refine (Bundle.Pullback.contMDiffAt_iff f (hf x)).2 ⟨contMDiffAt_id, ?_⟩
  exact cov.contMDiffAt_alongMap_apply (n := ∞) (by simpa only [ENat.coe_top_add_one] using hσ')
    (hX x)

end Smooth

end CovariantDerivative
