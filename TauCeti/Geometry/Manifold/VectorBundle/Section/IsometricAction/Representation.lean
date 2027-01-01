/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Section.IsometricAction

/-!
# The representation of a Lie group on the smooth sections of an equivariant bundle

Let a Lie group `G` act smoothly on a manifold `M`, and smoothly by linear isometries
`Φ g y : E (g⁻¹ • y) → E y` of the fibres on a vector bundle `E → M`
(`TauCeti.IsometricBundleAction.IsContMDiff`). Then `G` acts linearly on the sections of `E` by

`(g · s)(y) = Φ g y (s (g⁻¹ • y))`.

This file bundles this action as a representation of `G` on the `C^n` sections
(`TauCeti.IsometricBundleAction.IsContMDiff.sectionRepresentation`), and proves the two properties
by which it extends to a strongly continuous representation on spaces of sections of finite
regularity, such as the Sobolev spaces of `E`: it covers the diffeomorphisms `y ↦ g⁻¹ • y` of `M`,
and the section `g · s` depends smoothly on `g`.

## Main definitions

* `TauCeti.IsometricBundleAction.IsContMDiff.sectionRepresentation`: the representation of `G` on
  the `C^n` sections of `E`.

## Main results

* `TauCeti.IsometricBundleAction.IsContMDiff.sectionRepresentation_smul`: for a complex bundle,
  `g · (f s) = (f ∘ g⁻¹) (g · s)` for complex-valued functions `f`.
* `TauCeti.IsometricBundleAction.IsContMDiff.contMDiff_sectionRepresentation_apply`:
  `(g, y) ↦ (g · s)(y)` is `C^n`.
* `TauCeti.IsometricBundleAction.IsContMDiff.contMDiff_totalSpaceMk_representation_apply`: the
  same for any representation given by the formula `(g · s)(y) = Φ g y (s (g⁻¹ • y))`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §5
  (the action of `G` on the sections of a `G`-vector bundle).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.IsometricBundleAction.IsContMDiff

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction G M] {n : ℕ∞ω} [LieGroup IG n G] [ContMDiffSMul IG I n G M]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [VectorBundle ℝ F E]
  {Φ : IsometricBundleAction 𝕜 F E G}

/-- **The representation on smooth sections.** For a `C^n` action `Φ` of a Lie group `G` on a vector
bundle `E` by linear isometries of the fibres, `g` moves a `C^n` section `s` of `E` to the section
`y ↦ Φ g y (s (g⁻¹ • y))`. This is a representation of `G` on the `C^n` sections. -/
def sectionRepresentation (h : Φ.IsContMDiff IG I n) : Representation 𝕜 G Cₛ^n⟮I; F, E⟯ where
  toFun g :=
    { toFun s := ⟨fun y ↦ Φ g y (s (g⁻¹ • y)),
        (h.contMDiff_apply_section (contMDiff_inv_smul IG I n) s.contMDiff).comp
          (contMDiff_const.prodMk contMDiff_id)⟩
      map_add' s t := ContMDiffSection.ext fun y ↦ by simp
      map_smul' c s := ContMDiffSection.ext fun y ↦ by simp }
  map_one' := LinearMap.ext fun s ↦ ContMDiffSection.ext fun y ↦ Φ.map_one s y
  map_mul' g h := LinearMap.ext fun s ↦ ContMDiffSection.ext fun y ↦ Φ.map_mul g h s y

@[simp]
theorem sectionRepresentation_apply_apply (h : Φ.IsContMDiff IG I n) (g : G) (s : Cₛ^n⟮I; F, E⟯)
    (y : M) : h.sectionRepresentation g s y = Φ g y (s (g⁻¹ • y)) :=
  (rfl)

/-- The moved section `g · s` depends smoothly on the group element, jointly with the point. -/
theorem contMDiff_sectionRepresentation_apply (h : Φ.IsContMDiff IG I n) (s : Cₛ^n⟮I; F, E⟯) :
    ContMDiff (IG.prod I) (I.prod 𝓘(ℝ, F)) n
      fun z : G × M ↦ TotalSpace.mk' F z.2 (h.sectionRepresentation z.1 s z.2) :=
  h.contMDiff_apply_section (contMDiff_inv_smul IG I n) s.contMDiff

/-- Any representation on smooth sections given by a smooth isometric action through the formula
`(g · s)(y) = Φ g y (s (g⁻¹ • y))` is jointly smooth in the group element and the point. -/
theorem contMDiff_totalSpaceMk_representation_apply (h : Φ.IsContMDiff IG I n)
    {σ : Representation 𝕜 G Cₛ^n⟮I; F, E⟯} (hσ : ∀ g s y, σ g s y = Φ g y (s (g⁻¹ • y)))
    (s : Cₛ^n⟮I; F, E⟯) :
    ContMDiff (IG.prod I) (I.prod 𝓘(ℝ, F)) n
      fun z : G × M ↦ TotalSpace.mk' F z.2 (σ z.1 s z.2) := by
  simp only [hσ]
  exact h.contMDiff_apply_section (contMDiff_inv_smul IG I n) s.contMDiff

/-- A linear map between the smooth sections of two equivariant bundles intertwines the
representations of `G` exactly when it maps every moved section to the moved image. -/
theorem isIntertwiningMap_sectionRepresentation_iff {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
    {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
    [∀ x, NormedSpace 𝕜 (E' x)] [∀ x, Module ℝ (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
    [VectorBundle ℝ F' E']
    {Ψ : IsometricBundleAction 𝕜 F' E' G} (hΦ : Φ.IsContMDiff IG I n) (hΨ : Ψ.IsContMDiff IG I n)
    {P : Cₛ^n⟮I; F, E⟯ →ₗ[𝕜] Cₛ^n⟮I; F', E'⟯} :
    hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation P ↔
      ∀ (g : G) (u v : Cₛ^n⟮I; F, E⟯), (∀ y, v y = Φ g y (u (g⁻¹ • y))) →
        ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)) := by
  refine ⟨fun h g u v huv y ↦ ?_, fun h ↦ ⟨fun g u ↦ ContMDiffSection.ext fun y ↦ ?_⟩⟩
  · have hv : v = hΦ.sectionRepresentation g u := ContMDiffSection.ext huv
    rw [hv, h.isIntertwining, sectionRepresentation_apply_apply]
  · exact h g u _ (fun _ ↦ hΦ.sectionRepresentation_apply_apply g u _) y

end RCLike

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [∀ x, Module ℝ (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  [VectorBundle ℝ V E]
  {Φ : IsometricBundleAction ℂ V E G}

/-- **The representation on smooth sections covers the action on the base**:
`g · (f s) = (f ∘ g⁻¹) (g · s)` for a complex-valued `C^n` function `f` on `M`. -/
theorem sectionRepresentation_smul (h : Φ.IsContMDiff IG I n) (g : G)
    (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^n⟮I; V, E⟯) :
    haveI : ContMDiffConstSMul I n G M := ContMDiffSMul.contMDiffConstSMul IG
    h.sectionRepresentation g (f • s) =
      (Diffeomorph.constSmul I n g⁻¹ : M ≃ₘ^n⟮I, I⟯ M).compRightComplexAlgEquiv f •
        h.sectionRepresentation g s :=
  haveI : ContMDiffConstSMul I n G M := ContMDiffSMul.contMDiffConstSMul IG
  Φ.map_smul_eq_compRightComplexAlgEquiv_smul (h := g) (fun _ ↦ rfl)
    (h.sectionRepresentation_apply_apply g) f s

end Complex

end TauCeti.IsometricBundleAction.IsContMDiff
