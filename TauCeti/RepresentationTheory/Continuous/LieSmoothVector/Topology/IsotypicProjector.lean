/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.LocallyConvex.IsotypicProjector.Basic
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.JointContinuity
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Basic

/-!
# Isotypic projectors on the smooth vectors

Let `π` be a strongly continuous representation of a compact real Lie group `G` on a Banach space
`V` over `ℝ` or `ℂ`, and `X` a family spanning the Lie algebra. The smooth vectors
`LieSmoothSpace I π X`, with the topology of the word seminorms, are a complete Hausdorff locally
convex space on which `G` acts jointly continuously, so the locally convex isotypic projectors
`e_σ = ∫ g, dim(σ) conj(χ_σ g) • π g` of `ContRepresentation.locallyConvexIsotypicProjector` are
defined on them, with idempotence, orthogonality and the decomposition of the `G`-finite vectors
proved there. The inclusion into `V` is a continuous intertwiner and so commutes with integrated
operators: every integrated operator `π(f)`, `f : C(G, 𝕜)`, of `V` maps smooth vectors to smooth
vectors and restricts to the integrated operator of the smooth vectors. In particular the isotypic
projector of `V` restricts to a continuous self-intertwiner for the smooth topology, idempotent
(a projector) when `σ` is irreducible over an algebraically closed field.

The compact Lie group is assumed to carry `[IsTopologicalGroup G]`, which every Lie group satisfies
(`topologicalGroup_of_lieGroup`), and a Borel measurable structure, for Haar measure.

## Main definitions

* `ContRepresentation.LieSmoothSpace.isotypicProjector π X hπ hX σ hσ`: the isotypic projector
  `e_σ` on `LieSmoothSpace I π X`, a continuous self-intertwiner.

## Main results

* `ContRepresentation.LieSmoothSpace.toSmooth_locallyConvexIntegratedOperator_apply`: the
  integrated operator `π(f)` of the smooth vectors is the restriction of that of `V`.
* `ContRepresentation.LieSmoothSpace.isLieSmoothVector_locallyConvexIntegratedOperator_apply`:
  every integrated operator `π(f)` of `V` maps smooth vectors to smooth vectors.
* `ContRepresentation.LieSmoothSpace.isotypicProjector_def`: the isotypic projector on the smooth
  vectors is the locally convex isotypic projector of `contRepresentation I π X hX`.
* `ContRepresentation.LieSmoothSpace.toSmooth_isotypicProjector_apply`: the underlying vector of
  `e_σ v` on the smooth vectors is the isotypic projection of `V` applied to `v`.
* `ContRepresentation.LieSmoothSpace.isLieSmoothVector_locallyConvexIsotypicProjector_apply`: the
  isotypic projector of `V` maps smooth vectors to smooth vectors.
* `ContRepresentation.LieSmoothSpace.isotypicProjector_idempotent`: the isotypic projector on the
  smooth vectors is idempotent for irreducible `σ` over an algebraically closed field.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §§2.1–2.5.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι] {X : ι → LeftInvariantDerivation I G}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

namespace LieSmoothSpace

/-- **Integrated operators restrict to the smooth vectors.** The underlying vector in `V` of the
integrated operator `π(f)` of the smooth vectors applied to `v` is `π(f) v` in `V`. -/
@[simp]
theorem toSmooth_locallyConvexIntegratedOperator_apply (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (f : C(G, 𝕜)) (v : LieSmoothSpace I π X) :
    haveI := completeSpace (π := π) hX
    ((locallyConvexIntegratedOperator (contRepresentation I π X hX)
        (continuous_contRepresentation hπ hX) f v).toSmooth : V) =
      locallyConvexIntegratedOperator π (continuous_apply_prod hπ) f v.toSmooth := by
  have := completeSpace (π := π) hX
  rw [← inclusion_apply, ← inclusion_apply]
  exact apply_locallyConvexIntegratedOperator_apply π (continuous_apply_prod hπ) _
    (continuous_contRepresentation hπ hX) (inclusion I π X) (fun g w ↦ by simp) f v

/-- **Integrated operators preserve smooth vectors**: `π(f) v` is smooth for smooth `v` and
`f : C(G, 𝕜)`. -/
theorem isLieSmoothVector_locallyConvexIntegratedOperator_apply
    (hπ : ∀ v, Continuous fun g ↦ π g v) (f : C(G, 𝕜)) {v : V} (hv : IsLieSmoothVector I π v) :
    IsLieSmoothVector I π (locallyConvexIntegratedOperator π (continuous_apply_prod hπ) f v) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have := completeSpace (π := π) b.span_eq
  let w : LieSmoothSpace I π b := ofSmooth ⟨v, (mem_lieSmoothVectors I π).2 hv⟩
  have h := (mem_lieSmoothVectors I π).1
    (locallyConvexIntegratedOperator _ (continuous_contRepresentation hπ b.span_eq) f
      w).toSmooth.property
  rwa [toSmooth_locallyConvexIntegratedOperator_apply] at h

variable (π X) in
/-- The **isotypic projector on the smooth vectors**: for a strongly continuous representation `π`
of a compact Lie group on a Banach space, a family `X` spanning the Lie algebra and a
finite-dimensional continuous representation `σ`, the isotypic projector
`e_σ = ∫ g, dim(σ) conj(χ_σ g) • π g` of the Fréchet representation `LieSmoothSpace I π X`, a
continuous self-intertwiner. It is the restriction of the isotypic projector of `V`
(`toSmooth_isotypicProjector_apply`), and is idempotent for irreducible `σ` over an algebraically
closed field (`isotypicProjector_idempotent`). -/
def isotypicProjector (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ) :
    ContIntertwiningMap (contRepresentation I π X hX) (contRepresentation I π X hX) :=
  have := completeSpace (π := π) hX
  locallyConvexIsotypicProjector _ (continuous_contRepresentation hπ hX) σ hσ

/-- The isotypic projector on the smooth vectors is the locally convex isotypic projector of the
representation `contRepresentation I π X hX`. -/
theorem isotypicProjector_def (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ) :
    isotypicProjector π X hπ hX σ hσ =
      haveI := completeSpace (π := π) hX
      locallyConvexIsotypicProjector _ (continuous_contRepresentation hπ hX) σ hσ :=
  (rfl)

/-- **The isotypic projector of `V` restricts to the smooth vectors.** The underlying vector in `V`
of the isotypic projection of a smooth vector `v` is the isotypic projection `e_σ v` in `V`. -/
@[simp]
theorem toSmooth_isotypicProjector_apply (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ)
    (v : LieSmoothSpace I π X) :
    ((isotypicProjector π X hπ hX σ hσ v).toSmooth : V) =
      locallyConvexIsotypicProjector π (continuous_apply_prod hπ) σ hσ v.toSmooth := by
  have := completeSpace (π := π) hX
  rw [isotypicProjector_def, locallyConvexIsotypicProjector_apply,
    locallyConvexIsotypicProjector_apply]
  exact toSmooth_locallyConvexIntegratedOperator_apply hπ hX _ v

/-- **The isotypic projector of `V` preserves smooth vectors**: `e_σ v` is smooth for smooth
`v`. -/
theorem isLieSmoothVector_locallyConvexIsotypicProjector_apply
    (hπ : ∀ v, Continuous fun g ↦ π g v) (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ)
    {v : V} (hv : IsLieSmoothVector I π v) :
    IsLieSmoothVector I π (locallyConvexIsotypicProjector π (continuous_apply_prod hπ) σ hσ v) := by
  rw [locallyConvexIsotypicProjector_apply]
  exact isLieSmoothVector_locallyConvexIntegratedOperator_apply hπ _ hv

/-- **The isotypic projector on the smooth vectors is idempotent** for an irreducible `σ` over an
algebraically closed field. -/
@[simp]
theorem isotypicProjector_idempotent [IsAlgClosed 𝕜] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ)
    (hirr : Representation.IsIrreducible σ.toRepresentation) :
    (isotypicProjector π X hπ hX σ hσ).comp (isotypicProjector π X hπ hX σ hσ) =
      isotypicProjector π X hπ hX σ hσ := by
  have := completeSpace (π := π) hX
  exact locallyConvexIsotypicProjector_idempotent _ _ σ hσ hirr

/-- Pointwise idempotence of the isotypic projector on the smooth vectors: `e_σ (e_σ v) = e_σ v`
for an irreducible `σ` over an algebraically closed field. -/
@[simp]
theorem isotypicProjector_apply_apply [IsAlgClosed 𝕜] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (σ : ContRepresentation 𝕜 G W) (hσ : Continuous σ)
    (hirr : Representation.IsIrreducible σ.toRepresentation) (v : LieSmoothSpace I π X) :
    isotypicProjector π X hπ hX σ hσ (isotypicProjector π X hπ hX σ hσ v) =
      isotypicProjector π X hπ hX σ hσ v := by
  rw [← ContIntertwiningMap.comp_apply, isotypicProjector_idempotent hπ hX σ hσ hirr]

end LieSmoothSpace

end ContRepresentation
