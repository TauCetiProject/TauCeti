/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LinearNormalForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.Module
public import TauCeti.Geometry.Lie.Adjoint.Representation.Subrepresentation
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.LinearAlgebra.Projection
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# The local normal form of a Hamiltonian action with the symplectic slice

Let a Lie group `G` act smoothly and properly on a finite-dimensional Hausdorff symplectic
manifold `(M, σ)`, preserving `σ`, with coadjoint-equivariant moment map `μ : M → 𝔤*`, and let
`p ∈ M` have stabilizer `H = G_p`, compact by properness (`ProperSMul.isCompact_stabilizer`), and
moment value `ν = μ(p)`. A compact Lie group acts properly on every Hausdorff manifold
(`TauCeti.properSMul_of_compactSpace`), so compact groups are included. The
Marle–Guillemin–Sternberg normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`) identifies
an invariant neighbourhood of the orbit `G • p` with an invariant open subset of the local model

`Y = G ×_H (𝔪* × V)`,

intertwining the forms and the moment maps, but it takes the model data as hypotheses: a symplectic
representation `V` of `H`, projections `P : 𝔤 → 𝔪` and `R : 𝔤 → Lie(H)`, and a linear normal form
`(𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` of `σ_p`. This file constructs these data from the action itself, so
that the normal form holds with the actual stabilizer, the actual symplectic slice and any invariant
splitting of `𝔤` (`exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`,
in the namespace `TauCeti.CotangentBundle`):

* `V` is the symplectic slice `W^σ ⧸ (W ∩ W^σ)` at `p`, `W = 𝔤 • p`, as a smooth symplectic
  representation of `H` (`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule`);
* `𝔪` and `𝔮` are any `Ad(H)`-invariant complements with `𝔤_p ⊕ 𝔪 = 𝔤_ν` and `𝔤_ν ⊕ 𝔮 = 𝔤`, which
  exist since `H` is compact
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_subrepresentation_complements`). The complement
  `𝔪` is read in the model space `E = 𝔤`, where it is a normed space
  (`TauCeti.Lie.modelSubmodule`, identified with `𝔪` by `TauCeti.Lie.modelSubmoduleEquiv`), and
  `H` acts smoothly on its continuous dual by `k • a = a ∘ Ad_{k⁻¹}`
  (`TauCeti.Lie.strongDualCoadjointAction`, `TauCeti.Lie.contMDiffSMul_strongDualCoadjointAction`);
* `P` is the projection onto `𝔪` along `𝔤_p ⊕ 𝔮`
  (`TauCeti.CotangentBundle.sliceComplementProjection`), and `R` is the projection onto `𝔤_p`
  along `𝔪 ⊕ 𝔮` read in the Lie algebra of `H` through the injective differential
  `ι : Lie(H) → 𝔤` of the inclusion, whose image is `𝔤_p`
  (`TauCeti.CotangentBundle.sliceIsotropyProjection`). Both are `H`-equivariant, since the
  summands are invariant (`Submodule.projection_map_apply_of_mem`);
* the linear normal form is the `H`-equivariant one of
  `exists_equivariant_isSymplectomorphism_cotangent_prod_kirillov_prod_symplecticSlice`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

The smooth structure on `H` is any one for which `H` acts smoothly on `G` and the inclusion has
injective differential with image `𝔤_p`. The closed-subgroup theorem provides one
(`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`), with those two properties
(`TauCeti.Lie.EmbeddedLieSubgroupData.injective_groupLieAlgebraMap_subtype`,
`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`).

## Main definitions

* `TauCeti.CotangentBundle.sliceComplementProjection`,
  `TauCeti.CotangentBundle.sliceIsotropyProjection`: the projections `P` and `R`.
* `TauCeti.CotangentBundle.SymplecticSliceFiber`: the fibre `𝔪* × V` of the local model.

## Main results

* `exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`, in the namespace
  `TauCeti.CotangentBundle`: **the local normal form of a proper Hamiltonian action** with the
  symplectic slice: a `G`-equivariant diffeomorphism `Φ` from an invariant
  neighbourhood of `p` onto an open subset of `G ×_H (𝔪* × V)`, with `Φ p = [1, 0, 0]`,
  `Φ^* Ω = σ` and `μ_Y ∘ Φ = μ`.
* `TauCeti.CotangentBundle.localModelMap_smul_symplecticSlice`: the fibre moment map
  `μ(p) + a ∘ P + μ_V(v) ∘ R` of the model is equivariant.
* `TauCeti.CotangentBundle.exists_linearEquiv_symplecticSlice`: the equivariant linear normal form
  `(𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` in the coordinates of the local model: the linear data which the
  normal form and its applications take as hypotheses.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the local model, its splitting and its moment map).
-/

public section

noncomputable section

open Function Set MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The projections of the Lie algebra along the invariant splitting -/

namespace CotangentBundle

open Lie (modelSubmodule modelSubmoduleEquiv coe_modelSubmoduleEquiv_apply
  coe_modelSubmoduleEquiv_symm_apply adjointModelSubmodule)
open SmoothTwoForm.IsNondegenerate (SymplecticSliceModule)

section Splitting

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [hGM : ContMDiffSMul I IM ∞ G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)} {p : M}
  {𝔪 𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}

/-- The moment value `μ(p)` of a coadjoint-equivariant moment map, read as a continuous linear
form on the model space, is fixed by the coadjoint action of the stabilizer of `p`. -/
private theorem toContinuousLinearMap_comp_adjointContinuousLinearMap
    {σ : SmoothTwoForm IM M} (hμ : σ.IsEquivariantMomentMap μ) (k : stabilizer G p) :
    (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ).comp
        (Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹) =
      LinearMap.toContinuousLinearMap (μ p) := by
  ext ξ
  have h := congrArg (fun ν : Dual ℝ (GroupLieAlgebra I G) ↦ ν ξ) (hμ.apply_smul k p)
  simp only [MulAction.mem_stabilizer_iff.1 k.property, Lie.coadjointRepresentation_apply] at h
  -- Read through `toContinuousLinearMap`, both sides are values of `μ p`.
  exact h.symm

variable (h𝔪 : Disjoint ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule
    𝔪.toSubmodule)
  (h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔪.toSubmodule =
    (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule)
  (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule)
include h𝔪 h𝔪' h𝔮

/-- The splitting `𝔤 = (𝔤_p ⊕ 𝔪) ⊕ 𝔮` gives `𝔤 = 𝔪 ⊕ (𝔤_p ⊕ 𝔮)`. -/
theorem isCompl_complement_isotropy_sup :
    IsCompl 𝔪.toSubmodule
      (((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔮.toSubmodule) := by
  rw [← h𝔪', sup_comm] at h𝔮
  exact h𝔪.symm.isCompl_sup_right_of_isCompl_sup_left h𝔮

/-- The splitting `𝔤 = (𝔤_p ⊕ 𝔪) ⊕ 𝔮` gives `𝔤 = 𝔤_p ⊕ (𝔪 ⊕ 𝔮)`. -/
theorem isCompl_isotropy_sup :
    IsCompl ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule
      (𝔪.toSubmodule ⊔ 𝔮.toSubmodule) := by
  rw [← h𝔪'] at h𝔮
  exact h𝔪.isCompl_sup_right_of_isCompl_sup_left h𝔮

/-- The **projection `P : 𝔤 → 𝔪`** of the Lie algebra onto `𝔪` along `𝔤_p ⊕ 𝔮`, with values in
the normed space `𝔪`. -/
def sliceComplementProjection : E →L[ℝ] modelSubmodule (I := I) 𝔪.toSubmodule :=
  LinearMap.toContinuousLinearMap ((modelSubmoduleEquiv 𝔪.toSubmodule).symm.toLinearMap ∘ₗ
    -- `show` reads the Lie algebra `GroupLieAlgebra I G` as its model space `E`.
    (show E →ₗ[ℝ] 𝔪.toSubmodule from
      (𝔪.toSubmodule.projectionOnto _ (isCompl_complement_isotropy_sup h𝔪 h𝔪' h𝔮) :
        GroupLieAlgebra I G →ₗ[ℝ] 𝔪.toSubmodule)))

/-- `P` is the projection onto `𝔪` along `𝔤_p ⊕ 𝔮`. -/
theorem coe_sliceComplementProjection_apply (ξ : GroupLieAlgebra I G) :
    (sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ : E) =
      𝔪.toSubmodule.projection _ (isCompl_complement_isotropy_sup h𝔪 h𝔪' h𝔮) ξ := by
  rw [sliceComplementProjection, LinearMap.coe_toContinuousLinearMap', Submodule.projection_apply]
  -- `(e.symm ∘ₗ π) ξ` is `e.symm (π ξ)`, read on the Lie algebra, the model space `E`.
  exact coe_modelSubmoduleEquiv_symm_apply _ _

/-- `P` is the identity on `𝔪`. -/
theorem sliceComplementProjection_apply_of_mem {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ 𝔪.toSubmodule) :
    (sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ : E) = ξ := by
  rw [coe_sliceComplementProjection_apply, Submodule.projection_apply_of_mem_left _ hξ]

/-- `P` vanishes on `𝔤_p ⊕ 𝔮`. -/
theorem sliceComplementProjection_apply_eq_zero {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
      𝔮.toSubmodule) :
    sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ = 0 := by
  -- The zeros of `𝔪` in the Lie algebra and in its model space `E` are not syntactically equal, so
  -- `← map_zero` writes the latter as the image of the former under `modelSubmoduleEquiv`.
  rw [← Subtype.coe_inj, coe_sliceComplementProjection_apply,
    Submodule.projection_apply_of_mem_right _ hξ,
    ← map_zero (modelSubmoduleEquiv 𝔪.toSubmodule).symm, coe_modelSubmoduleEquiv_symm_apply,
    ZeroMemClass.coe_zero]

/-- `P` vanishes exactly on `𝔤_p ⊕ 𝔮`. -/
theorem sliceComplementProjection_apply_eq_zero_iff {ξ : GroupLieAlgebra I G} :
    sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ = 0 ↔
      ξ ∈ ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔮.toSubmodule := by
  refine ⟨fun h ↦ (Submodule.projection_apply_eq_zero_iff
    (isCompl_complement_isotropy_sup h𝔪 h𝔪' h𝔮)).1 ?_,
    sliceComplementProjection_apply_eq_zero h𝔪 h𝔪' h𝔮⟩
  -- The zero of `𝔪` in the model space `E` is the zero of `𝔪` in the Lie algebra.
  exact (coe_sliceComplementProjection_apply h𝔪 h𝔪' h𝔮 ξ).symm.trans (congrArg Subtype.val h)

/-- `P` vanishes on `𝔮`. -/
theorem sliceComplementProjection_apply_eq_zero_of_mem {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ 𝔮.toSubmodule) : sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ = 0 :=
  sliceComplementProjection_apply_eq_zero h𝔪 h𝔪' h𝔮 (Submodule.mem_sup_right hξ)

/-- `P` is the identity on `𝔪`, read in the model space: `P` sends the vector `m` of
`modelSubmodule 𝔪` to itself. -/
theorem sliceComplementProjection_modelSubmoduleEquiv
    (m : modelSubmodule (I := I) 𝔪.toSubmodule) :
    sliceComplementProjection h𝔪 h𝔪' h𝔮
      (modelSubmoduleEquiv 𝔪.toSubmodule m : GroupLieAlgebra I G) = m :=
  Subtype.ext ((sliceComplementProjection_apply_of_mem h𝔪 h𝔪' h𝔮
    (modelSubmoduleEquiv 𝔪.toSubmodule m).property).trans (coe_modelSubmoduleEquiv_apply _ m))

/-- A linear form on `𝔤` which vanishes on `𝔤_p` and on `𝔮` factors through the projection `P`:
`η (P ξ) = η ξ`. -/
theorem apply_modelSubmoduleEquiv_sliceComplementProjection {η : Dual ℝ (GroupLieAlgebra I G)}
    (hη : ∀ ξ ∈ (InfinitesimalAction.fundamental I G IM M).isotropy p, η ξ = 0)
    (hη𝔮 : ∀ ξ ∈ 𝔮.toSubmodule, η ξ = 0) (ξ : GroupLieAlgebra I G) :
    η (modelSubmoduleEquiv 𝔪.toSubmodule (sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ)) = η ξ := by
  have hmem : ξ - modelSubmoduleEquiv 𝔪.toSubmodule (sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ) ∈
      ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔮.toSubmodule :=
    (sliceComplementProjection_apply_eq_zero_iff h𝔪 h𝔪' h𝔮).1 <|
      -- The subtraction of `𝔤` is that of its model space `E`, on which `P` is defined; the two
      -- agree only definitionally, so `map_sub` is applied by `.trans` rather than by `rw`.
      (map_sub (sliceComplementProjection h𝔪 h𝔪' h𝔮) ξ _).trans <|
        sub_eq_zero.2 (sliceComplementProjection_modelSubmoduleEquiv h𝔪 h𝔪' h𝔮 _).symm
  have hle : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
      𝔮.toSubmodule ≤ LinearMap.ker η := sup_le hη hη𝔮
  exact (sub_eq_zero.1 ((map_sub η _ _).symm.trans (hle hmem))).symm

omit h𝔪 h𝔮 in
/-- `𝔪` lies in the coadjoint stabilizer of `μ(p)`: `μ(p) ⁅m, ζ⁆ = 0` for every vector `m` of
`modelSubmodule 𝔪`, read in `𝔤`. -/
theorem apply_lie_modelSubmoduleEquiv_eq_zero (m : modelSubmodule (I := I) 𝔪.toSubmodule)
    (ζ : GroupLieAlgebra I G) :
    μ p ⁅(modelSubmoduleEquiv 𝔪.toSubmodule m : GroupLieAlgebra I G), ζ⁆ = 0 := by
  have hm : (modelSubmoduleEquiv 𝔪.toSubmodule m : GroupLieAlgebra I G) ∈
      (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule := by
    rw [← h𝔪']
    exact Submodule.mem_sup_right (modelSubmoduleEquiv 𝔪.toSubmodule m).property
  exact (Module.Dual.kirillovForm_apply _ _ _).symm.trans
    ((μ p).kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_left
      ((LieSubalgebra.mem_toSubmodule _).1 hm) ζ)

/-- **`P` is equivariant** for the adjoint action of the stabilizer of `p`: the summands `𝔪` and
`𝔤_p ⊕ 𝔮` are invariant. -/
theorem sliceComplementProjection_adjointContinuousLinearMap (k : stabilizer G p)
    (ξ : GroupLieAlgebra I G) :
    sliceComplementProjection h𝔪 h𝔪' h𝔮 (Lie.adjointContinuousLinearMap (I := I) (k : G) ξ) =
      adjointModelSubmodule 𝔪 k (sliceComplementProjection h𝔪 h𝔪' h𝔮 ξ) := by
  have hc := isCompl_complement_isotropy_sup h𝔪 h𝔪' h𝔮
  rw [← Subtype.coe_inj, Lie.coe_adjointModelSubmodule_apply, coe_sliceComplementProjection_apply,
    coe_sliceComplementProjection_apply]
  refine Submodule.projection_map_apply_of_mem hc hc
    (Lie.adjointContinuousLinearMap (I := I) (k : G) : GroupLieAlgebra I G →+ _)
    (fun η hη ↦ Lie.adjointContinuousLinearMap_mem_toSubmodule k hη) (fun η hη ↦ ?_) ξ
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hη
  rw [map_add]
  exact Submodule.add_mem_sup
    (adjointContinuousLinearMap_mem_isotropy_of_mem_stabilizer k.property hy)
    (Lie.adjointContinuousLinearMap_mem_toSubmodule k hz)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (stabilizer G p)]
  (hι : Injective ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I))
  (hrange : LinearMap.range ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap =
    ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule)

/-- The **projection `R : 𝔤 → Lie(G_p)`** of the Lie algebra onto the Lie algebra of the stabilizer
`G_p` along `𝔪 ⊕ 𝔮`, for a smooth structure on `G_p` whose inclusion has injective differential
`ι : Lie(G_p) → 𝔤` with image the isotropy algebra `𝔤_p`. -/
def sliceIsotropyProjection : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p) :=
  -- `show` reads the Lie algebra `GroupLieAlgebra I G` as its model space `E`.
  LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p) from
    (LinearMap.linearProjOfIsCompl _ _ hι (hrange ▸ isCompl_isotropy_sup h𝔪 h𝔪' h𝔮) :
      GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)))

/-- `R` is a left inverse of `ι`. -/
@[simp]
theorem sliceIsotropyProjection_groupLieAlgebraMap (κ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)) :
    sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange
      ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ :=
  LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ κ

/-- `R` vanishes on `𝔪 ⊕ 𝔮`. -/
theorem sliceIsotropyProjection_apply_eq_zero {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ 𝔪.toSubmodule ⊔ 𝔮.toSubmodule) :
    sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange ξ = 0 :=
  LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ hξ

/-- `ι ∘ R` is the projection of the Lie algebra onto `𝔤_p`, the image of `ι`, along `𝔪 ⊕ 𝔮`. -/
theorem groupLieAlgebraMap_sliceIsotropyProjection (ξ : GroupLieAlgebra I G) :
    (stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
        (sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange ξ) =
      Submodule.projection
        (LinearMap.range ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
        _ (hrange ▸ isCompl_isotropy_sup h𝔪 h𝔪' h𝔮) ξ := by
  rw [sliceIsotropyProjection, LinearMap.coe_toContinuousLinearMap']
  exact LinearMap.apply_linearProjOfIsCompl _ hι _ ξ

include hrange in
/-- The splitting `𝔤 = 𝔤_p ⊕ (𝔪 ⊕ 𝔮)` in the form taken by the Marle–Guillemin–Sternberg normal
form: `𝔤_p` is the image of the differential `ι` of the inclusion of `G_p`, and `𝔪 ⊕ 𝔮` is the
range of `𝔪 × 𝔮 → 𝔤`, with `𝔪` read in the model space. -/
theorem isCompl_range_groupLieAlgebraMap_range_coprod :
    IsCompl (LinearMap.range ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range ((𝔪.toSubmodule.subtype ∘ₗ
        (modelSubmoduleEquiv 𝔪.toSubmodule).toLinearMap).coprod 𝔮.toSubmodule.subtype)) := by
  rw [hrange, LinearMap.range_coprod,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype,
    Submodule.range_subtype]
  exact isCompl_isotropy_sup h𝔪 h𝔪' h𝔮

include hrange in
/-- `P` vanishes on the Lie algebra of the stabilizer, whose image under `ι` is `𝔤_p`. -/
@[simp]
theorem sliceComplementProjection_groupLieAlgebraMap
    (κ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)) :
    sliceComplementProjection h𝔪 h𝔪' h𝔮
      ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0 :=
  sliceComplementProjection_apply_eq_zero h𝔪 h𝔪' h𝔮
    (Submodule.mem_sup_left (hrange ▸ LinearMap.mem_range_self _ κ))

/-- **`a ↦ a ∘ P` is equivariant** from the coadjoint action of the stabilizer on `𝔪*` to its
coadjoint action on `𝔤*`. -/
theorem smul_comp_sliceComplementProjection :
    letI := Lie.strongDualCoadjointAction 𝔪
    ∀ (k : stabilizer G p) (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)),
      (k • a).comp (sliceComplementProjection h𝔪 h𝔪' h𝔮) =
        (a.comp (sliceComplementProjection h𝔪 h𝔪' h𝔮)).comp
          (Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹) := by
  intro k a
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, Lie.strongDualCoadjointAction_smul_apply]
  exact congrArg a (sliceComplementProjection_adjointContinuousLinearMap h𝔪 h𝔪' h𝔮 k⁻¹ ξ).symm

variable [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G p)]

/-- **`R` is equivariant** for the adjoint actions of the stabilizer of `p` on `𝔤` and on its own
Lie algebra. -/
theorem sliceIsotropyProjection_adjointContinuousLinearMap (k : stabilizer G p)
    (ξ : GroupLieAlgebra I G) :
    sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange
        (Lie.adjointContinuousLinearMap (I := I) (k : G) ξ) =
      Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, F)) k
        (sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange ξ) := by
  have hc : IsCompl (LinearMap.range
      ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (𝔪.toSubmodule ⊔ 𝔮.toSubmodule) := hrange ▸ isCompl_isotropy_sup h𝔪 h𝔪' h𝔮
  -- Compare the images under the injective `ι`: `ι ∘ R` is the projection onto `𝔤_p` along
  -- `𝔪 ⊕ 𝔮`, which commutes with `Ad_k` since both summands are invariant.
  refine hι ?_
  rw [MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap, Subgroup.coe_subtype,
    groupLieAlgebraMap_sliceIsotropyProjection, groupLieAlgebraMap_sliceIsotropyProjection]
  refine Submodule.projection_map_apply_of_mem hc hc
    (Lie.adjointContinuousLinearMap (I := I) (k : G) : GroupLieAlgebra I G →+ _)
    (fun η hη ↦ ?_) (fun η hη ↦ ?_) ξ
  · rw [hrange] at hη ⊢
    exact adjointContinuousLinearMap_mem_isotropy_of_mem_stabilizer k.property hη
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hη
    rw [map_add]
    exact Submodule.add_mem_sup (Lie.adjointContinuousLinearMap_mem_toSubmodule k hy)
      (Lie.adjointContinuousLinearMap_mem_toSubmodule k hz)

end Splitting

/-! ### The local normal form -/

section NormalForm

-- `[FiniteDimensional ℝ EM]` gives the completeness of `EM` assumed above.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [hGM : ContMDiffSMul I IM ∞ G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)} {p : M}
  {𝔪 𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}

variable (h𝔪 : Disjoint ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule
    𝔪.toSubmodule)
  (h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔪.toSubmodule =
    (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule)
  (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule)
include h𝔪 h𝔪' h𝔮

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (stabilizer G p)]
  (hι : Injective ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I))
  (hrange : LinearMap.range ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap =
    ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule)

variable [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G p)]

variable [I.Boundaryless] [ProperSMul G M] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G p) G]
  {σ : SmoothTwoForm IM M} (hσ : σ.IsNondegenerate)
  (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (hμ : σ.IsEquivariantMomentMap μ)

omit [I.Boundaryless] [IM.Boundaryless] [T2Space M] in
include hμ in
/-- **The equivariant linear normal form in the coordinates of the local model.** Some linear
isomorphism `e : (𝔪 × 𝔪*) × (𝔮 × V) ≃ T_p M` carries the model form
`b(m) - a(m') + μ(p) ⁅q, q'⁆ + ω_V(u, w)` to `σ_p`, sends `(m, 0, 0, 0)` to `m_M(p)` and
`(0, 0, q, 0)` to `q_M(p)`, and intertwines the actions of `G_p` on the fibre directions. -/
theorem exists_linearEquiv_symplecticSlice :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    letI := Lie.strongDualCoadjointAction 𝔪
    ∃ e : ((modelSubmodule (I := I) 𝔪.toSubmodule ×
          Dual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) ×
        (𝔮.toSubmodule × SymplecticSliceModule I G hσ p)) ≃ₗ[ℝ] TangentSpace IM p,
      (∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
        μ p ⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ +
        SymplecticSliceModule.symplecticForm hσ x.2.2 y.2.2) ∧
      (∀ m : modelSubmodule (I := I) 𝔪.toSubmodule, e ((m, 0), (0, 0)) =
        InfinitesimalAction.fundamental I G IM M (modelSubmoduleEquiv 𝔪.toSubmodule m) p) ∧
      (∀ q : 𝔮.toSubmodule, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p) ∧
      ∀ (k : stabilizer G p) (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))
        (v : SymplecticSliceModule I G hσ p),
        e ((0, ((k • a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule)) :
          modelSubmodule (I := I) 𝔪.toSubmodule →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p
          (e ((0, (a : modelSubmodule (I := I) 𝔪.toSubmodule →ₗ[ℝ] ℝ)), (0, v))) := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  obtain ⟨e, he, he𝔪, he𝔮, -, heK⟩ :=
    hσ.exists_equivariant_isSymplectomorphism_cotangent_prod_kirillov_prod_symplecticSlice
      (fun g _ ↦ hσG g) (hμ.momentCocycle_eq_zero p)
      (ProperSMul.isCompact_stabilizer p) h𝔪 h𝔪' h𝔮
  -- The linear normal form, evaluated: `σ_p(e x, e y) = b(m) - a(m') + ν ⁅q, q'⁆ + ω_V(u, w)`.
  have he' (x y : (𝔪.toSubmodule × Dual ℝ 𝔪.toSubmodule) × (𝔮.toSubmodule ×
      hσ.SymplecticSlice (InfinitesimalAction.fundamental I G IM M) p)) :
      σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
        μ p ⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ +
        (hσ.symplecticFormAt p).reduction ((hσ.symplecticFormAt p).orthogonal
          ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)) x.2.2 y.2.2 := by
    have h := he.apply x y
    simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SymplecticForm.prod_apply,
      cotangentSymplecticForm_apply, Module.Dual.kirillovSymplecticForm_apply] at h
    rw [h, add_assoc]
  -- Read `𝔪` in the model space through `modelSubmoduleEquiv`, its dual through the dual map,
  -- and the slice module as the symplectic slice through `SymplecticSliceModule.linearEquiv`.
  let D := (modelSubmoduleEquiv (I := I) 𝔪.toSubmodule).symm.dualMap
  let e' := (((modelSubmoduleEquiv 𝔪.toSubmodule).prodCongr D).prodCongr
    ((LinearEquiv.refl ℝ 𝔮.toSubmodule).prodCongr (SymplecticSliceModule.linearEquiv hσ))).trans e
  have he'_apply : ∀ z, e' z = e ((modelSubmoduleEquiv 𝔪.toSubmodule z.1.1, D z.1.2),
      (z.2.1, SymplecticSliceModule.linearEquiv hσ z.2.2)) := fun _ ↦ rfl
  have hD (b : Dual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))
      (m : modelSubmodule (I := I) 𝔪.toSubmodule) :
      D b (modelSubmoduleEquiv 𝔪.toSubmodule m) = b m := by
    rw [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  refine ⟨e', fun x y ↦ ?_, fun m ↦ ?_, fun q ↦ ?_, fun k a v ↦ ?_⟩
  · rw [he'_apply, he'_apply, he', SymplecticSliceModule.symplecticForm_apply, hD, hD]
  · rw [he'_apply]
    dsimp only
    rw [map_zero, map_zero, he𝔪]
  · rw [he'_apply]
    dsimp only
    rw [map_zero, map_zero, map_zero]
    exact he𝔮 q
  rw [he'_apply, he'_apply]
  dsimp only
  rw [SymplecticSliceModule.linearEquiv_smul, map_zero, Lie.dualMap_strongDualCoadjointAction_smul]
  have h := heK k ((0, D (a : modelSubmodule (I := I) 𝔪.toSubmodule →ₗ[ℝ] ℝ)),
    (0, SymplecticSliceModule.linearEquiv hσ v))
  simp only [Representation.prod_apply_apply, map_zero, MonoidHom.comp_apply,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, LinearEquiv.coe_toLinearMap,
    tangentRepresentation_apply] at h
  exact h

variable (𝔪) in
/-- The fibre `𝔪* × V` of the Marle–Guillemin–Sternberg local model at `p`: the continuous dual of
the complement `𝔪`, read as a normed space, times the symplectic slice module `V`. -/
abbrev SymplecticSliceFiber : Type _ :=
  StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) × SymplecticSliceModule I G hσ p

omit [I.Boundaryless] [ProperSMul G M] [IM.Boundaryless] [T2Space M] in
include hμ in
/-- **The fibre moment map of the local model is equivariant**: for the fibre `𝔪* × V` built from
the symplectic slice and the projections `P` and `R`, the map
`f (a, v) = μ(p) + a ∘ P + μ_V(v) ∘ R` satisfies `f (k • z) = Ad*_k (f z)` for `k ∈ G_p`. -/
theorem localModelMap_smul_symplecticSlice :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    letI := Lie.strongDualCoadjointAction 𝔪
    ∀ (k : stabilizer G p) (z : SymplecticSliceFiber 𝔪 hσ),
      localModelMap (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p))
          (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
          (sliceComplementProjection h𝔪 h𝔪' h𝔮) (sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange)
          (k • z) =
        localModelMap (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p))
            (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
            (sliceComplementProjection h𝔪 h𝔪' h𝔮)
            (sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange) z ∘L
          Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹ := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  exact localModelMap_smul _ _ _ _ (toContinuousLinearMap_comp_adjointContinuousLinearMap hμ)
    (smul_comp_sliceComplementProjection h𝔪 h𝔪' h𝔮)
    (fun k ξ ↦ sliceIsotropyProjection_adjointContinuousLinearMap h𝔪 h𝔪' h𝔮 hι hrange k⁻¹ ξ)
    (SymplecticSliceModule.symplecticForm_smul_smul hσ)

/-- **The Marle–Guillemin–Sternberg local normal form with the symplectic slice.** Let a Lie
group `G` act smoothly and properly on a finite-dimensional Hausdorff manifold `M`, preserving a
closed nondegenerate two-form `σ` with coadjoint-equivariant moment map `μ`, and let `p ∈ M` have
stabilizer `H = G_p`.
Give `H` a smooth structure on which it acts smoothly on `G` and whose inclusion has injective
differential `ι` with image the isotropy algebra `𝔤_p`, for instance by the closed-subgroup
theorem. Let `𝔪` and `𝔮` be `Ad(H)`-invariant subspaces with `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}` and
`𝔤_{μ(p)} ⊕ 𝔮 = 𝔤`. Form the local model `Y = G ×_H (𝔪* × V)` with `V` the symplectic slice at
`p`, its induced form `Ω` and its moment map `[g, a, v] ↦ Ad*_g (μ(p) + a ∘ P + μ_V(v) ∘ R)`.

Then there is a `G`-equivariant diffeomorphism `Φ` from a `G`-invariant open neighbourhood of `p`
onto an open subset of `Y`, with `Φ p = [1, 0, 0]`, which pulls `Ω` back to `σ` and carries `μ` to
the moment map of the model. -/
theorem exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice
    (hσc : σ.IsClosed) :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    letI := Lie.strongDualCoadjointAction 𝔪
    haveI := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
    haveI : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
      (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
      (SymplecticSliceFiber 𝔪 hσ) I 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := stabilizer G p)
      (Z := SymplecticSliceFiber 𝔪 hσ) (I := I) (IZ := 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ)) (F := F)
    ∃ Φ : PartialDiffeomorph IM
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × SymplecticSliceFiber 𝔪 hσ)) M
        (BalancedProduct (stabilizer G p) (stabilizer G p).RightTranslation
          (SymplecticSliceFiber 𝔪 hσ)) ∞,
      p ∈ Φ.source ∧
      Φ p = BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation 1) 0 ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
        (balancedProductInducedForm I G (localModelForm (modelSubmodule (I := I) 𝔪.toSubmodule)
            (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p)))
          (contDiff_localModelMap _ (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
            (sliceComplementProjection h𝔪 h𝔪' h𝔮)
            (sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange)).contMDiff
          (localModelMap_smul_symplecticSlice h𝔪 h𝔪' h𝔮 hι hrange hσ hσG hμ)
          (fun k ↦ mpullback_smul_localModelForm (F := F) _ k
            (SymplecticSliceModule.symplecticForm_smul_smul hσ k))
          (isMomentMap_localModelForm _ _ _ _ (SymplecticSliceModule.symplecticForm_smul_smul hσ)
            (sliceComplementProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hrange)
            (sliceIsotropyProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hι hrange))).eval₂ (Φ x)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × SymplecticSliceFiber 𝔪 hσ)) Φ x v)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × SymplecticSliceFiber 𝔪 hσ)) Φ x w) =
          σ.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, balancedProductInducedMomentMap G
          (localModelMap_smul_symplecticSlice h𝔪 h𝔪' h𝔮 hι hrange hσ hσG hμ) (Φ x) = μ x := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
  have : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  obtain ⟨e, he, he𝔪, he𝔮, heK⟩ :=
    exists_linearEquiv_symplecticSlice h𝔪 h𝔪' h𝔮 hσ hσG hμ
  obtain ⟨Φ, hp, hΦp, -, hΦG, hΦσ, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq (𝔮 := 𝔮.toSubmodule)
      (𝔪 := modelSubmodule (I := I) 𝔪.toSubmodule)
      (j := 𝔪.toSubmodule.subtype ∘ₗ (modelSubmoduleEquiv 𝔪.toSubmodule).toLinearMap)
      (hf := (contDiff_localModelMap _ (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
        (sliceComplementProjection h𝔪 h𝔪' h𝔮)
        (sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange)).contMDiff)
      (hfK := localModelMap_smul_symplecticSlice h𝔪 h𝔪' h𝔮 hι hrange hσ hσG hμ)
      (hσK := fun k ↦ mpullback_smul_localModelForm (F := F) _ k
        (SymplecticSliceModule.symplecticForm_smul_smul hσ k))
      (hμ := isMomentMap_localModelForm _ _ _ _ (SymplecticSliceModule.symplecticForm_smul_smul hσ)
        (sliceComplementProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hrange)
        (sliceIsotropyProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hι hrange))
      hσc hσG hμ (hσ.nondegenerate_bilinFormAt p) rfl rfl
      (sliceComplementProjection_modelSubmoduleEquiv h𝔪 h𝔪' h𝔮)
      (fun _ ↦ sliceComplementProjection_apply_eq_zero_of_mem h𝔪 h𝔪' h𝔮)
      (isCompl_range_groupLieAlgebraMap_range_coprod h𝔪 h𝔪' h𝔮 hrange)
      (apply_lie_modelSubmoduleEquiv_eq_zero h𝔪')
      e he he𝔪 he𝔮 heK
  exact ⟨Φ, hp, hΦp, hΦG, hΦσ, hΦμ⟩

end NormalForm

end CotangentBundle

end TauCeti
