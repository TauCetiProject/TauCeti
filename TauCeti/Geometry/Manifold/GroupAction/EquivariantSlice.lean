/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization
import TauCeti.Geometry.Manifold.GroupAction.InvariantCutoff
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Equivariant linear slices at points with compact stabilizer

Let a finite-dimensional real Lie group `G` act smoothly on a finite-dimensional boundaryless
manifold `M`, and let `x : M` be a point whose stabilizer `H = G_x` is compact, as it is for every
point of a proper action (`ProperSMul.isCompact_stabilizer`). This file constructs the linear
data of the slice theorem at `x`:

* an `H`-invariant complement `V` of the orbit tangent space `𝔤 · x` in `T_x M`, for the
  tangent representation `h ↦ dh_x` of `H`
  (`TauCeti.exists_isCompl_orbitTangent_of_isCompact_stabilizer`). The orbit tangent space is
  `H`-invariant because `dh_x` carries `ξ_M(x)` to `(Ad_h ξ)_M(x)`, and the tangent
  representation of the compact group `H` is completely reducible;
* a smooth chart `e` at `x`, with `e x = 0`, derivative the identity at `x` and `H`-invariant
  domain, in which `H` acts by its tangent representation
  (`TauCeti.exists_equivariant_contMDiff_chart_of_isCompact_stabilizer`). This is Bochner's
  linearization theorem `TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace` applied to
  `H` with the Lie group structure of Cartan's closed-subgroup theorem.

The slice through `x` is then `v ↦ e.symm v` on the `H`-invariant open set of `v ∈ V` with
`v ∈ e.target`; its derivative at `0` is the inclusion of `V`. It is `H`-equivariant on the
`H`-invariant set `U = {v ∈ V | v ∈ e.target}`, so the slice map
`(g, v) ↦ g • e.symm v : G × V → M` satisfies `(g h⁻¹) • e.symm (dh_x v) = g • e.symm v` for
`v ∈ U`, and its restriction to `G × U` descends to `G ×_H U`. Outside `e.target` the values of
`e.symm` need not respect the action of `H`. Its differential at `(1, 0)` is `(ξ, v) ↦ ξ_M(x) + v`
(`TauCeti.mfderiv_smul_slice_apply`), which is onto `T_x M` with kernel `𝔤_x × 0` for any slice
along a complement of `𝔤 · x` (`TauCeti.surjective_mfderiv_smul_slice` and
`TauCeti.mfderiv_smul_slice_eq_zero_iff`, in the module on transverse slices). These are the
inputs of the slice theorem `G ×_H B ≅ G • S` for a small invariant ball `B ⊆ V`, which is not
proved here.

## Main results

* `TauCeti.isSemisimpleRepresentation_tangentRepresentation_of_isCompact_stabilizer`: the tangent
  representation of a compact stabilizer is semisimple.
* `TauCeti.exists_isCompl_contRepresentation_of_isCompact_stabilizer`: a subspace of `T_x M`
  invariant under the compact stabilizer of `x` has a complement on which the tangent
  representation restricts to a continuous representation.
* `TauCeti.exists_isCompl_orbitTangent_of_isCompact_stabilizer`: the orbit tangent space at a
  point with compact stabilizer has a complement invariant under the stabilizer.
* `TauCeti.exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer`: the same
  complement with the restriction to it of the tangent representation, which is continuous.
* `TauCeti.exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer`: the same
  complement as a linear slice, with a smooth action of the stabilizer when it is a Lie group.
* `TauCeti.exists_equivariant_contMDiff_chart_of_isCompact_stabilizer`: a smooth chart at such
  a point in which the stabilizer acts by its tangent representation.
* `TauCeti.exists_smul_slice_of_isCompact_stabilizer`: an equivariant slice along any subspace of
  `T_x M` on which the stabilizer acts by its tangent representation.
* `TauCeti.exists_equivariant_slice_of_isCompact_stabilizer`: the equivariant linear slice and
  the differential of its slice map.
* `ProperSMul.exists_equivariant_slice`: the same at every point of a proper smooth action.
* `TauCeti.exists_equivariant_contMDiff_mfderiv_eq`: a smooth equivariant slice `ι : Z → M`,
  defined on a whole representation `Z` of a compact Lie group `K` fixing `x`, with prescribed
  equivariant differential `L : Z → T_x M` at `0`. It is `ι z = e⁻¹ (χ z • L z)` for a Bochner
  chart `e` at `x` and a `K`-invariant cutoff `χ` (`TauCeti.exists_invariant_cutoff_smul_mem_ball`).

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and its proof.
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Section 2.4.
-/

public section

noncomputable section

open Function Set Filter Manifold MulAction
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

variable (I) in
include I in
/-- **The tangent representation of a compact stabilizer is semisimple.** If the stabilizer `G_x`
of `x` is compact, its tangent representation `h ↦ dh_x` on `T_x M` is continuous, hence completely
reducible. -/
theorem isSemisimpleRepresentation_tangentRepresentation_of_isCompact_stabilizer
    [FiniteDimensional ℝ E'] {x : M} (hx : IsCompact (stabilizer G x : Set G))
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    (tangentRepresentation hd).toRepresentation.IsSemisimpleRepresentation := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp hx
  -- The tangent representation, read on the model space `E'` of `T_x M`, which carries the norm.
  let ρ : ContRepresentation ℝ (stabilizer G x) E' := tangentRepresentation hd
  exact ρ.isSemisimpleRepresentation_of_continuous (continuous_tangentRepresentation I hd)

variable (I) in
include I in
/-- **Invariant complements in tangent spaces.** If the stabilizer `G_x` of `x` is compact, every
subspace `W` of `T_x M` preserved by the tangent representation `h ↦ dh_x` of `G_x` has a complement
`V` invariant under it, and the restriction of the tangent representation to `V` is a continuous
representation of `G_x`. -/
theorem exists_isCompl_contRepresentation_of_isCompact_stabilizer [FiniteDimensional ℝ E']
    {x : M} (hGx : IsCompact (stabilizer G x : Set G)) {W : Submodule ℝ E'}
    (hW : ∀ g ∈ stabilizer G x, ∀ v ∈ W, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ W) :
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V), Continuous ρ ∧
      IsCompl W V ∧
      ∀ g v, (ρ g v : E') = mfderiv I' I' (fun y : M ↦ (g : G) • y) x (v : E') := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp hGx
  have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  -- The tangent representation, on the model space `E'` of `T_x M`.
  let π : ContRepresentation ℝ (stabilizer G x) E' := tangentRepresentation hd
  -- `TangentSpace I' x` is the model space `E'`, so `π g` is `dg_x` by definition.
  have hπ (g : stabilizer G x) (v : E') : π g v = mfderiv I' I' (fun y : M ↦ (g : G) • y) x v :=
    congr($(tangentRepresentation_apply hd g) v)
  obtain ⟨V, ρ, hρ, hV, hρπ⟩ := π.exists_isCompl_contRepresentation_of_continuous
    (continuous_tangentRepresentation I hd) (W := W)
    fun g v hv ↦ (hπ g v).symm ▸ hW g g.property v hv
  exact ⟨V, ρ, hρ, hV, fun g v ↦ (hρπ g v).trans (hπ g v)⟩

variable (I) in
/-- **Invariant complements of orbit tangent spaces, as representations.** If the stabilizer `G_x`
of `x` is compact, the orbit tangent space `𝔤 · x` has a complement `V` in `T_x M` invariant under
the tangent representation `h ↦ dh_x` of `G_x`, and the restriction of the tangent representation
to `V` is a continuous representation of `G_x`. -/
theorem exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer [CompleteSpace E]
    [FiniteDimensional ℝ E'] {x : M} (hx : IsCompact (stabilizer G x : Set G)) :
    ∃ (V : Submodule ℝ E') (ρV : ContRepresentation ℝ (stabilizer G x) V), Continuous ρV ∧
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
      ∀ (k : stabilizer G x) (v : V),
        (ρV k v : E') = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (v : E') :=
  exists_isCompl_contRepresentation_of_isCompact_stabilizer (E' := E') I hx
    fun _ hg _ hv ↦ mfderiv_smul_mem_orbitTangent_fundamental hg hv

variable (I) in
/-- **Invariant complements of orbit tangent spaces.** If the stabilizer `G_x` of `x` is compact,
the orbit tangent space `𝔤 · x` has a complement `V` in `T_x M` that is invariant under the
tangent representation `h ↦ dh_x` of `G_x`. -/
theorem exists_isCompl_orbitTangent_of_isCompact_stabilizer [CompleteSpace E]
    [FiniteDimensional ℝ E'] {x : M} (hx : IsCompact (stabilizer G x : Set G)) :
    ∃ V : Submodule ℝ E',
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
        ∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V := by
  obtain ⟨V, ρV, -, hV, hρV⟩ :=
    exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer (I' := I') I hx
  exact ⟨V, hV, fun g hg v hv ↦ hρV ⟨g, hg⟩ ⟨v, hv⟩ ▸ (ρV ⟨g, hg⟩ ⟨v, hv⟩).property⟩

variable (I) in
/-- **Smooth linear slices at points with compact stabilizer.** Let the stabilizer `K = G_x` of
`x` be compact, with a Lie group structure modelled on `F`. Then the orbit tangent space `𝔤 · x`
has a complement `V` in `T_x M` with a smooth linear action of `K` for which the inclusion
`V → T_x M` is `K`-equivariant: it sends `k • v` to `dk_x v`. The action is the restriction of the
tangent representation, which is smooth since continuous representations of Lie groups are smooth.
These are the linear slice inputs of the tube theorems at `x`. -/
theorem exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer [CompleteSpace E]
    [FiniteDimensional ℝ E'] {x : M} (hx : IsCompact (stabilizer G x : Set G))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F (stabilizer G x)] [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)] :
    ∃ (V : Submodule ℝ E') (_ : DistribMulAction (stabilizer G x) V),
      ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (stabilizer G x) V ∧
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)
        (LinearMap.range (V.subtypeL : V →L[ℝ] TangentSpace I' x).toLinearMap) ∧
      ∀ (k : stabilizer G x) (v : V),
        V.subtypeL (k • v) = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (V.subtypeL v) := by
  obtain ⟨V, ρV, hρV, hVc, hρVk⟩ :=
    exists_isCompl_orbitTangent_contRepresentation_of_isCompact_stabilizer (I' := I') I hx
  -- `K` acts on `V` through `ρV`.
  let _ : DistribMulAction (stabilizer G x) V := DistribMulAction.compHom V ρV.toMonoidHom
  -- The action of `k` is `ρV k`, by the definition of `DistribMulAction.compHom`.
  have hsmul (k : stabilizer G x) (v : V) : k • v = ρV k v := rfl
  refine ⟨V, inferInstance, ⟨?_⟩, ?_, fun k v ↦ ?_⟩
  · simpa only [hsmul] using ρV.contMDiff_apply hρV
  · -- `TangentSpace I' x` is the model space `E'`, so the range of the inclusion is `V`.
    exact (Submodule.range_subtype V).symm ▸ hVc
  · simpa only [hsmul, Submodule.subtypeL_apply] using hρVk k v

variable (I) in
include I in
/-- **Equivariant charts at points with compact stabilizer.** If the stabilizer `G_x` of `x` is
compact, there is a smooth chart `e` at `x`, with smooth inverse, `e x = 0` and derivative the
identity at `x`, whose domain is invariant under `G_x` and in which each `h ∈ G_x` acts linearly
by its differential `dh_x`. This is Bochner's linearization theorem for `G_x`, a compact Lie group
by the closed-subgroup theorem. -/
theorem exists_equivariant_contMDiff_chart_of_isCompact_stabilizer [FiniteDimensional ℝ E]
    [CompleteSpace E'] [I'.Boundaryless] {x : M} (hx : IsCompact (stabilizer G x : Set G)) :
    ∃ e : OpenPartialHomeomorph M E',
      x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn I' 𝓘(ℝ, E') ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, E') I' ∞ e.symm e.target ∧
      HasMFDerivAt I' 𝓘(ℝ, E') e x (ContinuousLinearMap.id ℝ E') ∧
      ∀ g ∈ stabilizer G x, ∀ z ∈ e.source,
        g • z ∈ e.source ∧ e (g • z) = mfderiv I' I' (fun y : M ↦ g • y) x (e z) := by
  have : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := I) ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The stabilizer is a compact Lie group, with the structure of the closed-subgroup theorem.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hx.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp hx
  have : ContMDiffSMul 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)
      I' ∞ (stabilizer G x) M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞) (G := G) (M := M)).comp
      (d.contMDiff_subtypeVal.prodMap contMDiff_id)⟩
  obtain ⟨σ, e, -, hxe, hex, he, hes, hequiv, hσ, hderiv⟩ :=
    exists_equivariant_contMDiff_chart_of_compactSpace (I := I') (n := ⊤)
      𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule) le_top
      (G := stabilizer G x) (x := x) fun g ↦ g.property
  refine ⟨e, hxe, hex, he, hes, hderiv, fun g hg z hz ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hequiv ⟨g, hg⟩ z hz
  exact ⟨h₁, h₂.trans (by rw [hσ]; rfl)⟩

variable (I) in
include I in
/-- **Equivariant slices along an invariant subspace.** Let the stabilizer `G_x` of `x` be compact,
and let `ρ` be a representation of `G_x` on a subspace `V` of `T_x M` by the differentials `dg_x`.
Restricting to `V` the inverse of an equivariant chart at `x`
(`TauCeti.exists_equivariant_contMDiff_chart_of_isCompact_stabilizer`) gives a slice `σ : V → M`
with `σ 0 = x` and differential the inclusion of `V` at `0`, which is smooth on an open
neighbourhood `t` of `0` in `V`. The set `t` is `G_x`-invariant, and `σ (ρ g v) = g • σ v` for
`g ∈ G_x` and `v ∈ t`. -/
theorem exists_smul_slice_of_isCompact_stabilizer [FiniteDimensional ℝ E] [CompleteSpace E']
    [I'.Boundaryless] {x : M} (hGx : IsCompact (stabilizer G x : Set G)) {V : Submodule ℝ E'}
    {ρ : ContRepresentation ℝ (stabilizer G x) V}
    (hρ : ∀ g v, (ρ g v : E') = mfderiv I' I' (fun y : M ↦ (g : G) • y) x (v : E')) :
    ∃ (σ : V → M) (t : Set V), IsOpen t ∧ 0 ∈ t ∧ σ 0 = x ∧
      (∀ v : V, mfderiv 𝓘(ℝ, V) I' σ 0 v = (v : E')) ∧ ContMDiffOn 𝓘(ℝ, V) I' ∞ σ t ∧
      ∀ g, ∀ v ∈ t, ρ g v ∈ t ∧ σ (ρ g v) = (g : G) • σ v := by
  obtain ⟨e, hxe, hex, -, hes, hderiv, hequiv⟩ :=
    exists_equivariant_contMDiff_chart_of_isCompact_stabilizer (I' := I') I hGx
  have h0 : (0 : E') ∈ e.target := hex ▸ e.map_source hxe
  refine ⟨fun v ↦ e.symm (v : E'), (↑) ⁻¹' e.target, e.open_target.preimage continuous_subtypeVal,
    mem_preimage.2 (by rwa [Submodule.coe_zero]), ?_,
    e.mfderiv_symm_comp_subtype_apply_of_hasMFDerivAt_id hxe hex
      ((hes.contMDiffAt (e.open_target.mem_nhds h0)).mdifferentiableAt (by simp)) hderiv V,
    hes.comp V.subtypeL.contMDiff.contMDiffOn fun _ hv ↦ hv, fun g v hv ↦ ?_⟩
  · dsimp only
    rw [Submodule.coe_zero, ← hex, e.left_inv hxe]
  · -- The chart intertwines `g` with `dg_x`, so its inverse does too.
    simp only [mem_preimage, hρ]
    exact e.toPartialEquiv.symm_map_of_intertwines (hequiv g g.property) hv

variable (I) in
/-- **Equivariant linear slices at points with compact stabilizer.** Let the stabilizer `G_x` of
`x` be compact. There are a complement `V` of the orbit tangent space `𝔤 · x` in `T_x M` and a
smooth chart `e` at `x`, with smooth inverse, `e x = 0` and derivative the identity at `x`, such
that:

* each `g ∈ G_x` maps the domain of `e` to itself and acts in the chart by `dg_x`, which preserves
  `V` and the target of `e`; so the slice `v ↦ e.symm v` satisfies
  `e.symm (dg_x v) = g • e.symm v`;
* the slice map `Ψ (g, v) = g • e.symm v` on `G × V` has differential `(ξ, v) ↦ ξ_M(x) + v` at
  `(1, 0)`, which is onto `T_x M` and vanishes exactly on `𝔤_x × 0`.

Equivariance gives `Ψ (g * h⁻¹, dh_x v) = Ψ (g, v)` for `h ∈ G_x` and `v` in the `G_x`-invariant
set `U = {v ∈ V | v ∈ e.target}`, so `Ψ` restricted to `G × U` descends to `G ×_{G_x} U`. The
surjectivity and kernel statements are the inputs for proving that the descended map has bijective
differential at the class of `(1, 0)`; that quotient and its differential are not constructed
here. -/
theorem exists_equivariant_slice_of_isCompact_stabilizer [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [I'.Boundaryless] {x : M} (hx : IsCompact (stabilizer G x : Set G)) :
    ∃ (V : Submodule ℝ E') (e : OpenPartialHomeomorph M E'),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
      x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn I' 𝓘(ℝ, E') ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, E') I' ∞ e.symm e.target ∧
      HasMFDerivAt I' 𝓘(ℝ, E') e x (ContinuousLinearMap.id ℝ E') ∧
      (∀ g ∈ stabilizer G x, ∀ z ∈ e.source,
        g • z ∈ e.source ∧ e (g • z) = mfderiv I' I' (fun y : M ↦ g • y) x (e z)) ∧
      (∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V) ∧
      (∀ g ∈ stabilizer G x, ∀ v ∈ e.target,
        mfderiv I' I' (fun y : M ↦ g • y) x v ∈ e.target ∧
          e.symm (mfderiv I' I' (fun y : M ↦ g • y) x v) = g • e.symm v) ∧
      (∀ v : V, mfderiv 𝓘(ℝ, V) I' (fun v : V ↦ e.symm (v : E')) 0 v = (v : E')) ∧
      Surjective
        (mfderiv (I.prod 𝓘(ℝ, V)) I' (fun p : G × V ↦ p.1 • e.symm (p.2 : E')) (1, 0)) ∧
      ∀ (ξ : GroupLieAlgebra I G) (v : V),
        mfderiv (I.prod 𝓘(ℝ, V)) I' (fun p : G × V ↦ p.1 • e.symm (p.2 : E')) (1, 0) (ξ, v) =
            0 ↔ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ∧ v = 0 := by
  obtain ⟨V, hV, hVinv⟩ := exists_isCompl_orbitTangent_of_isCompact_stabilizer (I' := I') I hx
  obtain ⟨e, hxe, hex, he, hes, hderiv, hequiv⟩ :=
    exists_equivariant_contMDiff_chart_of_isCompact_stabilizer (I' := I') I hx
  have h0 : (0 : E') ∈ e.target := hex ▸ e.map_source hxe
  have hsymm0 : e.symm 0 = x := by rw [← hex, e.left_inv hxe]
  -- The inverse chart has derivative the identity at `0`, since `e` has derivative the identity
  -- at `x`.
  have hsd : MDifferentiableAt 𝓘(ℝ, E') I' e.symm 0 :=
    (hes.contMDiffAt (e.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
  -- The slice `σ v = e.symm v` on `V` has derivative the inclusion of `V` at `0`.
  set σ : V → M := fun v ↦ e.symm (v : E') with hσ
  have hσd : MDifferentiableAt 𝓘(ℝ, V) I' σ 0 :=
    hsd.comp (0 : V) V.subtypeL.mdifferentiableAt
  have hσL := e.mfderiv_symm_comp_subtype_apply_of_hasMFDerivAt_id hxe hex hsd hderiv V
  have hσ0 : σ 0 = x := by simp [hσ, hsymm0]
  -- The chart intertwines each `g ∈ G_x` with `dg_x`, so `e.symm` does too.
  exact ⟨V, e, hV, hxe, hex, he, hes, hderiv, hequiv, hVinv,
    fun g hg v hv ↦ e.toPartialEquiv.symm_map_of_intertwines (hequiv g hg) hv, hσL,
    surjective_mfderiv_smul_slice hV.sup_eq_top hσd hσ0 hσL,
    mfderiv_smul_slice_eq_zero_iff hV.disjoint hσd hσ0 hσL⟩

variable (I) in
/-- **Equivariant linear slices of proper actions.** At every point `x` of a proper smooth action,
the conclusions of `TauCeti.exists_equivariant_slice_of_isCompact_stabilizer` hold: the stabilizer
of `x` is compact. -/
theorem _root_.ProperSMul.exists_equivariant_slice [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [I'.Boundaryless] [ProperSMul G M] (x : M) :
    ∃ (V : Submodule ℝ E') (e : OpenPartialHomeomorph M E'),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
      x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn I' 𝓘(ℝ, E') ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, E') I' ∞ e.symm e.target ∧
      HasMFDerivAt I' 𝓘(ℝ, E') e x (ContinuousLinearMap.id ℝ E') ∧
      (∀ g ∈ stabilizer G x, ∀ z ∈ e.source,
        g • z ∈ e.source ∧ e (g • z) = mfderiv I' I' (fun y : M ↦ g • y) x (e z)) ∧
      (∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V) ∧
      (∀ g ∈ stabilizer G x, ∀ v ∈ e.target,
        mfderiv I' I' (fun y : M ↦ g • y) x v ∈ e.target ∧
          e.symm (mfderiv I' I' (fun y : M ↦ g • y) x v) = g • e.symm v) ∧
      (∀ v : V, mfderiv 𝓘(ℝ, V) I' (fun v : V ↦ e.symm (v : E')) 0 v = (v : E')) ∧
      Surjective
        (mfderiv (I.prod 𝓘(ℝ, V)) I' (fun p : G × V ↦ p.1 • e.symm (p.2 : E')) (1, 0)) ∧
      ∀ (ξ : GroupLieAlgebra I G) (v : V),
        mfderiv (I.prod 𝓘(ℝ, V)) I' (fun p : G × V ↦ p.1 • e.symm (p.2 : E')) (1, 0) (ξ, v) =
            0 ↔ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ∧ v = 0 :=
  exists_equivariant_slice_of_isCompact_stabilizer I (ProperSMul.isCompact_stabilizer x)

section Prescribed

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless] {K : Type*} [Group K] [TopologicalSpace K]
  [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K] [MulAction K M]
  [ContMDiffSMul IK I' ∞ K M]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [DistribMulAction K EZ] [ContMDiffSMul IK 𝓘(ℝ, EZ) ∞ K EZ]

variable (IK) in
include IK in
/-- **A smooth equivariant slice with prescribed differential.** Let a compact Lie group `K` act
smoothly on `M` fixing `p`, and smoothly and linearly on a finite-dimensional space `Z`. Let
`L : Z → T_p M` be a linear map intertwining the action on `Z` with the tangent representation at
`p`: `L (k • z) = dk_p (L z)`. Then there is a smooth `K`-equivariant map `ι : Z → M` with
`ι 0 = p` and differential `L` at `0`. -/
theorem exists_equivariant_contMDiff_mfderiv_eq [CompleteSpace E'] [I'.Boundaryless] {p : M}
    (hp : ∀ k : K, k • p = p) (L : EZ →L[ℝ] TangentSpace I' p)
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv I' I' (fun y : M ↦ k • y) p (L z)) :
    ∃ ι : EZ → M, ContMDiff 𝓘(ℝ, EZ) I' ∞ ι ∧ ι 0 = p ∧ mfderiv 𝓘(ℝ, EZ) I' ι 0 = L ∧
      ∀ (k : K) (z : EZ), ι (k • z) = k • ι z := by
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  have : T2Space K := ModelWithCorners.t2Space_of_lieGroup (I := IK) ∞
  -- A Bochner chart `e` at `p`, in which `K` acts by `k ↦ dk_p`.
  obtain ⟨σ, e, -, hpe, hep, -, hes, hequiv, hσ, hderiv⟩ :=
    exists_equivariant_contMDiff_chart_of_compactSpace (I := I') (n := ⊤) IK le_top hp
  have h0 : (0 : E') ∈ e.target := hep ▸ e.map_source hpe
  have hsymm0 : e.symm 0 = p := by rw [← hep, e.left_inv hpe]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0
  -- `L` read as a map into the model space `E'` of `T_p M`, which carries the norm.
  set L' : EZ →L[ℝ] E' := L
  -- An invariant cutoff `χ`, equal to `1` near `0`, keeping `u z = χ z • L z` in `ball 0 r`.
  obtain ⟨χ, hχ, hχ1, hχK, hu⟩ := exists_invariant_cutoff_smul_mem_ball IK (G := K) L' hr
  set u : EZ → E' := fun z ↦ χ z • L' z with hu_def
  have hu_smooth : ContMDiff 𝓘(ℝ, EZ) 𝓘(ℝ, E') ∞ u :=
    contMDiff_iff_contDiff.2 ((contMDiff_iff_contDiff.1 hχ).smul L'.contDiff)
  have hu0 : u 0 = 0 := by simp [hu_def]
  -- `u` agrees with `L` near `0`.
  have huL : u =ᶠ[𝓝 0] L' := by
    filter_upwards [hχ1] with z hz
    simp [hu_def, hz]
  -- The inverse chart has differential the identity at `0`.
  have hsd : MDifferentiableAt 𝓘(ℝ, E') I' e.symm 0 :=
    (hes.contMDiffAt (e.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
  have hid := e.mfderiv_symm_apply_of_hasMFDerivAt_id hpe hep hsd hderiv
  refine ⟨fun z ↦ e.symm (u z), hes.comp_contMDiff hu_smooth fun z ↦ hball (hu z),
    by simp [hu0, hsymm0], ?_, fun k z ↦ ?_⟩
  · -- The differential at `0` is `de⁻¹_0 ∘ L = L`.
    have hud : MDifferentiableAt 𝓘(ℝ, EZ) 𝓘(ℝ, E') u 0 :=
      hu_smooth.mdifferentiableAt (by simp)
    have hdu : mfderiv 𝓘(ℝ, EZ) 𝓘(ℝ, E') u 0 = L' :=
      ((hasMFDerivAt_iff_hasFDerivAt.2 L'.hasFDerivAt).congr_of_eventuallyEq huL).mfderiv
    ext z
    have h := mfderiv_comp_apply (I' := 𝓘(ℝ, E')) (x := (0 : EZ)) (g := e.symm) (f := u)
      (hu0 ▸ hsd) hud z
    refine h.trans ?_
    rw [hdu, hu0]
    exact hid _
  · -- `K` acts on `e`-coordinates by `k ↦ dk_p`, which is linear.
    obtain ⟨h₁, h₂⟩ := hequiv k (e.symm (u z)) (e.map_target (hball (hu z)))
    rw [e.right_inv (hball (hu z)), hσ] at h₂
    have huk : u (k • z) = mfderiv I' I' (fun y : M ↦ k • y) p (u z) := by
      simp only [hu_def, hχK]
      exact (congrArg (χ z • ·) (hL k z)).trans (map_smul _ _ _).symm
    simp only [huk]
    exact (congrArg e.symm h₂).symm.trans (e.left_inv h₁)

end Prescribed

end TauCeti
