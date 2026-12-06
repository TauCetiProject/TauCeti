/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Submanifold
public import TauCeti.Geometry.Manifold.GroupAction.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Lie.Adjoint.InvariantForm

/-!
# The torus action on the symplectic cross-section `{x ∈ U | μ x ∈ 𝔪°}`

Let `T` be a commutative subgroup of a Lie group `G`, for instance a torus, let `B` be an
`Ad`-invariant form with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane
decomposition over the image `t` of the Lie algebra of `T`, with nonzero roots `α_i` and
`𝔪 = ⨆ i, F_i`. Let `G` act on `M` and let `μ : M → 𝔤*` be coadjoint-equivariant, such as the
moment map of a Hamiltonian `G`-space (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). For an open
set `U ⊆ M`, the cross-section `Y = {x ∈ U | μ(x) ∈ 𝔪°}` is an embedded submanifold as soon as
`v ↦ dμ_x(v)|_𝔪` is surjective at each of its points
(`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`), and a symplectic one when `μ(x)` is
the covector of a regular point of `t` there
(`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). This file shows that the torus `T` acts on it, and that `Y`
then carries Hamiltonian torus data. This is the input for deducing Kirwan's convexity theorem for
`G` from the convexity theorem for `T` on such cross-sections.

* **The action.** Every covector vanishing on `𝔪` is fixed by `T`
  (`TauCeti.IsRootPlaneDecomposition.le_stabilizer_coadjointRepresentation_of_mem_dualAnnihilator`),
  so `μ (g • y) = μ y` for `g ∈ T` and `y ∈ Y`. If `U` is `T`-invariant, then so is `Y`, and `T`
  acts on it (`TauCeti.IsRootPlaneDecomposition.crossSectionMulAction`); this needs no openness of
  `U` and no smooth structure on `M`. For a Lie group structure on `T` whose inclusion into `G` is
  smooth, the action is smooth for the submanifold structure of `Y`
  (`TauCeti.IsRootPlaneDecomposition.contMDiffSMul_crossSection`).
* **The Hamiltonian torus action.** If `T` preserves `σ`, the restriction `x ↦ μ(x) ∘ dι` of `μ`
  along the differential `dι` of the inclusion `ι : T → G` is a moment map of the action of `T`
  on `M`, invariant since `T` is commutative, and pulling back along the `T`-equivariant inclusion
  of `Y` gives `Y` Hamiltonian torus data: an equivariant moment map `y ↦ μ(y) ∘ dι` for the
  `T`-invariant form `σ|_Y` (`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`).
  When `σ` is nondegenerate and `μ(y)` is the covector of a regular point of `t` at every point
  of `Y`, the form `σ|_Y` is symplectic
  (`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`).
* **Regularity over regular covectors.** If `σ` is nondegenerate and `μ(y)` is the covector
  `B p` of a regular point `p ∈ t` at every point `y` of `Y`, then `Y` is regular
  (`forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`), so carries the submanifold structure above.

Over the open Weyl chamber of a maximal torus, the cross-section is regular and the stabilizers of
the action of `T` are those of `G`; these results need the Weyl chamber and are in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.TorusAction`.

## Main definitions

* `TauCeti.IsRootPlaneDecomposition.crossSectionMulAction`: the action of `T` on the
  cross-section `{x ∈ U | μ(x) ∈ 𝔪°}` of a `T`-invariant set `U`.
* `TauCeti.IsRootPlaneDecomposition.crossSectionSubtype`: its inclusion into `M`, equivariant
  along the inclusion `T → G`.
* `TauCeti.IsRootPlaneDecomposition.crossSectionSubtypeVal`: the inclusion of the cross-section
  into `M`, as a `T`-equivariant map.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `apply_coe_smul_crossSection`: the action of `T` on the cross-section preserves `μ`.
* `continuousSMul_crossSection`: `T` acts continuously on the cross-section.
* `forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero`: the cross-section is
  regular when `μ` takes values `B p` at regular points `p ∈ t` on it.
* `contMDiffSMul_crossSection`: `T` acts smoothly on the cross-section.
* `hamiltonianTorusData_crossSection`: the cross-section carries Hamiltonian torus data.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Module (Dual finrank)
open Set
open scoped Manifold ContDiff IsMulCommutative

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}

open Lie

/-! ### The torus action on a cross-section -/

section Action

variable {M : Type*} [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (hD : IsRootPlaneDecomposition B t α F J)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  (hα : ∀ i, α i ≠ 0)
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))

/-- **The torus action on a cross-section.** If the set `U` is invariant under the torus `T`, then
so is the cross-section `{x ∈ U | μ(x) ∈ 𝔪°}`, where `𝔪 = ⨆ i, F i` is the sum of the root planes,
and `T` acts on it by `g • y = (g : G) • y`. -/
@[instance_reducible]
def crossSectionMulAction (U : Set M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U) :
    MulAction T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} where
  smul g y := ⟨(g : G) • (y : M), hU g g.property y y.property.1, by
    rw [hμ, Representation.mem_stabilizer.mp
      (le_stabilizer_coadjointRepresentation_of_mem_dualAnnihilator ht hD hB hsep hα
        y.property.2 g.property)]
    exact y.property.2⟩
  one_smul y := Subtype.ext (one_smul G (y : M))
  mul_smul g h y := Subtype.ext (mul_smul (g : G) (h : G) (y : M))

variable (U : Set M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)

/-- The torus acts on the cross-section as it acts on `M`. -/
@[simp]
theorem coe_smul_crossSection (g : T)
    (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) :
    letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
    ((g • y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) : M) = (g : G) • (y : M) :=
  (rfl)

/-- The torus action on the cross-section preserves the values of `μ`. -/
theorem apply_coe_smul_crossSection (g : T)
    (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) :
    letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
    μ ((g • y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) : M) = μ y := by
  rw [coe_smul_crossSection, hμ]
  exact Representation.mem_stabilizer.mp
    (le_stabilizer_coadjointRepresentation_of_mem_dualAnnihilator ht hD hB hsep hα
      y.property.2 g.property)

/-- If `G` acts continuously on `M`, then the torus acts continuously on the cross-section. -/
theorem continuousSMul_crossSection [TopologicalSpace M] [ContinuousSMul G M] :
    letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
    ContinuousSMul T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} :=
  letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
  ⟨continuous_induced_rng.mpr <| ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp continuous_snd)).congr fun q ↦
      (coe_smul_crossSection hD hB hsep ht hα hμ U hU q.1 q.2).symm⟩

/-- **The inclusion of a cross-section** `{x ∈ U | μ(x) ∈ 𝔪°}` into `M`, equivariant along the
inclusion `T → G` for the action `TauCeti.IsRootPlaneDecomposition.crossSectionMulAction`. -/
def crossSectionSubtype :
    letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
    {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} →ₑ[((↑) : T → G)] M :=
  letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
  { toFun := Subtype.val
    map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem coe_crossSectionSubtype :
    ⇑(hD.crossSectionSubtype hB hsep ht hα hμ U hU) = Subtype.val :=
  (rfl)

/-- **The inclusion of a cross-section**, as a `T`-equivariant map from the cross-section
`{x ∈ U | μ(x) ∈ 𝔪°}` of a `T`-invariant set `U`, with the action of
`TauCeti.IsRootPlaneDecomposition.crossSectionMulAction`, into `M`. -/
def crossSectionSubtypeVal :
    letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
    {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} →ₑ[((↑) : T → G)] M :=
  letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
  { toFun := Subtype.val
    map_smul' := hD.coe_smul_crossSection hB hsep ht hα hμ U hU }

/-- The inclusion of a cross-section is `Subtype.val`. -/
@[simp]
theorem coe_crossSectionSubtypeVal :
    ⇑(hD.crossSectionSubtypeVal hB hsep ht hα hμ U hU) = Subtype.val :=
  (rfl)

end Action

/-! ### Regularity of the cross-section over regular covectors -/

section Regular

variable [CompleteSpace E] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

omit [I.Boundaryless] [T2Space G] in
/-- **The cross-section over regular covectors is regular.** If `σ` is nondegenerate and every
point `x` of the cross-section `{x ∈ U | μ x ∈ 𝔪°}` has `μ x = B p` for a regular point `p ∈ t`,
`α_i(p) ≠ 0` for every `i`, then `v ↦ dμ_x(v)|_𝔪` is surjective at every point of the
cross-section, so that it carries the submanifold structure
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. -/
theorem forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero
    (h : σ.IsEquivariantMomentMap μ) (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hσn : σ.IsNondegenerate) (U : TopologicalSpace.Opens M)
    (hp : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator → ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0) :
    ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator →
      Function.Surjective ((⨆ i, F i).dualRestrict ∘ₗ h.differential x) :=
  h.forall_surjective_dualRestrict_comp_differential hσn (fun x _ _ ↦ h.momentCocycle_eq_zero x)
    (hD.forall_eq_zero_of_forall_apply_lie_eq_zero
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hp)

end Regular

/-! ### Hamiltonian torus data on the cross-section -/

section Hamiltonian

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ)
  (hD : IsRootPlaneDecomposition B t α F J)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  (hα : ∀ i, α i ≠ 0) (U : TopologicalSpace.Opens M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)
  {n : ℕ}
  (hreg : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator →
    Function.Surjective ((⨆ i, F i).dualRestrict ∘ₗ h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (⨆ i, F i : Submodule ℝ (GroupLieAlgebra I G)) = n)
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [ChartedSpace HT T]
  (hTs : ContMDiff IT I ∞ (Subtype.val : T → G))

include hTs in
/-- **The torus acts smoothly on the cross-section.** For a manifold structure on `T` whose
inclusion into `G` is smooth, such as its closed-subgroup Lie group structure, and the submanifold
structure of the cross-section `{x ∈ U | μ(x) ∈ 𝔪°}` of a `T`-invariant open set `U`, the action of
`T` on the cross-section is smooth. -/
theorem contMDiffSMul_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    letI := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
    ContMDiffSMul IT 𝓘(ℝ, Fin n → ℝ) ∞ T
      {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} :=
  letI := h.crossSectionChartedSpace hreg hn
  letI := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
  (h.isSmoothEmbedding_coe_crossSection hreg hn).contMDiffSMul hTs fun _ _ ↦ rfl

include hTs in
/-- **Hamiltonian torus data on the cross-section.** Let `T` preserve `σ`, and give `T` a Lie
group structure whose inclusion `ι : T → G` is smooth. Then the cross-section
`Y = {x ∈ U | μ(x) ∈ 𝔪°}` of a `T`-invariant open set `U`, with its submanifold structure, the
restricted form `σ|_Y` and the action of `T`, carries Hamiltonian torus data with moment map
`y ↦ μ(y) ∘ dι`, where `dι` is the differential of `ι` at the identity. -/
theorem hamiltonianTorusData_crossSection [CompleteSpace ET] [LieGroup IT (minSmoothness ℝ 3) T]
    (hσ : ∀ g ∈ T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.crossSectionChartedSpace hreg hn
    letI := h.isManifold_crossSection hreg hn
    letI := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
    letI := hD.contMDiffSMul_crossSection h hB hsep ht hα U hU hreg hn hTs
    SmoothTwoForm.HamiltonianTorusData
      (SmoothForm.mpullback (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} → M)
        (h.contMDiff_coe_crossSection hreg hn) σ) fun y ↦
        (μ y).comp (T.subtype.groupLieAlgebraMap IT I).toLinearMap := by
  let := h.crossSectionChartedSpace hreg hn
  let := h.isManifold_crossSection hreg hn
  let := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
  let := hD.contMDiffSMul_crossSection h hB hsep ht hα U hU hreg hn hTs
  -- The torus acts smoothly on `M` through the inclusion into `G`.
  let : ContMDiffSMul IT I' ∞ T M := MulAction.contMDiffSMul_compHom (f := T.subtype) hTs
  have hM : σ.HamiltonianTorusData fun x ↦
      (μ x).comp (T.subtype.groupLieAlgebraMap IT I).toLinearMap :=
    { toIsEquivariantMomentMap := h.comp_subtype (hTs.mdifferentiableAt (by simp))
      mpullback_smul := fun g ↦ hσ g g.property }
  exact hM.mpullback (h.contMDiff_coe_crossSection hreg hn) fun _ _ ↦ rfl

end Hamiltonian

end TauCeti.IsRootPlaneDecomposition
