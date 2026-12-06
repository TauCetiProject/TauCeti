/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.TorusAction
import TauCeti.Geometry.Lie.Adjoint.InvariantForm

/-!
# The symplectic cross-section `{x ∈ U | μ x ∈ 𝔪°}` over the open Weyl chamber

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i` and `𝔪 = ⨆ i, F_i`. Let `G` act smoothly on
a manifold `M` with a nondegenerate two-form `σ` and a coadjoint-equivariant moment map
`μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). For a set `U ⊆ M`, the torus `T`
acts on the cross-section `Y = {x ∈ U | μ(x) ∈ 𝔪°}` when `U` is `T`-invariant. For open
`T`-invariant `U`, if the cross-section is regular, `T` preserves `σ` and `T` has a Lie group
structure with smooth inclusion into `G`, the cross-section carries Hamiltonian torus data
(`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.TorusAction`). Fix `X ∈ t` at
which no root vanishes, with open Weyl chamber `C°`, and let `μ₊` be the chamber map
(`TauCeti.IsRootPlaneDecomposition.chamberMap`). This file treats the part of `M` over `C°`.

* **Regularity over the open chamber.** When `μ₊` sends the open set `U` into `C°`, as it does for
  `U = μ₊⁻¹(C°)`, every point of `Y` has `μ(y) = B p` for a regular `p ∈ t`
  (`TauCeti.IsRootPlaneDecomposition.exists_eq_and_forall_apply_ne_zero_of_chamberMap`, in
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`), so `Y` is regular
  (`forall_surjective_dualRestrict_comp_differential_of_chamberMap`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`), so a symplectic submanifold and, under the hypotheses
  above, carries Hamiltonian torus data.
* **The stabilizer comparison.** At every point `y` of `Y` with `μ₊(y) ∈ C°`, the stabilizer of
  `y` in `G` lies in `T` (`TauCeti.IsRootPlaneDecomposition.stabilizer_le_of_apply_eq`, in
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`). So it is the
  stabilizer of `y` for the action of `T` on `Y`
  (`TauCeti.IsRootPlaneDecomposition.map_subtype_stabilizer_crossSection`).

Over `U = μ₊⁻¹(C°)` the cross-section `Y` contains the principal cross-section
`μ⁻¹(B(C°))` of `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection` as the
part where `μ(y) = B p` with `p` in `C°` itself; the other points of `Y` have `p` in other open
Weyl chambers. This is the input for deducing Kirwan's convexity theorem for `G` from the
convexity theorem for `T` on such cross-sections.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero`: the cross-section is
  regular when `μ` takes values `B p` at regular points `p ∈ t` on it.
* `forall_surjective_dualRestrict_comp_differential_of_chamberMap`: over the open chamber the
  cross-section is regular, hence a symplectic submanifold carrying Hamiltonian torus data.
* `map_subtype_stabilizer_crossSection`: the stabilizer comparison.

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
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}

open Lie

/-! ### The cross-section over the open Weyl chamber -/

section Chamber

variable [CompactSpace G] [ConnectedSpace G] (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)

variable {M : Type*} [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
  (U : Set M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)

include hD hT hB hsep hF ht hX in
/-- **The stabilizers of the torus action on the cross-section.** At a point `y` of the
cross-section `{x ∈ U | μ(x) ∈ 𝔪°}` whose chamber map lies in the open Weyl chamber, the stabilizer
of `y` for the action of `T` is, inside `G`, the whole stabilizer of `y` in `G`. -/
theorem map_subtype_stabilizer_crossSection
    (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator})
    (hy : ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈ openChamber α X) :
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
    (MulAction.stabilizer T y).map T.subtype = MulAction.stabilizer G (y : M) := by
  let := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
  obtain ⟨p, hp, hreg⟩ :=
    hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX hy y.property.2
  have hle := hD.stabilizer_le_of_apply_eq hT.isTorus hB hsep
    (fun i ↦ Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)) ht hμ hp hreg
  ext g
  refine ⟨?_, fun hg ↦ ⟨⟨g, hle hg⟩, ?_, rfl⟩⟩
  · rintro ⟨k, hk, rfl⟩
    exact (hD.coe_smul_crossSection hB hsep ht _ hμ U hU k y).symm.trans
      (congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hk))
  · exact MulAction.mem_stabilizer_iff.mpr (Subtype.ext
      ((hD.coe_smul_crossSection hB hsep ht _ hμ U hU _ y).trans
        (MulAction.mem_stabilizer_iff.mp hg)))

end Chamber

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

/-! ### Regularity of the cross-section over the open Weyl chamber -/

section ChamberRegular

variable [CompactSpace G] [ConnectedSpace G] [CompleteSpace E] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ) (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) (hσn : σ.IsNondegenerate) (U : TopologicalSpace.Opens M)
  (hUc : ∀ x ∈ U,
    ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X)

omit [I'.Boundaryless] in
include hD hT hB hsep hF ht hX hσn hUc in
/-- **The cross-section over the open chamber is regular.** If the chamber map sends the open set
`U` into the open Weyl chamber of `X`, and `σ` is nondegenerate, then `v ↦ dμ_x(v)|_𝔪` is
surjective at every point of the cross-section `{x ∈ U | μ(x) ∈ 𝔪°}`, so that the cross-section
is a symplectic submanifold
(`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`, in the
namespace `TauCeti.SmoothTwoForm.IsMomentMap`) and, when `U` is `T`-invariant, `T` preserves `σ`
and `T` has a Lie group structure with smooth inclusion into `G`, carries Hamiltonian torus data
(`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`). This applies to
`U = μ₊⁻¹(C°)` itself, which is open
(`TauCeti.IsRootPlaneDecomposition.isOpen_setOf_chamberMap_mem_openChamber`) and `G`-invariant. -/
theorem forall_surjective_dualRestrict_comp_differential_of_chamberMap :
    ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator →
      Function.Surjective ((⨆ i, F i).dualRestrict ∘ₗ h.differential x) :=
  hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U
    fun x hx hxμ ↦
      hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX (hUc x hx) hxμ

end ChamberRegular

end TauCeti.IsRootPlaneDecomposition
