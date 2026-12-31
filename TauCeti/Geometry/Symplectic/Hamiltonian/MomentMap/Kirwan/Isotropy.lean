/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Face

import TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

/-!
# Isotropy over a face of the Weyl chamber

Let a compact connected Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form
`σ`, with equivariant momentum map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant form
`B` with trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i`, and a
regular `X ∈ t`, with closed Weyl chamber `C` and chamber map `μ₊ : M → C`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`).

Let `τ` be the principal face of `C`, the smallest face containing the image of `μ₊`, and let `W_τ`
be the open chamber of the roots not vanishing on `τ`, so that `C ∩ W_τ` is the open star of `τ`. A
theorem of Lerman, Meinrenken, Tolman and Woodward says that on the cross-section `μ⁻¹(B(C ∩ W_τ))`
over this open star, the derived algebra `⁅𝔤_τ, 𝔤_τ⁆` of the coadjoint stabilizer of the face acts
trivially, so that `μ⁻¹(B(C ∩ W_τ))` is a Hamiltonian space for a torus. It contains the principal
cross-section `μ⁻¹(B(C°))` over the open chamber, studied in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`. This file proves the
infinitesimal form of the theorem.

* **Locally.** Let `p ∈ C`, let `z ∈ M` with `μ z = B p`, and suppose that near `z` every root
  vanishing at `p` vanishes at `μ₊ y`. Then for `ξ, η` in the stabilizer `𝔤_{B p}` of `B p`, the
  generator of `⁅ξ, η⁆` vanishes at `z`
  (`TauCeti.IsRootPlaneDecomposition.lie_mem_isotropy_of_eventually_apply_eq_zero`).
* **Over the open star of a face.** Let `p ∈ t`, and let `W_p` be the open chamber of the roots not
  vanishing at `p`. If the roots vanishing at `p` vanish at every value of `μ₊` in `W_p`, as they
  do for `p` in the relative interior of the principal face, then the generators of
  `⁅𝔤_{B p}, 𝔤_{B p}⁆` vanish at every point `z` with `μ z = B q` for a point `q ∈ C ∩ W_p`
  (`TauCeti.IsRootPlaneDecomposition.lie_mem_isotropy_of_apply_eq_zero`).

**The argument.** Let `𝔪_p` be the image of `ad p`. Near `z` the cross-section
`Y = {y | μ y ∈ 𝔪_p°}` lies over the face of `p`: `μ y = B (μ₊ y)` there
(`TauCeti.IsRootPlaneDecomposition.exists_opens_forall_apply_eq_chamberMap`). Every root vanishing
at `p` vanishes at `μ₊ y`, so `𝔤_{B p}` stabilizes `B (μ₊ y)`
(`TauCeti.IsRootPlaneDecomposition.lieAnnihilator_le_lieAnnihilator`), and the component of `μ`
along `⁅ξ, η⁆` vanishes on `Y` near `z`: `B q ⁅ξ, η⁆ = 0` whenever `ξ` stabilizes `B q`. If `ζ`
lies in the coadjoint stabilizer of `μ z` and the component of `μ` along `ζ` is constant on `Y`
near `z`, then the generator of `ζ` vanishes at `z`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_isotropy_of_eventually_apply_eq`).

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `lie_mem_isotropy_of_eventually_apply_eq_zero`: at a point `z` with `μ z = B p` near which the
  chamber map stays on the face of `p`, the generators of `⁅𝔤_{B p}, 𝔤_{B p}⁆` vanish.
* `lie_mem_isotropy_of_apply_eq_zero`: the same at every point `z` with `μ z = B q` for
  `q ∈ C ∩ W_p`, when the roots vanishing at `p` vanish at every value of `μ₊` in `W_p`, as for `p`
  in the relative interior of the principal face.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Theorem 3.7 and Remark 3.10 (arXiv:dg-ga/9603015) (the principal
  cross-section; Remark 3.10 records that the proof of Theorem 3.7 shows the semisimple part of
  the stabilizer of the principal wall acts trivially on it).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
-/

public section

noncomputable section

open Module (Dual finrank)
open Set Filter Topology
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

-- Use the module topology on the algebraic dual in the chamber-map continuity lemmas.
private local instance : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _

private local instance : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩

variable [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}

include hD hT hB hsep hF ht hX in
/-- **The derived algebra of a face stabilizer acts trivially at a point over the face.** Let a
compact connected Lie group `G` act smoothly on `M` with equivariant momentum map `μ` for a
nondegenerate two-form, and let `μ₊` be its chamber map for a maximal torus `T`. Let `p` be a point
of the closed chamber, let `μ z = B p`, and suppose that near `z` every root vanishing at `p`
vanishes at `μ₊ y`. Then for `ξ, η` in the coadjoint stabilizer of `B p`, the generator of `⁅ξ, η⁆`
vanishes at `z`. -/
theorem lie_mem_isotropy_of_eventually_apply_eq_zero (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t} (hp : p ∈ closedChamber α X) {z : M} (hz : μ z = B p)
    (hface : ∀ᶠ y in 𝓝 z, ∀ i, α i p = 0 →
      α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0)
    {ξ η : GroupLieAlgebra I G} (hξ : ξ ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (B p))
    (hη : η ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (B p)) :
    ⁅ξ, η⁆ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy z := by
  have hBL := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  obtain ⟨N, hzN, -, -, hNμ⟩ :=
    hD.exists_opens_forall_apply_eq_chamberMap hT hB hsep hF ht hX h hσ hp hz hface
  have hzK := h.toIsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq
    hD hBL (fun _ hi ↦ hi) hz
  -- `B q` vanishes on `⁅ξ, η⁆` for every `q` on the face of `p`, since `ξ` stabilizes `B q`.
  have hvan {q : t} (hpq : ∀ i, α i p = 0 → α i q = 0) : B q ⁅ξ, η⁆ = 0 := by
    rw [← Module.Dual.kirillovForm_apply]
    exact Module.Dual.kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_left _
      (hD.lieAnnihilator_le_lieAnnihilator hBL hpq hξ) η
  refine h.toIsMomentMap.mem_isotropy_of_eventually_apply_eq hσ
    (fun x _ _ ↦ h.momentCocycle_eq_zero x) (z := ⟨z, hzK⟩)
    (hz ▸ LieSubalgebra.lie_mem _ hξ hη) ?_
  have hc := continuous_subtypeVal.tendsto
    (⟨z, hzK⟩ : {x : M // x ∈ h.kirillovOpens _ ∧ μ x ∈ Submodule.dualAnnihilator _})
  filter_upwards [hc.eventually (N.isOpen.mem_nhds hzN), hc.eventually hface] with y hyN hy
  rw [hNμ y hyN y.property.2, hvan hy, hz, hvan fun _ hi ↦ hi]

include hD hT hB hsep hF ht hX in
/-- **The derived algebra of a face stabilizer acts trivially on the cross-section over the open
star of the face.** Let a compact connected Lie group `G` act smoothly on `M` with equivariant
momentum map `μ` for a nondegenerate two-form, and let `μ₊` be its chamber map for a maximal torus
`T`. Let `p ∈ t`, and let `W_p` be the open chamber of the roots not vanishing at `p`. Suppose that
the roots vanishing at `p` vanish at every value of `μ₊` in `W_p`, as they do for `p` in the
relative interior of the principal face. Then for `ξ, η` in the coadjoint stabilizer of `B p`, the
generator of `⁅ξ, η⁆` vanishes at every point `z` with `μ z = B q` for a point `q` of the closed
chamber in `W_p`. -/
theorem lie_mem_isotropy_of_apply_eq_zero (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t}
    (hface : ∀ y, ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X →
      ∀ i, α i p = 0 → α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0)
    {q : t} (hq : q ∈ closedChamber α X) (hqp : q ∈ openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X)
    {z : M} (hz : μ z = B q) {ξ η : GroupLieAlgebra I G}
    (hξ : ξ ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (B p))
    (hη : η ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (B p)) :
    ⁅ξ, η⁆ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy z := by
  have hBL := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  have hzq : ((hD.chamberMap hT hB hsep hF ht hX μ z : closedChamber α X) : t) = q :=
    congrArg Subtype.val (hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hq hz)
  have hzW : ((hD.chamberMap hT hB hsep hF ht hX μ z : closedChamber α X) : t) ∈
      openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X := hzq ▸ hqp
  -- Near `z` the chamber map stays on the face of `q`, and by `hface` at `z` every root vanishing
  -- at `p` vanishes at `q`.
  have hface' :=
    hD.eventually_forall_apply_eq_zero_of_mem_openChamber hT hB hsep hF ht hX h hface hzW
  rw [hzq] at hface'
  have hpq (i : ι) (hi : α i p = 0) : α i q = 0 := hzq ▸ hface z hzW i hi
  exact hD.lie_mem_isotropy_of_eventually_apply_eq_zero hT hB hsep hF ht hX h hσ hq hz hface'
    (hD.lieAnnihilator_le_lieAnnihilator hBL hpq hξ)
    (hD.lieAnnihilator_le_lieAnnihilator hBL hpq hη)

end TauCeti.IsRootPlaneDecomposition
