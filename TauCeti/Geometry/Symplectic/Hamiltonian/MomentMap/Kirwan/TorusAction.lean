/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Submanifold
public import TauCeti.Geometry.Manifold.GroupAction.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType

/-!
# The torus action on the principal cross-section

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i` and `𝔪 = ⨆ i, F_i`. Let `G` act smoothly on
a manifold `M` with a nondegenerate two-form `σ` and a coadjoint-equivariant moment map
`μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). For an open set `U ⊆ M`, the
cross-section `Y = {x ∈ U | μ(x) ∈ 𝔪°}` is an embedded symplectic submanifold as soon as `μ(x)` is
the covector of a regular point of `t` at each of its points
(`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). This file shows that the torus `T` acts on it, and that `Y`
is then a Hamiltonian `T`-space. Kirwan's convexity theorem for `G` is deduced from the convexity
theorem for `T` on such cross-sections.

* **Covectors vanishing on the root planes.** When no root vanishes, the root planes are
  `B`-orthogonal to `t`, so `B` carries `t` into `𝔪°`. Conversely every covector vanishing on `𝔪`
  is `B p` for some `p ∈ t` (`TauCeti.IsRootPlaneDecomposition.exists_eq_of_mem_dualAnnihilator`).
  So the values of `μ` on `Y` are covectors `B p` with `p ∈ t`, which `T` fixes, and
  `μ (g • y) = μ y` for `g ∈ T` and `y ∈ Y`
  (`TauCeti.IsRootPlaneDecomposition.apply_smul_eq_of_mem_dualAnnihilator`).
* **The action.** If `U` is `T`-invariant, then so is `Y`, and `T` acts on it
  (`TauCeti.IsRootPlaneDecomposition.crossSectionMulAction`). For a Lie group structure on `T`
  whose inclusion into `G` is smooth, the action is smooth for the submanifold structure of `Y`
  (`TauCeti.IsRootPlaneDecomposition.contMDiffSMul_crossSection`).
* **The Hamiltonian torus action.** If `T` preserves `σ`, the restriction `x ↦ μ(x) ∘ dι` of `μ`
  along the differential `dι` of the inclusion `ι : T → G` is a moment map of the action of `T`
  on `M`, invariant since `T` is commutative, and pulling back along the `T`-equivariant inclusion
  of `Y` makes `Y` a Hamiltonian `T`-space, with form `σ|_Y` and moment map `y ↦ μ(y) ∘ dι`
  (`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`).
* **Regularity over the open chamber.** Fix `X ∈ t` at which no root vanishes, with open Weyl
  chamber `C°`, and let `μ₊` be the chamber map
  (`TauCeti.IsRootPlaneDecomposition.chamberMap`). If `B p` and `B q` lie in one coadjoint orbit,
  with `p, q ∈ t` and `q` regular, then `p` is regular
  (`TauCeti.IsRootPlaneDecomposition.apply_ne_zero_of_orbitRel_coadjointRepresentation`): the
  coadjoint stabilizer of `B p` contains `T` and is conjugate to that of `B q`, which is `T`, so
  by maximality it is `T`. Hence, when `μ₊` sends `U` into `C°`, as it does `U = μ₊⁻¹(C°)`, every
  point of `Y` has `μ(y) = B p` for a regular `p ∈ t`
  (`TauCeti.IsRootPlaneDecomposition.exists_eq_and_forall_apply_ne_zero_of_chamberMap`), so `Y` is
  regular (`forall_surjective_dualRestrict_comp_differential_of_chamberMap`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`), so a symplectic submanifold and, for `T`-invariant `U`, a
  Hamiltonian `T`-space.
* **The stabilizer comparison.** At every point `y` of `Y` with `μ(y) = B p`, `p` regular, the
  stabilizer of `y` in `G` lies in `T`
  (`TauCeti.IsRootPlaneDecomposition.stabilizer_le_of_apply_eq`), so it is the stabilizer of `y`
  for the action of `T` on `Y`
  (`TauCeti.IsRootPlaneDecomposition.map_subtype_stabilizer_crossSection`).

Over `U = μ₊⁻¹(C°)` the cross-section `Y` contains the principal cross-section
`μ⁻¹(B(C°))` of `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection` as the
part where `μ(y) = B p` with `p` in `C°` itself; the other points of `Y` have `p` in other open
Weyl chambers.

## Main definitions

* `TauCeti.IsRootPlaneDecomposition.crossSectionMulAction`: the action of `T` on the
  cross-section `{x ∈ U | μ(x) ∈ 𝔪°}` of a `T`-invariant open set `U`.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `apply_smul_eq_of_mem_dualAnnihilator`: `T` fixes the values of `μ` on the cross-section.
* `contMDiffSMul_crossSection`: `T` acts smoothly on the cross-section.
* `hamiltonianTorusData_crossSection`: the cross-section is a Hamiltonian `T`-space.
* `apply_ne_zero_of_orbitRel_coadjointRepresentation`: regularity is constant on the points of `t`
  whose covectors lie in one coadjoint orbit.
* `exists_eq_and_forall_apply_ne_zero_of_chamberMap`: over the open chamber the values of `μ` on
  the cross-section are regular covectors.
* `forall_surjective_dualRestrict_comp_differential_of_chamberMap`: over the open chamber the
  cross-section is regular, hence a symplectic submanifold and a Hamiltonian `T`-space.
* `stabilizer_le_of_apply_eq`, `map_subtype_stabilizer_crossSection`: the stabilizer comparison.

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

/-! ### Regularity along coadjoint orbits -/

section Regular

variable [CompactSpace G] [ConnectedSpace G] (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)

include hD hT hB hsep hF ht in
/-- **Regularity is constant along coadjoint orbits in `t`.** If the covectors `B p` and `B q` of
two points `p, q ∈ t` lie in one coadjoint orbit and no root vanishes at `q`, then no root
vanishes at `p`: the stabilizer of `B p` contains `T` and is conjugate to the stabilizer `T` of
`B q`, so by maximality of `T` it is `T`. -/
theorem apply_ne_zero_of_orbitRel_coadjointRepresentation {p q : t} (hq : ∀ i, α i q ≠ 0)
    (hpq : (coadjointRepresentation ℝ I G).orbitRel (B p) (B q)) (i : ι) : α i p ≠ 0 := by
  have hV (i : ι) : F i ≠ ⊥ := fun h ↦ by
    have := hF i
    rw [Submodule.finrank_eq_zero.mpr h] at this
    omega
  have hα (i : ι) : α i ≠ 0 := fun h ↦ hq i (by simp [h])
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hstab := hD.stabilizer_coadjointRepresentation_apply_eq_iff hT.isTorus ht hB hsep hα hV
  obtain ⟨g, hg⟩ := (Representation.orbitRel_apply _).mp hpq
  -- The stabilizer of `B p = Ad*_g (B q)` is the conjugate of `T` by `g`.
  have hconj : (coadjointRepresentation ℝ I G).stabilizer (B p) =
      T.map (MulAut.conj g).toMonoidHom := by
    rw [← hg, Representation.stabilizer_conj, (hstab q).mpr hq]
    -- `stabilizer_conj` maps along the coercion of `MulAut.conj g` to a monoid hom, which is
    -- `(MulAut.conj g).toMonoidHom` by definition.
    rfl
  have hle := le_stabilizer_coadjointRepresentation_apply hB ht p
  rw [hconj] at hle
  have heq := hT.eq_of_le (hT.map_conj g).isTorus hle
  rw [← heq] at hconj
  exact (hstab p).mp hconj i

end Regular

/-! ### The torus action on a cross-section -/

section Action

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (hD : IsRootPlaneDecomposition B t α F J)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  (hα : ∀ i, α i ≠ 0)
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))

omit [TopologicalSpace M] in
include hD hB hsep ht hα hμ in
/-- **The torus fixes the values of `μ` on the cross-section.** If `μ x` vanishes on the root
planes, then `μ (g • x) = μ x` for every `g ∈ T`, since `μ x` is the covector of a point of `t`. -/
theorem apply_smul_eq_of_mem_dualAnnihilator {g : G} (hg : g ∈ T) {x : M}
    (hx : μ x ∈ (⨆ i, F i).dualAnnihilator) : μ (g • x) = μ x := by
  obtain ⟨p, hp⟩ := hD.exists_eq_of_mem_dualAnnihilator
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hα hx
  exact apply_smul_eq_of_mem_torus hB ht hμ hg hp

/-- **The torus action on a cross-section.** If the open set `U` is invariant under the maximal
torus `T`, then so is the cross-section `{x ∈ U | μ(x) ∈ 𝔪°}`, where `𝔪 = ⨆ i, F i` is the sum of
the root planes, and `T` acts on it by `g • y = (g : G) • y`. -/
@[instance_reducible]
def crossSectionMulAction (U : TopologicalSpace.Opens M)
    (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U) :
    MulAction T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} where
  smul g y := ⟨(g : G) • (y : M), hU g g.property y y.property.1,
    (hD.apply_smul_eq_of_mem_dualAnnihilator hB hsep ht hα hμ g.property y.property.2).symm ▸
      y.property.2⟩
  one_smul y := Subtype.ext (one_smul G (y : M))
  mul_smul g h y := Subtype.ext (mul_smul (g : G) (h : G) (y : M))

variable (U : TopologicalSpace.Opens M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)

/-- The torus acts on the cross-section as it acts on `M`. -/
@[simp]
theorem coe_smul_crossSection (g : T)
    (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) :
    letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
    ((g • y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) : M) = (g : G) • (y : M) :=
  (rfl)

end Action

/-! ### The cross-section as a Hamiltonian torus space -/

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
/-- **The cross-section is a Hamiltonian torus space.** Let `T` preserve `σ`, and give `T` a Lie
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
  let : ContMDiffSMul IT I' ∞ T M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞) (G := G) (M := M)).comp
      (hTs.prodMap (contMDiff_id (I := I') (M := M)))⟩
  have hM : σ.HamiltonianTorusData fun x ↦
      (μ x).comp (T.subtype.groupLieAlgebraMap IT I).toLinearMap :=
    { toIsEquivariantMomentMap := h.comp_subtype (hTs.mdifferentiableAt (by simp))
      mpullback_smul := fun g ↦ hσ g g.property }
  exact hM.mpullback (h.contMDiff_coe_crossSection hreg hn) fun _ _ ↦ rfl

end Hamiltonian

/-! ### The cross-section over the open Weyl chamber -/

section Chamber

variable [CompactSpace G] [ConnectedSpace G] (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)

include hD hT hB hsep hF ht hX in
/-- **Regular values on the cross-section over the open chamber.** If the chamber map sends `x`
into the open Weyl chamber of `X` and `μ x` vanishes on the root planes, then `μ x` is the
covector `B p` of a point `p ∈ t` at which no root vanishes. -/
theorem exists_eq_and_forall_apply_ne_zero_of_chamberMap {M : Type*}
    {μ : M → Dual ℝ (GroupLieAlgebra I G)} {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X)
    (hxμ : μ x ∈ (⨆ i, F i).dualAnnihilator) :
    ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0 := by
  have hα (i : ι) : α i ≠ 0 := fun h ↦ hX i (by simp [h])
  obtain ⟨p, hp⟩ := hD.exists_eq_of_mem_dualAnnihilator
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hα hxμ
  refine ⟨p, hp, hD.apply_ne_zero_of_orbitRel_coadjointRepresentation hT hB hsep hF ht
    (apply_ne_zero_of_mem_openChamber hx) ?_⟩
  rw [← hp]
  exact hD.orbitRel_chamberMap hT hB hsep hF ht hX x

include hD hT hB hsep hF ht in
/-- **The stabilizer comparison.** For a coadjoint-equivariant map `μ`, if `μ y = B p` for a point
`p ∈ t` at which no root vanishes, then the stabilizer of `y` in `G` lies in `T`: it fixes `B p`,
whose coadjoint stabilizer is `T`. -/
theorem stabilizer_le_of_apply_eq {M : Type*} [MulAction G M]
    {μ : M → Dual ℝ (GroupLieAlgebra I G)}
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {y : M} {p : t}
    (hy : μ y = B p) (hp : ∀ i, α i p ≠ 0) : MulAction.stabilizer G y ≤ T := fun g hg ↦
  -- `p` lies in its own open chamber, and `g` keeps the value `B p` of `μ` at `y`.
  hD.mem_torus_of_mem_openChamber_of_apply_smul_eq hT hB hsep hF ht hp hμ
    (self_mem_openChamber_iff.mpr hp) (openChamber_subset_closedChamber
      (self_mem_openChamber_iff.mpr hp)) hy (by rw [MulAction.mem_stabilizer_iff.mp hg, hy])

variable {M : Type*} [TopologicalSpace M] [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
  (U : TopologicalSpace.Opens M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)

include hD hT hB hsep hF ht hX in
/-- **The stabilizers of the torus action on the cross-section.** At a point `y` of the
cross-section `{x ∈ U | μ(x) ∈ 𝔪°}` whose chamber map lies in the open Weyl chamber, the stabilizer
of `y` for the action of `T` is, inside `G`, the whole stabilizer of `y` in `G`. -/
theorem map_subtype_stabilizer_crossSection
    (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator})
    (hy : ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈ openChamber α X) :
    letI := hD.crossSectionMulAction hB hsep ht (fun i h ↦ hX i (by simp [h])) hμ U hU
    (MulAction.stabilizer T y).map T.subtype = MulAction.stabilizer G (y : M) := by
  let := hD.crossSectionMulAction hB hsep ht (fun i h ↦ hX i (by simp [h])) hμ U hU
  obtain ⟨p, hp, hreg⟩ :=
    hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX hy y.property.2
  have hle := hD.stabilizer_le_of_apply_eq hT hB hsep hF ht hμ hp hreg
  ext g
  refine ⟨?_, fun hg ↦ ⟨⟨g, hle hg⟩, ?_, rfl⟩⟩
  · rintro ⟨k, hk, rfl⟩
    exact congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hk)
  · exact MulAction.mem_stabilizer_iff.mpr (Subtype.ext (MulAction.mem_stabilizer_iff.mp hg))

end Chamber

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
namespace `TauCeti.SmoothTwoForm.IsMomentMap`) and, when `U` is `T`-invariant, a Hamiltonian
`T`-space (`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`). This applies to
`U = μ₊⁻¹(C°)` itself, which is open
(`TauCeti.IsRootPlaneDecomposition.isOpen_setOf_chamberMap_mem_openChamber`) and `G`-invariant. -/
theorem forall_surjective_dualRestrict_comp_differential_of_chamberMap :
    ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator →
      Function.Surjective ((⨆ i, F i).dualRestrict ∘ₗ h.differential x) :=
  h.forall_surjective_dualRestrict_comp_differential hσn (fun x _ _ ↦ h.momentCocycle_eq_zero x)
    (hD.forall_eq_zero_of_forall_apply_lie_eq_zero
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB) fun x hx hxμ ↦
        hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX (hUc x hx) hxμ)

end ChamberRegular

end TauCeti.IsRootPlaneDecomposition
