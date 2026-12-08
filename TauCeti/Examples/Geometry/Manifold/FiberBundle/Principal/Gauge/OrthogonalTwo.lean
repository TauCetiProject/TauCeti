/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.Subgroup.Torus.Stabilizer
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel.LieAlgebra
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Center
public import TauCeti.Topology.Algebra.OrthogonalGroup.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected

/-!
# Checks: the ineffective kernel of the gauge action for the structure group `O(2)`

Let `P → B` be a smooth principal bundle with structure group the orthogonal group `O(2)`, the
unitary subgroup of `GL₂(ℝ)` with its structure of a compact Lie group, over a connected Hausdorff
σ-compact base of positive dimension. Its gauge group acts on the connection forms of `P`, and the
**ineffective kernel** `I_P` of this action
(`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`) is identified, by evaluation at a point `x₀` of
the total space, with the centralizer `C(S)` of the component stabilizer `S` of `x₀`
(`TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`). Its Lie algebra is the space
`H⁰(𝔷_P)` of locally constant sections of the adjoint bundle, identified by evaluation at `x₀`
with the vectors of `𝔬(2)` fixed by the adjoint action of `S`
(`TauCeti.PrincipalBundle.exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff`). This file
computes both for `O(2)`, where the answer depends on the topology of `P` and not only on the group.

**The group `O(2)`.** Its identity component `SO(2)` consists of the matrices of determinant `1`
(`Matrix.GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff`). The rotations commute
with each other, and a reflection does not commute with the quarter turn, so the centralizer
`C = C(SO(2))` of the identity component, the kernel of the adjoint action, is `SO(2)` itself
(`TauCeti.Examples.OrthogonalTwo.mem_centralizer_connectedComponent_one_iff`); it is not all of
`O(2)`, although the Lie algebra `𝔬(2)` is abelian. The centre of `O(2)` is `{1, -1}`
(`TauCeti.Examples.OrthogonalTwo.mem_center_iff`, `TauCeti.Examples.OrthogonalTwo.nat_card_center`),
so it is discrete (`TauCeti.Examples.OrthogonalTwo.discreteTopology_center`), and no nonzero
vector of `𝔬(2)` is fixed by the whole adjoint action
(`TauCeti.Lie.eq_zero_of_forall_adjointContinuousLinearMap_apply_eq_self`): the reflections act on
the one-dimensional `𝔬(2)` nontrivially.

**The two cases.** The component stabilizer `S` contains `SO(2)`, which has index two, so it is
either `SO(2)` or `O(2)` (`Matrix.GeneralLinearGroup.eq_top_or_forall_mem_iff_det_eq_one`), and it
is `O(2)` exactly when the total space of `P` is connected
(`TauCeti.PrincipalBundle.componentStabilizer_eq_top_iff`). Since `SO(2)` is connected, the total
space is connected exactly when the double cover `P / SO(2) → B` is, that is, when the orientation
character of `P` is nontrivial; this reformulation is not formalized here.

* **Connected total space**, such as for an `O(2)`-bundle with nontrivial orientation character:
  `S = O(2)`, and `I_P` is the centre `{±1}` of `O(2)`, a group with two elements
  (`exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_preconnectedSpace`, in the namespace
  `TauCeti.Examples.OrthogonalTwo`, and
  `TauCeti.Examples.OrthogonalTwo.nat_card_gaugeIneffectiveKernel_of_preconnectedSpace`). The local
  system `𝔷_P` has no nonzero parallel section, `H⁰(𝔷_P) = 0`
  (`TauCeti.Examples.OrthogonalTwo.eq_zero_of_isLocallyConstant_of_preconnectedSpace`), so `I_P`
  contains no nonconstant one-parameter group `exp(t ξ)`
  (`forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_eq_zero_of_preconnectedSpace`, in
  the namespace `TauCeti.Examples.OrthogonalTwo`).
* **Disconnected total space**, such as for the trivial bundle `B × O(2)`: `S = SO(2)`, and `I_P`
  is `SO(2)` (`TauCeti.Examples.OrthogonalTwo.gaugeIneffectiveKernelEquivOfNotPreconnectedSpace`),
  its values at `x₀` being the rotations
  (`exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_not_preconnectedSpace`, in the namespace
  `TauCeti.Examples.OrthogonalTwo`). Every vector of `𝔬(2)` is the value at `x₀` of a locally
  constant section of the adjoint bundle, so `H⁰(𝔷_P) = 𝔬(2)`
  (`exists_isAdTensorialForm_isLocallyConstant_apply_eq_of_not_preconnectedSpace`, in the
  namespace `TauCeti.Examples.OrthogonalTwo`).

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J.
  80 (1995), 737–756, §1 (the subgroup of the gauge group acting trivially on connections).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the gauge group and its action on connections).
-/

public section

noncomputable section

open Bundle Matrix MulOpposite
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace TauCeti.Examples.OrthogonalTwo

open TauCeti.Lie TauCeti.PrincipalBundle

-- The Lie group structure of the unitary matrix group is built for the topology of the `L∞`
-- operator norm, which is the entrywise topology by `rfl` (`Matrix.linftyOpTopologicalSpace_eq`).
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The group `O(2)` -/

section Group

/-- **The centralizer of `SO(2)` in `O(2)` is `SO(2)`.** An element of `O(2)` commutes with every
element of the identity component exactly when its determinant is `1`: rotations commute, and an
element commuting with the quarter turn is a rotation. So the kernel `C(SO(2))` of the adjoint
action of `O(2)` does not contain the reflections, although `𝔬(2)` is abelian. -/
theorem mem_centralizer_connectedComponent_one_iff {g : unitarySubgroup (GL (Fin 2) ℝ)} :
    g ∈ Subgroup.centralizer (connectedComponent (1 : unitarySubgroup (GL (Fin 2) ℝ))) ↔
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [Subgroup.mem_centralizer_iff]
  refine ⟨fun h ↦ ?_, fun hg k hk ↦ ?_⟩
  · have hq : unitarySubgroupUnitsEquiv.symm ⟨_, quarterTurn_mem_orthogonalGroup⟩ ∈
        connectedComponent (1 : unitarySubgroup (GL (Fin 2) ℝ)) :=
      GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.2 (by simp [det_fin_two])
    refine det_eq_one_of_mem_orthogonalGroup_fin_two_of_commute
      (GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup.1 g.property) ?_
    have hc := Commute.units_val_iff.2 (Submonoid.commute_coe_coe.2 (h _ hq).symm)
    rwa [coe_unitarySubgroupUnitsEquiv_symm_apply, Unitary.val_toUnits_apply] at hc
  · -- Rotations commute (`Matrix.SpecialOrthogonalGroup.mul_comm_of_le_two`).
    have hk' := GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.1 hk
    let x : specialOrthogonalGroup (Fin 2) ℝ := ⟨_, mem_specialOrthogonalGroup_iff.2
      ⟨GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup.1 k.property, hk'⟩⟩
    let y : specialOrthogonalGroup (Fin 2) ℝ := ⟨_, mem_specialOrthogonalGroup_iff.2
      ⟨GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup.1 g.property, hg⟩⟩
    have hxy := congrArg Subtype.val (SpecialOrthogonalGroup.mul_comm_of_le_two le_rfl x y)
    exact (Submonoid.commute_coe_coe.1 (Commute.units_val_iff.1 hxy)).eq

/-- **The centre of `O(2)` is `{1, -1}`**: a central element commutes with the quarter turn and
with the reflection `!![1, 0; 0, -1]`. -/
theorem mem_center_iff {g : unitarySubgroup (GL (Fin 2) ℝ)} :
    g ∈ Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ)) ↔
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h ↦ ?_, fun hg k ↦ (Submonoid.commute_coe_coe.1 (Commute.units_val_iff.1 ?_)).eq⟩
  · -- `g` commutes with the element of `O(2)` of each orthogonal matrix `A`.
    have hA (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ∈ orthogonalGroup (Fin 2) ℝ) :
        Commute ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) A := by
      have hc := Commute.units_val_iff.2
        (Submonoid.commute_coe_coe.2 (h (unitarySubgroupUnitsEquiv.symm ⟨A, hA⟩)).symm)
      rwa [coe_unitarySubgroupUnitsEquiv_symm_apply, Unitary.val_toUnits_apply] at hc
    exact eq_one_or_eq_neg_one_of_mem_orthogonalGroup_fin_two_of_commute
      (GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup.1 g.property)
      (hA _ quarterTurn_mem_orthogonalGroup) (hA _ reflection_mem_orthogonalGroup)
  · rcases hg with hg | hg <;> rw [hg]
    · exact Commute.one_right _
    · exact (Commute.one_right _).neg_right

/-- **The centre of `O(2)` has two elements**, `1` and `-1`. -/
theorem nat_card_center : Nat.card (Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ))) = 2 := by
  have hneg : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp
  let m : Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ)) :=
    ⟨unitarySubgroupUnitsEquiv.symm ⟨-1, hneg⟩, mem_center_iff.2 (Or.inr (by simp))⟩
  refine Nat.card_eq_two_iff.2 ⟨1, m, fun h ↦ ?_, Set.eq_univ_of_forall fun c ↦ ?_⟩
  · have h' := congrArg (fun c : Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ)) ↦
      (((c : unitarySubgroup (GL (Fin 2) ℝ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    norm_num [m] at h'
  · rcases mem_center_iff.1 c.property with hc | hc
    · exact Or.inl (Subtype.ext (Subtype.ext (Units.ext hc)))
    · exact Or.inr (Set.mem_singleton_iff.2 (Subtype.ext (Subtype.ext (Units.ext hc))))

/-- The centre of `O(2)` is discrete, being finite. So no nonzero vector of `𝔬(2)` is fixed by the
adjoint action of `O(2)` (`TauCeti.Lie.eq_zero_of_forall_adjointContinuousLinearMap_apply_eq_self`):
the reflections act on `𝔬(2)` nontrivially. -/
instance discreteTopology_center :
    DiscreteTopology (Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ))) := by
  have : Finite (Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ))) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card_center]; norm_num)
  infer_instance

/-- **The rotations act trivially on `𝔬(2)`**: a rotation centralizes the identity component, the
kernel of the adjoint action. -/
theorem adjointContinuousLinearMap_eq_id_of_det_eq_one {g : unitarySubgroup (GL (Fin 2) ℝ)}
    (hg : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1) :
    adjointContinuousLinearMap (I := 𝓘(ℝ, Model)) g = ContinuousLinearMap.id ℝ _ :=
  (adjointContinuousLinearMap_eq_id_iff_mem_centralizer_connectedComponent_one g).2
    (mem_centralizer_connectedComponent_one_iff.2 hg)

end Group

/-! ### The ineffective kernel of an `O(2)`-bundle -/

section Bundle

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  [∀ b, MulAction (unitarySubgroup (GL (Fin 2) ℝ))ᵐᵒᵖ (P b)] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)]
  [PrincipalBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  [PreconnectedSpace B]

/-- **The component stabilizer of an `O(2)`-bundle with disconnected total space is `SO(2)`**:
it contains `SO(2)`, so it is `SO(2)` or `O(2)`
(`Matrix.GeneralLinearGroup.eq_top_or_forall_mem_iff_det_eq_one`), and it is all of `O(2)` exactly
when the total space is connected (`TauCeti.PrincipalBundle.componentStabilizer_eq_top_iff`). -/
theorem coe_componentStabilizer_of_not_preconnectedSpace
    [LocallyConnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) :
    (componentStabilizer (unitarySubgroup (GL (Fin 2) ℝ)) x₀ :
      Set (unitarySubgroup (GL (Fin 2) ℝ))) = connectedComponent 1 := by
  -- Elaborated on its own, so that `O(2)` carries the topology of the bundle (that of the `L∞`
  -- operator norm) and not the entrywise one of the next lemma; the two agree by `rfl`.
  have hS :=
    connectedComponent_one_subset_componentStabilizer (G := unitarySubgroup (GL (Fin 2) ℝ)) x₀
  have h := (GeneralLinearGroup.eq_top_or_forall_mem_iff_det_eq_one hS).resolve_left
    fun h ↦ hP ((componentStabilizer_eq_top_iff x₀).1 h)
  exact Set.ext fun g ↦ (h g).trans
    GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.symm

/-- **For a disconnected total space, the centralizer of the component stabilizer is `SO(2)`**:
the component stabilizer is `SO(2)`, which is its own centralizer in `O(2)`. -/
theorem centralizer_componentStabilizer_of_not_preconnectedSpace
    [LocallyConnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) :
    Subgroup.centralizer (componentStabilizer (unitarySubgroup (GL (Fin 2) ℝ)) x₀ :
      Set (unitarySubgroup (GL (Fin 2) ℝ))) =
        Subgroup.connectedComponentOfOne (unitarySubgroup (GL (Fin 2) ℝ)) := by
  rw [coe_componentStabilizer_of_not_preconnectedSpace hP x₀]
  exact SetLike.ext fun c ↦ mem_centralizer_connectedComponent_one_iff.trans
    GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.symm

/-- **For a connected total space, `H⁰(𝔷_P) = 0`**: a locally constant section of the adjoint
bundle vanishes, since its value at a point is fixed by the adjoint action of the component
stabilizer `O(2)`. -/
theorem eq_zero_of_isLocallyConstant_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    {ξ : SmoothForm (IB.prod 𝓘(ℝ, Model))
      (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 0}
    (hξ : IsAdTensorialForm ξ) (hc : IsLocallyConstant fun x ↦ ξ.val x 0) : ξ = 0 := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) with
    hP | ⟨⟨x₀⟩⟩
  · exact Subsingleton.elim _ _
  refine hξ.eq_of_isLocallyConstant_of_apply_eq IsAdTensorialForm.zero hc
    (IsLocallyConstant.const _) (x₀ := x₀) ?_
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  exact Lie.eq_zero_of_forall_adjointContinuousLinearMap_apply_eq_self (I := 𝓘(ℝ, Model)) fun g ↦
    hξ.adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant hc
      (by simp only [componentStabilizer_eq_top, Subgroup.mem_top])

/-- **For a disconnected total space, `H⁰(𝔷_P) = 𝔬(2)`**: every vector of `𝔬(2)` is the value at
`x₀` of a locally constant section of the adjoint bundle, since the component stabilizer `SO(2)`
acts trivially on `𝔬(2)`. -/
theorem exists_isAdTensorialForm_isLocallyConstant_apply_eq_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)
    (X : GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) :
    ∃ ξ : SmoothForm (IB.prod 𝓘(ℝ, Model))
        (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 0,
      IsAdTensorialForm ξ ∧ (IsLocallyConstant fun x ↦ ξ.val x 0) ∧ ξ.val x₀ 0 = X := by
  have := ManifoldTotalSpace.locallyConnectedSpace (unitarySubgroup (GL (Fin 2) ℝ)) P IB
    𝓘(ℝ, Model)
  refine exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff.2 fun s hs ↦ ?_
  have hs' : s ∈ connectedComponent 1 := by
    rw [← coe_componentStabilizer_of_not_preconnectedSpace hP x₀]
    exact hs
  rw [adjointContinuousLinearMap_eq_id_of_det_eq_one
    (GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.1 hs'),
    ContinuousLinearMap.id_apply]

/-! The ineffective kernel itself, over a Hausdorff σ-compact finite-dimensional base of positive
dimension. -/

section PositiveDimension

variable [Nontrivial EB] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]

/-- **For a connected total space, the ineffective kernel takes the values `±1`**: its values at
`x₀` are the centre of `O(2)`. -/
theorem exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    {x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P}
    {c : unitarySubgroup (GL (Fin 2) ℝ)} :
    (∃ u ∈ gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model),
        (u : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P →
          unitarySubgroup (GL (Fin 2) ℝ)) x₀ = c) ↔
      ((c : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨
        ((c : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  rw [exists_mem_gaugeIneffectiveKernel_apply_eq_iff, componentStabilizer_eq_top,
    Subgroup.coe_top, Subgroup.centralizer_univ, mem_center_iff]

/-- **For a connected total space, the ineffective kernel has two elements**: it is isomorphic to
the centre `{±1}` of `O(2)`. -/
theorem nat_card_gaugeIneffectiveKernel_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    [Nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)] :
    Nat.card (gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)) = 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)›
  rw [Nat.card_congr (gaugeIneffectiveKernelEquivCentralizer _ P IB 𝓘(ℝ, Model) x₀).toEquiv,
    componentStabilizer_eq_top, Subgroup.coe_top, Subgroup.centralizer_univ, nat_card_center]

/-- **For a connected total space, the ineffective kernel contains no nonconstant one-parameter
group**: the gauge functions `exp(t ξ)` of a section `ξ` of the adjoint bundle lie in the
ineffective kernel for every `t` only for `ξ = 0`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_eq_zero_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    {ξ : SmoothForm (IB.prod 𝓘(ℝ, Model))
      (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 0}
    (hξ : IsAdTensorialForm ξ) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := 𝓘(ℝ, Model)) (G := unitarySubgroup (GL (Fin 2) ℝ))
        (t • ξ.val x 0 : GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ :
          gaugeGroup (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)) ∈
        gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)) ↔ ξ = 0 := by
  rw [forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant hξ]
  refine ⟨eq_zero_of_isLocallyConstant_of_preconnectedSpace hξ, fun h ↦ ?_⟩
  subst h
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  exact IsLocallyConstant.const _

/-- **For a disconnected total space, the ineffective kernel takes the rotations as values**: its
values at `x₀` are the elements of `SO(2)`. -/
theorem exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    {x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P}
    {c : unitarySubgroup (GL (Fin 2) ℝ)} :
    (∃ u ∈ gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model),
        (u : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P →
          unitarySubgroup (GL (Fin 2) ℝ)) x₀ = c) ↔
      ((c : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  have := ManifoldTotalSpace.locallyConnectedSpace (unitarySubgroup (GL (Fin 2) ℝ)) P IB
    𝓘(ℝ, Model)
  rw [exists_mem_gaugeIneffectiveKernel_apply_eq_iff,
    coe_componentStabilizer_of_not_preconnectedSpace hP x₀]
  exact mem_centralizer_connectedComponent_one_iff

/-- **For a disconnected total space, the ineffective kernel is `SO(2)`**: evaluation at a point
`x₀` is an isomorphism onto the identity component of `O(2)`. -/
def gaugeIneffectiveKernelEquivOfNotPreconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) :
    gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model) ≃*
      Subgroup.connectedComponentOfOne (unitarySubgroup (GL (Fin 2) ℝ)) :=
  have := ManifoldTotalSpace.locallyConnectedSpace (unitarySubgroup (GL (Fin 2) ℝ)) P IB
    𝓘(ℝ, Model)
  (gaugeIneffectiveKernelEquivCentralizer _ P IB 𝓘(ℝ, Model) x₀).trans
    (MulEquiv.subgroupCongr (centralizer_componentStabilizer_of_not_preconnectedSpace hP x₀))

end PositiveDimension

end Bundle

end TauCeti.Examples.OrthogonalTwo
