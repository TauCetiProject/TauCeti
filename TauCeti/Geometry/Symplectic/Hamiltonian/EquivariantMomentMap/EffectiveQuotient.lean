/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.AffineSpan
import TauCeti.Topology.Algebra.GroupAction.Effective

/-!
# Hamiltonian torus actions on the effective quotient

Let a commutative Lie group `G`, such as a torus, act smoothly on a manifold `M` with a two-form
`σ`, with Hamiltonian torus data and moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`). The action need not be effective: its kernel
`K = {g | ∀ x, g • x = x}` may be nontrivial. This file passes to the **effective quotient**
`G ⧸ K`, which acts faithfully on `M`, and describes the moment map and the image of `μ` through it.

* **Descent along a surjective homomorphism.** Suppose `G` acts through a surjective homomorphism
  `π : G →* Q` onto a commutative Lie group `Q` acting on `M`, differentiable at the identity with
  surjective differential `dπ : 𝔤 → 𝔮`. For `ξ ∈ ker dπ` the fundamental vector field `ξ_M` is
  that of `dπ ξ = 0`, so the component `μ_ξ` is locally constant. On a preconnected manifold each
  difference `μ x - μ x₀` therefore vanishes on `ker dπ` and factors uniquely through `dπ`. This
  gives a unique moment map `ν : M → 𝔮*` of Hamiltonian torus data for `Q` with
  `ν x ∘ dπ = μ x - μ x₀` (`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_comp_eq_sub`).
  This is the converse of restriction along a homomorphism
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.comp_monoidHom`).
* **The effective quotient.** The kernel `K` of a smooth action on a Hausdorff manifold is a closed
  subgroup, so `G ⧸ K` is a Lie group, acting smoothly and faithfully on `M`
  (`TauCeti.contMDiffSMul_quotientKerToPermHom`). The projection `G → G ⧸ K` is a surjective
  submersion, so the descent applies: the effective quotient carries Hamiltonian torus data,
  with moment map `ν` determined by `ν x ∘ dπ = μ x - μ x₀`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_quotientKerToPermHom`).
* **The dimension of the moment image.** For a nondegenerate `σ` on a preconnected Hausdorff
  boundaryless manifold, the affine span of `μ(M)` has dimension `dim G - dim K = dim (G ⧸ K)`
  (`IsMomentMap.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker`, in the namespace
  `TauCeti.SmoothTwoForm`, for any Lie group), which is the dimension of the effective quotient
  (`TauCeti.SmoothTwoForm.IsMomentMap.finrank_quotientModelSpace_ker_toPermHom`). The descent
  matches this with the effective quotient: the image of `ν` affinely spans `Lie(G ⧸ K)*`, as
  `G ⧸ K` acts effectively
  (`TauCeti.SmoothTwoForm.IsMomentMap.affineSpan_range_eq_top_of_faithfulSMul`), and
  `μ = μ x₀ + dπ^* ν` with `dπ^*` injective. For a compact connected `M` the image `μ(M)` is the
  moment polytope of the convexity theorem of Atiyah and Guillemin–Sternberg, and the descent
  identifies it, through the injective affine map `ν' ↦ μ x₀ + dπ^* ν'`, with the full-dimensional
  moment polytope `ν(M)` of the effective quotient. For instance a trivial action has kernel the
  whole group, and its moment image is a point.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.of_comp_monoidHom`: a map whose composition with the
  differential of a surjective homomorphism is a moment map of Hamiltonian torus data is itself one.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_comp_eq`: Hamiltonian torus data whose
  moment map vanishes on the kernel of the differential descend along a surjective homomorphism with
  surjective differential.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_comp_eq_sub`: on a preconnected
  manifold, Hamiltonian torus data always descend after subtracting the value at a base point.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_quotientKerToPermHom`: Hamiltonian
  torus data descend to the effective quotient.
* `TauCeti.SmoothTwoForm.IsMomentMap.finrank_quotientModelSpace_ker_toPermHom`: the effective
  quotient has the dimension of the affine span of the moment image.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 22 and 27 (Hamiltonian torus actions and effective actions).
-/

public section

open Function Set MulAction
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

section Descent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {F HQ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace HQ] {J : ModelWithCorners ℝ F HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [CommGroup Q]
  [LieGroup J (minSmoothness ℝ 3) Q]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [MulAction Q M] [ContMDiffSMul J I' ∞ Q M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

/-- For an action through `π : G →* Q`, the differences of a moment map of Hamiltonian torus data
on a preconnected manifold vanish on the kernel of `dπ`: the fundamental vector field of
`ξ ∈ ker dπ` is that of `dπ ξ = 0`. -/
private theorem sub_apply_eq_zero [PreconnectedSpace M] (h : σ.HamiltonianTorusData μ)
    (π : G →* Q) (hπ : MDifferentiableAt I J π 1) (hsmul : ∀ (g : G) (x : M), g • x = π g • x)
    (x₀ x : M) {ξ : GroupLieAlgebra I G} (hξ : π.groupLieAlgebraMap I J ξ = 0) :
    (μ x - μ x₀) ξ = 0 := by
  rw [← vsub_eq_sub]
  refine (Submodule.mem_dualAnnihilator _).1 (h.toIsMomentMap.vectorSpan_range_le
    (vsub_mem_vectorSpan ℝ (mem_range_self x) (mem_range_self x₀))) ξ ?_
  rw [LinearMap.mem_ker, InfinitesimalAction.coe_toLinearMap, InfinitesimalAction.fundamental_apply,
    ← π.fundamentalVectorField_groupLieAlgebraMap hπ hsmul, hξ,
    ← InfinitesimalAction.fundamental_apply, map_zero]

/-- **Hamiltonian torus data along a surjective homomorphism.** Let a commutative Lie group `G` act
through a surjective homomorphism `π : G →* Q` that is differentiable at the identity, with
surjective differential `dπ`. If `x ↦ ν x ∘ dπ` is a moment map of Hamiltonian torus data for `G`,
then `ν` is a moment map of Hamiltonian torus data for `Q`. This is the converse of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.comp_monoidHom`. -/
theorem of_comp_monoidHom {ν : M → Module.Dual ℝ (GroupLieAlgebra J Q)} (π : G →* Q)
    (hπ : MDifferentiableAt I J π 1) (hsmul : ∀ (g : G) (x : M), g • x = π g • x)
    (hπs : Surjective π) (hdπ : Surjective (π.groupLieAlgebraMap I J))
    (h : σ.HamiltonianTorusData fun x ↦ (ν x).comp (π.groupLieAlgebraMap I J).toLinearMap) :
    σ.HamiltonianTorusData ν where
  toIsEquivariantMomentMap :=
    IsEquivariantMomentMap.of_comp_monoidHom π hπ hsmul hπs hdπ h.toIsEquivariantMomentMap
  mpullback_smul q := by
    obtain ⟨g, rfl⟩ := hπs q
    simpa only [hsmul] using h.mpullback_smul g

/-- **Descent of a moment map that vanishes on the kernel of the differential.** Let a commutative
Lie group `G` act through a surjective homomorphism `π : G →* Q` onto a commutative Lie group `Q`
acting on `M`, with `π` differentiable at the identity and with surjective differential `dπ`. If the
action of `G` has Hamiltonian torus data with moment map `μ`, and every `μ x` vanishes on `ker dπ`,
then there is a unique moment map `ν` of Hamiltonian torus data for `Q` with `ν x ∘ dπ = μ x` for
all `x`. The vanishing is automatic when `dπ` is injective, as for an isogeny of tori. On a
preconnected manifold it holds after subtracting the value of `μ` at a base point
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_comp_eq_sub`). -/
theorem existsUnique_comp_eq (h : σ.HamiltonianTorusData μ) (π : G →* Q)
    (hπ : MDifferentiableAt I J π 1) (hsmul : ∀ (g : G) (x : M), g • x = π g • x)
    (hπs : Surjective π) (hdπ : Surjective (π.groupLieAlgebraMap I J))
    (hker : ∀ (x : M) (ξ : GroupLieAlgebra I G), π.groupLieAlgebraMap I J ξ = 0 → μ x ξ = 0) :
    ∃! ν : M → Module.Dual ℝ (GroupLieAlgebra J Q), σ.HamiltonianTorusData ν ∧
      ∀ x, (ν x).comp (π.groupLieAlgebraMap I J).toLinearMap = μ x := by
  have hμ (x : M) : μ x ∈ LinearMap.range (π.groupLieAlgebraMap I J).toLinearMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ hdπ,
      Submodule.mem_dualAnnihilator]
    exact hker x
  choose ν hν using hμ
  simp only [LinearMap.dualMap_apply'] at hν
  refine ⟨ν, ⟨of_comp_monoidHom π hπ hsmul hπs hdπ ?_, hν⟩,
    fun ν' hν' ↦ funext fun x ↦ (LinearMap.cancel_right hdπ).1 ((hν'.2 x).trans (hν x).symm)⟩
  simpa only [hν] using h

/-- **Descent of Hamiltonian torus data along a surjective homomorphism.** Let a commutative Lie
group `G` act on a preconnected manifold `(M, σ)` through a surjective homomorphism `π : G →* Q`
onto a commutative Lie group `Q` acting on `M`, with `π` differentiable at the identity and with
surjective differential `dπ`. If the action of `G` has Hamiltonian torus data with moment map `μ`,
then for every base point `x₀` there is a unique moment map `ν` of Hamiltonian torus data for `Q`
with `ν x ∘ dπ = μ x - μ x₀` for all `x`. Conversely `x ↦ ν x ∘ dπ` is a moment map of
Hamiltonian torus data for `G` for every such `ν`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.comp_monoidHom`). -/
theorem existsUnique_comp_eq_sub [PreconnectedSpace M] (h : σ.HamiltonianTorusData μ)
    (π : G →* Q) (hπ : MDifferentiableAt I J π 1) (hsmul : ∀ (g : G) (x : M), g • x = π g • x)
    (hπs : Surjective π) (hdπ : Surjective (π.groupLieAlgebraMap I J)) (x₀ : M) :
    ∃! ν : M → Module.Dual ℝ (GroupLieAlgebra J Q), σ.HamiltonianTorusData ν ∧
      ∀ x, (ν x).comp (π.groupLieAlgebraMap I J).toLinearMap = μ x - μ x₀ := by
  simpa only [sub_eq_add_neg] using (h.add_const (-μ x₀)).existsUnique_comp_eq π hπ hsmul hπs hdπ
    fun x ξ hξ ↦ by simpa only [sub_eq_add_neg] using sub_apply_eq_zero h π hπ hsmul x₀ x hξ

end Descent

section EffectiveQuotient

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Hamiltonian torus data descend to the effective quotient.** Let a commutative Lie group `G`
act on a preconnected manifold `(M, σ)` with Hamiltonian torus data and moment map `μ`, and let
`K` be the kernel of the action, a closed subgroup when `M` is Hausdorff
(`TauCeti.isClosed_ker_toPermHom`). The quotient Lie group `G ⧸ K` acts smoothly and faithfully
on `M`, and for every base point `x₀` there is a unique moment map `ν` of Hamiltonian torus data
for `G ⧸ K` with `ν x ∘ dπ = μ x - μ x₀` for all `x`, where `dπ` is the differential at the
identity of the projection `π : G → G ⧸ K`. -/
theorem existsUnique_quotientKerToPermHom [PreconnectedSpace M] (h : σ.HamiltonianTorusData μ)
    (hK : IsClosed ((toPermHom G M).ker : Set G)) (x₀ : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
    haveI := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') (M := M) hK
    ∃! ν : M → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I
        (toPermHom G M).ker) (G ⧸ (toPermHom G M).ker)),
      σ.HamiltonianTorusData ν ∧ ∀ x, (ν x).comp ((QuotientGroup.mk' (toPermHom G M).ker)
        |>.groupLieAlgebraMap I 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
        |>.toLinearMap) = μ x - μ x₀ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := TauCeti.contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') (M := M) hK
  exact h.existsUnique_comp_eq_sub _
    ((Subgroup.contMDiff_quotientMk (I := I) hK).mdifferentiableAt (by simp))
    (fun g x ↦ (quotientKerToPermHom_mk_smul G M g x).symm) (QuotientGroup.mk'_surjective _)
    (Subgroup.surjective_groupLieAlgebraMap_mk' hK) x₀

end EffectiveQuotient

end TauCeti.SmoothTwoForm.HamiltonianTorusData

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [BoundarylessManifold I' M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The dimension of the effective quotient.** For a moment map `μ` of a smooth action of a Lie
group `G` on a preconnected Hausdorff boundaryless manifold with a nondegenerate form, the
effective quotient `G ⧸ K`, `K` the kernel of the action, has the dimension of the affine span of
`μ(M)`: both are `dim G - dim K`. -/
theorem finrank_quotientModelSpace_ker_toPermHom
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate) :
    Module.finrank ℝ (Subgroup.QuotientModelSpace I (toPermHom G M).ker) =
      Module.finrank ℝ (vectorSpan ℝ (range μ)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hK : IsClosed ((toPermHom G M).ker : Set G) := isClosed_ker_toPermHom G M fun x ↦
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).continuous
  have h₁ := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I _ hK
  have h₂ := h.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker hσ
  -- The Lie algebra of `G` is its model space, and a Lie subalgebra has the dimension of its
  -- underlying submodule.
  have h₃ : Module.finrank ℝ (GroupLieAlgebra I G) = Module.finrank ℝ E :=
    finrank_tangentSpace (1 : G)
  have h₄ : Module.finrank ℝ
      (Lie.lieSubalgebraOfSubgroup (I := I) (toPermHom G M).ker).toSubmodule =
        Module.finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (toPermHom G M).ker) := rfl
  omega

end TauCeti.SmoothTwoForm.IsMomentMap
