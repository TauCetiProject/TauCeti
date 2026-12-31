/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.MaximalCommuting
public import TauCeti.Analysis.InnerProductSpace.Adjoint.MatrixOrthonormal.Subgroup
public import TauCeti.Analysis.InnerProductSpace.KempfNess.Basic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MaximalAbelian
import TauCeti.Analysis.InnerProductSpace.Adjoint.Unitary
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Real reductive linear groups

Let `V` be a real inner product space. A subgroup `G` of `GL(V) = (V →L[ℝ] V)ˣ` is a *real reductive
linear group* (`Subgroup.IsRealReductiveLinearGroup`) if it is closed and every element of `G` is
`k * exp A` with `k` an isometry in `G` and `A` in the symmetric part `𝔭` of `G`. This is the
definition of Böhm and Lafuente.

For `V` finite-dimensional, an orthonormal basis `b` identifies `GL(V)` with `GL ι ℝ`. This file
proves that `G` is a real reductive linear group exactly when its image
`Subgroup.toMatrixOrthonormal G b` is a self-adjoint linear group, that is, closed, stable under
transposition and with finitely many connected components.

It then transports the decomposition `G = K exp(𝔱) K` to `GL(V)`, where `K` is the group of
isometries in `G` and `𝔱` is a maximal abelian subspace of `𝔭`, that is,
`𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule`. The group `K` is written
`G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ`; its elements are the elements of `G` that preserve the norm, by
`ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq`.

## Main definitions

* `Subgroup.IsRealReductiveLinearGroup G`: `G` is closed and has a polar decomposition.

## Main results

* `Subgroup.isRealReductiveLinearGroup_iff_isSelfAdjointLinearGroup`: comparison with self-adjoint
  linear groups.
* `Subgroup.IsRealReductiveLinearGroup.finite_connectedComponents`: a real reductive linear group
  has finitely many connected components.
* `Submodule.IsMaximalAbelianIn.isSelfAdjoint`, `Submodule.IsMaximalAbelianIn.pairwise_commute`: the
  elements of a maximal abelian subspace of `𝔭` are self-adjoint and commute with each other.
* `Subgroup.isMaximalAbelianSymmetric_map_toMatrixOrthonormal_iff`: comparison of maximal abelian
  subspaces.
* `Subgroup.exists_conj_mem_of_isMaximalAbelianIn`: every element of `𝔭` is conjugate
  under `K` to an element of `𝔱`.
* `Subgroup.IsRealReductiveLinearGroup.exists_mul_expUnit_mul_eq`: `G = K exp(𝔱) K`.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021), §1
  (condition (1)) and Appendix A.
-/

public section

noncomputable section

open NormedSpace Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {G : Subgroup (V →L[ℝ] V)ˣ} {A : V →L[ℝ] V}

/-! ### Real reductive linear groups -/

/-- A subgroup `G` of `GL(V)`, for a real inner product space `V`, is a **real reductive linear
group** if it is closed and every element of `G` is `k * exp A` with `k` an isometry in `G` and `A`
in the symmetric part of `G`. -/
structure IsRealReductiveLinearGroup (G : Subgroup (V →L[ℝ] V)ˣ) : Prop where
  /-- `G` is closed in `GL(V)`. -/
  isClosed : IsClosed (G : Set (V →L[ℝ] V)ˣ)
  /-- `G = K exp 𝔭`. -/
  hasPolarDecomposition : G.HasPolarDecomposition

/-- A closed group of isometries is a real reductive linear group. -/
theorem isRealReductiveLinearGroup_of_forall_norm_apply_eq
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) (h : ∀ g ∈ G, ∀ v : V, ‖(g : V →L[ℝ] V) v‖ = ‖v‖) :
    G.IsRealReductiveLinearGroup :=
  ⟨hG, hasPolarDecomposition_of_forall_norm_apply_eq h⟩

namespace IsRealReductiveLinearGroup

/-- A real reductive linear group on a finite-dimensional space has finitely many connected
components. -/
theorem finite_connectedComponents [FiniteDimensional ℝ V] (hG : G.IsRealReductiveLinearGroup) :
    Finite (ConnectedComponents G) := by
  -- `k * exp A` lies in the component of `k`, since `exp A` lies in the identity component of `G`,
  -- and the group `K` of isometries in `G` is a compact Lie group.
  let K := G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ
  have hK : IsCompact (K : Set (V →L[ℝ] V)ˣ) :=
    ContinuousLinearMap.isCompact_inf_unitarySubgroup_of_isClosed hG.isClosed
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : LocallyConnectedSpace K := by
    have := Subgroup.locallyPathConnectedSpace_of_isClosed
      (modelWithCornersSelf ℝ (V →L[ℝ] V)) hK.isClosed
    infer_instance
  have hi : Continuous (inclusion (inf_le_left : K ≤ G)) :=
    continuous_subtypeVal.subtype_mk fun k : K ↦ (mem_inf.1 k.property).1
  refine Finite.of_surjective hi.connectedComponentsMap fun c ↦ ?_
  obtain ⟨⟨g, hg⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨k, hk, A, hA, rfl⟩ :=
    hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG.hasPolarDecomposition g hg
  refine ⟨ConnectedComponents.mk ⟨k, hk⟩, ?_⟩
  rw [Continuous.connectedComponentsMap_mk]
  refine (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.2
    ((mem_connectedComponentIn_iff (mem_inf.1 hk).1).2 ?_)).symm
  rw [inv_mul_cancel_left]
  exact expUnit_mem_ambientConnectedComponentOfOne (mem_symmetricPart.1 hA).2

end IsRealReductiveLinearGroup

/-! ### Matrices in an orthonormal basis -/

section Matrix

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : OrthonormalBasis ι ℝ V)

/-- The symmetric part of `G` corresponds to the symmetric matrices in the Lie algebra of the matrix
group of `G`. -/
theorem mem_symmetricPart_iff_toMatrixOrthonormal : A ∈ G.symmetricPart ↔
    (ContinuousLinearMap.toMatrixOrthonormal b A).IsSymm ∧
      ContinuousLinearMap.toMatrixOrthonormal b A ∈ (G.toMatrixOrthonormal b).linearLieAlgebra := by
  rw [mem_symmetricPart, ContinuousLinearMap.isSymm_toMatrixOrthonormal_iff,
    toMatrixOrthonormal_mem_linearLieAlgebra_iff]

/-- **Real reductive linear groups are self-adjoint linear groups.** A subgroup `G` of `GL(V)` is a
real reductive linear group exactly when the group of its matrices in an orthonormal basis is
closed, stable under transposition, and has finitely many connected components. -/
theorem isRealReductiveLinearGroup_iff_isSelfAdjointLinearGroup :
    G.IsRealReductiveLinearGroup ↔ (G.toMatrixOrthonormal b).IsSelfAdjointLinearGroup := by
  let e := ContinuousLinearMap.unitsToMatrixOrthonormal b
  refine ⟨fun hG ↦ ⟨(isClosed_toMatrixOrthonormal_iff b).2 hG.isClosed, fun g hg ↦ ?_, ?_⟩,
    fun hG ↦ ⟨(isClosed_toMatrixOrthonormal_iff b).1 hG.isClosed,
      hasPolarDecomposition_iff_exists_mul_expUnit_eq.2 fun g hg ↦ ?_⟩⟩
  · obtain ⟨u, rfl⟩ := e.surjective g
    rw [← ContinuousLinearMap.unitsToMatrixOrthonormal_star]
    exact (unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff b).2
      (hG.hasPolarDecomposition.star_mem
        ((unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff b).1 hg))
  · have := hG.finite_connectedComponents
    rw [toMatrixOrthonormal_def]
    exact (e.subgroupMap G).continuous.finite_connectedComponents_of_surjective
      (e.subgroupMap G).surjective
  · obtain ⟨⟨k, X⟩, ⟨hk, hX, hXs, h⟩, -⟩ := hG.existsUnique_mul_expUnit
      ((unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff b).2 hg)
    obtain ⟨u, rfl⟩ := e.surjective k
    obtain ⟨A, rfl⟩ := (ContinuousLinearMap.toMatrixOrthonormal b).surjective X
    refine ⟨u, mem_inf.2 ⟨(unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff b).1
      (mem_inf.1 hk).1, (ContinuousLinearMap.unitsToMatrixOrthonormal_mem_unitarySubgroup_iff b).1
      (mem_inf.1 hk).2⟩, A, (mem_symmetricPart_iff_toMatrixOrthonormal b).2 ⟨hXs, hX⟩,
      e.injective ?_⟩
    rw [map_mul, ContinuousLinearMap.unitsToMatrixOrthonormal_expUnit]
    exact h.symm

end Matrix

/-! ### Maximal abelian subspaces of the symmetric part -/

variable [FiniteDimensional ℝ V] {𝔱 : Submodule ℝ (V →L[ℝ] V)}

/-- The elements of a maximal abelian subspace of the symmetric part of `G` are self-adjoint. -/
theorem _root_.Submodule.IsMaximalAbelianIn.isSelfAdjoint
    (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule) : ∀ A ∈ 𝔱, IsSelfAdjoint A :=
  fun _ hA ↦ (mem_symmetricPart.1 (mem_symmetricPartSubmodule.1 (h𝔱.le hA))).1

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The elements of a maximal abelian subspace of a space of operators commute with each other. -/
theorem _root_.Submodule.IsMaximalAbelianIn.pairwise_commute {S : Submodule ℝ (V →L[ℝ] V)}
    (h𝔱 : 𝔱.IsMaximalAbelianIn S) :
    (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute :=
  fun _ hA _ hB _ ↦ commute_iff_lie_eq.2 (h𝔱.lie_eq_zero hA hB)

/-- Maximal abelian subspaces of the symmetric part of `G` correspond to those of the matrix group
of `G` in an orthonormal basis. -/
theorem isMaximalAbelianSymmetric_map_toMatrixOrthonormal_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) :
    (G.toMatrixOrthonormal b).IsMaximalAbelianSymmetric
        (𝔱.map (ContinuousLinearMap.toMatrixOrthonormal b).toAlgEquiv.toLinearMap) ↔
      𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule := by
  let e := ContinuousLinearMap.toMatrixOrthonormal b
  have hmem {A : V →L[ℝ] V} : e A ∈ 𝔱.map e.toAlgEquiv.toLinearMap ↔ A ∈ 𝔱 :=
    ContinuousLinearMap.toMatrixOrthonormal_mem_map_iff b
  have hcomm {A B : V →L[ℝ] V} : Commute (e A) (e B) ↔ Commute A B :=
    commute_map_iff e.injective
  have hp {A : V →L[ℝ] V} := mem_symmetricPart_iff_toMatrixOrthonormal (G := G) (A := A) b
  constructor
  · intro h
    refine .mk (fun A hA ↦ mem_symmetricPartSubmodule.2
        (hp.2 ⟨h.isSymm _ (hmem.2 hA), h.mem_linearLieAlgebra _ (hmem.2 hA)⟩))
      (fun A hA B hB ↦ commute_iff_lie_eq.1 (hcomm.1 (h.commute _ (hmem.2 hA) _ (hmem.2 hB))))
      fun 𝔟 h𝔟 hab hle A hA ↦ ?_
    obtain ⟨hAs, hAl⟩ := hp.1 (mem_symmetricPartSubmodule.1 (h𝔟 hA))
    refine hmem.1 (h.mem_of_forall_commute _ hAl hAs ?_)
    rintro _ ⟨B, hB, rfl⟩
    exact hcomm.2 (commute_iff_lie_eq.2 (hab A hA B (hle hB)))
  · intro h
    have hle {A : V →L[ℝ] V} (hA : A ∈ 𝔱) := hp.1 (mem_symmetricPartSubmodule.1 (h.le hA))
    refine .mk ?_ ?_ ?_ fun Z hZ hZs hc ↦ ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact (hle hA).1
    · rintro _ ⟨A, hA, rfl⟩
      exact (hle hA).2
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact hcomm.2 (commute_iff_lie_eq.2 (h.lie_eq_zero hA hB))
    · obtain ⟨A, rfl⟩ := e.surjective Z
      exact hmem.2 (h.mem_of_forall_lie_eq_zero (mem_symmetricPartSubmodule.2 (hp.2 ⟨hZs, hZ⟩))
        fun B hB ↦ commute_iff_lie_eq.1 (hcomm.1 (hc _ (hmem.2 hB))).symm)

/-- **Every element of `𝔭` is conjugate under `K` to an element of `𝔱`**: for a closed subgroup `G`
of `GL(V)` on a finite-dimensional space and a maximal abelian subspace `𝔱` of its symmetric part
`𝔭`, every element of `𝔭` is carried into `𝔱` by conjugation with an isometry in `G`. -/
theorem exists_conj_mem_of_isMaximalAbelianIn
    (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule)
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) (hA : A ∈ G.symmetricPart) :
    ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ,
      (k : V →L[ℝ] V) * A * ((k⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ∈ 𝔱 := by
  let b := stdOrthonormalBasis ℝ V
  let e := ContinuousLinearMap.unitsToMatrixOrthonormal b
  obtain ⟨hAs, hAl⟩ := (mem_symmetricPart_iff_toMatrixOrthonormal b).1 hA
  obtain ⟨c, hc, h⟩ := ((isMaximalAbelianSymmetric_map_toMatrixOrthonormal_iff b).2
    h𝔱).exists_smul_mem ((isClosed_toMatrixOrthonormal_iff b).2 hG) hAl hAs
  obtain ⟨k, rfl⟩ := e.surjective c
  obtain ⟨hkG, hkU⟩ := mem_inf.1 (ambientConnectedComponentOfOne_le _ hc)
  refine ⟨k, mem_inf.2 ⟨(unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff b).1 hkG,
    (ContinuousLinearMap.unitsToMatrixOrthonormal_mem_unitarySubgroup_iff b).1 hkU⟩, ?_⟩
  simpa only [e, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv, ← map_mul,
    ContinuousLinearMap.val_unitsToMatrixOrthonormal_apply,
    ContinuousLinearMap.toMatrixOrthonormal_mem_map_iff] using h

/-- **The decomposition `G = K exp(𝔱) K` of a real reductive linear group** on a finite-dimensional
real inner product space, where `K` is the group of isometries in `G` and `𝔱` is a maximal abelian
subspace of the symmetric part of `G`. -/
theorem IsRealReductiveLinearGroup.exists_mul_expUnit_mul_eq (hG : G.IsRealReductiveLinearGroup)
    (h𝔱 : 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule) {g : (V →L[ℝ] V)ˣ} (hg : g ∈ G) :
    ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ, ∃ A ∈ 𝔱, ∃ c ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ,
      k * TauCeti.expUnit A * c = g := by
  obtain ⟨k, hk, A, hA, rfl⟩ :=
    hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG.hasPolarDecomposition g hg
  obtain ⟨c, hc, h⟩ := exists_conj_mem_of_isMaximalAbelianIn h𝔱 hG.isClosed hA
  refine ⟨k * c⁻¹, mul_mem hk (inv_mem hc), _, h, c, hc, ?_⟩
  rw [TauCeti.expUnit_units_conj]
  group

end Subgroup
