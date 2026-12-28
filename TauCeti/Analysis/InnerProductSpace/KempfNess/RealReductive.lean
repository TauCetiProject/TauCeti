/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.MaximalCommuting
public import TauCeti.Analysis.InnerProductSpace.Adjoint.MatrixOrthonormal
public import TauCeti.Analysis.InnerProductSpace.KempfNess.Basic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MaximalAbelian
import TauCeti.Analysis.InnerProductSpace.Adjoint.Unitary
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Real reductive linear groups

Let `V` be a real inner product space. A subgroup `G` of `GL(V) = (V →L[ℝ] V)ˣ` is a *real reductive
linear group* (`Subgroup.IsRealReductiveLinearGroup`) if it is closed and every element of `G` is
`k * exp A` with `k` an isometry in `G` and `A` in the symmetric part `𝔭` of `G`. This is the
definition of Böhm and Lafuente.

For `V` finite-dimensional, an orthonormal basis identifies `GL(V)` with `GL ι ℝ`. This file proves
that `G` is a real reductive linear group exactly when its image is a self-adjoint linear group,
that is, closed, stable under transposition and with finitely many connected components.

It then transports the decomposition `G = K exp(𝔱) K` to `GL(V)`, where `K` is the group of
isometries in `G` and `𝔱` is a maximal abelian subspace of `𝔭`. The group `K` is written
`G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ`; its elements are the elements of `G` that preserve the norm, by
`ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq`.

## Main definitions

* `Subgroup.IsRealReductiveLinearGroup G`: `G` is closed and has a polar decomposition.
* `Subgroup.toMatrixOrthonormal G b`: the group of the matrices of the elements of `G` in an
  orthonormal basis `b`.
* `Subgroup.IsMaximalAbelianInSymmetricPart G 𝔱`: `𝔱` is a maximal abelian subspace of `𝔭`.

## Main results

* `Subgroup.isRealReductiveLinearGroup_iff_isSelfAdjointLinearGroup`: comparison with self-adjoint
  linear groups.
* `Subgroup.HasPolarDecomposition.star_mem`: a group with a polar decomposition is stable under
  adjoints.
* `Subgroup.IsRealReductiveLinearGroup.finite_connectedComponents`: a real reductive linear group
  has finitely many connected components.
* `Subgroup.isMaximalAbelianSymmetric_map_toMatrixOrthonormal_iff`: comparison of maximal abelian
  subspaces.
* `Subgroup.exists_isMaximalAbelianInSymmetricPart_mem`: every element of `𝔭` lies in a maximal
  abelian subspace of `𝔭`; `Subgroup.IsMaximalAbelianInSymmetricPart.eq_of_le`: comparable maximal
  abelian subspaces are equal.
* `Subgroup.IsMaximalAbelianInSymmetricPart.exists_conj_mem`: every element of `𝔭` is conjugate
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

/-- The polar decomposition `G = K exp 𝔭`, with `K` written as the group of unitary elements of
`G`. -/
theorem hasPolarDecomposition_iff_exists_mul_expUnit_eq : G.HasPolarDecomposition ↔
    ∀ g ∈ G, ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ, ∃ A ∈ G.symmetricPart,
      k * TauCeti.expUnit A = g := by
  simp only [hasPolarDecomposition_iff, mem_inf, and_assoc,
    ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq, Units.ext_iff, Units.val_mul,
    TauCeti.expUnit_coe, eq_comm]

/-- A subgroup of `GL(V)` with a polar decomposition is stable under adjoints. -/
theorem HasPolarDecomposition.star_mem (hG : G.HasPolarDecomposition) {g : (V →L[ℝ] V)ˣ}
    (hg : g ∈ G) : star g ∈ G := by
  -- `(k * exp A)† = exp A * k⁻¹`
  obtain ⟨k, hk, A, hA, rfl⟩ := hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG g hg
  obtain ⟨hkG, hkU⟩ := mem_inf.1 hk
  have hk' : star k = k⁻¹ := Units.ext <| Units.mem_unitary_iff_star_eq_inv.1
    (TauCeti.mem_unitary_units_iff.1 (mem_unitarySubgroup_iff.1 hkU))
  rw [star_mul, hk', ← TauCeti.expUnit_star, (mem_symmetricPart.1 hA).1.star_eq]
  exact mul_mem (expUnit_mem_of_mem_symmetricPart hA) (inv_mem hkG)

/-- The isometries in a closed subgroup of `GL(V)` form a compact group, for `V`
finite-dimensional. -/
theorem isCompact_inf_unitarySubgroup [FiniteDimensional ℝ V]
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) :
    IsCompact ((G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ : Subgroup (V →L[ℝ] V)ˣ) :
      Set (V →L[ℝ] V)ˣ) := by
  have : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper_real _
  exact (TauCeti.isCompact_unitarySubgroup_units_iff.2 isCompact_unitary).inter_left hG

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
  -- `k * exp A` is joined to `k` in `G`, and the group `K` of isometries in `G` is a compact Lie
  -- group.
  let K := G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ
  have hK : IsCompact (K : Set (V →L[ℝ] V)ˣ) := isCompact_inf_unitarySubgroup hG.isClosed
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
  let γ : ℝ → G := fun t ↦ ⟨k * TauCeti.expUnit (t • A), mul_mem (mem_inf.1 hk).1
    (expUnit_mem_of_mem_symmetricPart (smul_mem_symmetricPart t hA))⟩
  have hγ : Continuous γ := (continuous_const.mul
    (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const))).subtype_mk _
  refine ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range hγ).subset_connectedComponent
    ⟨1, ?_⟩ ⟨0, ?_⟩)
  · simp [γ]
  · exact Subtype.ext (by simp [γ])

end IsRealReductiveLinearGroup

/-! ### Matrices in an orthonormal basis -/

section Matrix

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : OrthonormalBasis ι ℝ V)

variable (G) in
/-- The group of the matrices of the elements of `G` in the orthonormal basis `b`. -/
def toMatrixOrthonormal : Subgroup (Matrix.GeneralLinearGroup ι ℝ) :=
  G.map (ContinuousLinearMap.unitsToMatrixOrthonormal b :
    (V →L[ℝ] V)ˣ →* Matrix.GeneralLinearGroup ι ℝ)

variable (G) in
theorem toMatrixOrthonormal_def : G.toMatrixOrthonormal b =
    G.map (ContinuousLinearMap.unitsToMatrixOrthonormal b :
      (V →L[ℝ] V)ˣ →* Matrix.GeneralLinearGroup ι ℝ) := by
  rfl

@[simp]
theorem toMatrixOrthonormal_top :
    (⊤ : Subgroup (V →L[ℝ] V)ˣ).toMatrixOrthonormal b = ⊤ := by
  rw [toMatrixOrthonormal_def]
  exact map_top_of_surjective _ (ContinuousLinearMap.unitsToMatrixOrthonormal b).surjective

@[simp]
theorem unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff {g : (V →L[ℝ] V)ˣ} :
    ContinuousLinearMap.unitsToMatrixOrthonormal b g ∈ G.toMatrixOrthonormal b ↔ g ∈ G :=
  mem_map_iff_mem (f := (ContinuousLinearMap.unitsToMatrixOrthonormal b :
    (V →L[ℝ] V)ˣ →* Matrix.GeneralLinearGroup ι ℝ))
    (ContinuousLinearMap.unitsToMatrixOrthonormal b).injective

theorem mem_toMatrixOrthonormal_iff {g : Matrix.GeneralLinearGroup ι ℝ} :
    g ∈ G.toMatrixOrthonormal b ↔ (ContinuousLinearMap.unitsToMatrixOrthonormal b).symm g ∈ G := by
  rw [← unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff b, ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem toMatrixOrthonormal_mem_linearLieAlgebra_iff :
    ContinuousLinearMap.toMatrixOrthonormal b A ∈ (G.toMatrixOrthonormal b).linearLieAlgebra ↔
      A ∈ G.linearLieAlgebra := by
  simp only [mem_linearLieAlgebra_iff, ← map_smul,
    ← ContinuousLinearMap.unitsToMatrixOrthonormal_expUnit,
    unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff]

/-- The symmetric part of `G` corresponds to the symmetric matrices in the Lie algebra of the matrix
group of `G`. -/
theorem mem_symmetricPart_iff_toMatrixOrthonormal : A ∈ G.symmetricPart ↔
    (ContinuousLinearMap.toMatrixOrthonormal b A).IsSymm ∧
      ContinuousLinearMap.toMatrixOrthonormal b A ∈ (G.toMatrixOrthonormal b).linearLieAlgebra := by
  rw [mem_symmetricPart, ContinuousLinearMap.isSymm_toMatrixOrthonormal_iff,
    toMatrixOrthonormal_mem_linearLieAlgebra_iff]

theorem isClosed_toMatrixOrthonormal_iff :
    IsClosed (G.toMatrixOrthonormal b : Set (Matrix.GeneralLinearGroup ι ℝ)) ↔
      IsClosed (G : Set (V →L[ℝ] V)ˣ) := by
  rw [toMatrixOrthonormal_def, coe_map]
  exact (ContinuousLinearMap.unitsToMatrixOrthonormal b).toHomeomorph.isClosed_image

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
    have hc : Continuous fun g : G ↦ (⟨e g, (unitsToMatrixOrthonormal_mem_toMatrixOrthonormal_iff
        b).2 g.property⟩ : G.toMatrixOrthonormal b) :=
      (e.continuous.comp continuous_subtypeVal).subtype_mk _
    refine hc.finite_connectedComponents_of_surjective fun ⟨g, hg⟩ ↦ ?_
    exact ⟨⟨e.symm g, (mem_toMatrixOrthonormal_iff b).1 hg⟩, Subtype.ext (e.apply_symm_apply g)⟩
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

/-- `𝔱` is a **maximal abelian subspace of the symmetric part** of `G`: a maximal abelian subspace
(`Submodule.IsMaximalAbelianIn`) of `G.symmetricPartSubmodule`. Its elements lie in the symmetric
part of `G` and commute, and it contains every element of the symmetric part commuting with all of
`𝔱` (`Subgroup.IsMaximalAbelianInSymmetricPart.mk`). -/
def IsMaximalAbelianInSymmetricPart (G : Subgroup (V →L[ℝ] V)ˣ)
    (𝔱 : Submodule ℝ (V →L[ℝ] V)) : Prop :=
  𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule

/-- `IsMaximalAbelianInSymmetricPart G 𝔱` says that `𝔱` is a maximal abelian subspace of the
symmetric part of `G`. -/
theorem isMaximalAbelianInSymmetricPart_iff_isMaximalAbelianIn :
    G.IsMaximalAbelianInSymmetricPart 𝔱 ↔ 𝔱.IsMaximalAbelianIn G.symmetricPartSubmodule :=
  Iff.rfl

namespace IsMaximalAbelianInSymmetricPart

/-- A linear space of commuting elements of the symmetric part of `G` that contains every element of
the symmetric part commuting with all of it is a maximal abelian subspace of the symmetric part. -/
theorem mk (mem_symmetricPart : ∀ A ∈ 𝔱, A ∈ G.symmetricPart)
    (commute : ∀ A ∈ 𝔱, ∀ B ∈ 𝔱, Commute A B)
    (mem_of_forall_commute : ∀ A ∈ G.symmetricPart, (∀ B ∈ 𝔱, Commute A B) → A ∈ 𝔱) :
    G.IsMaximalAbelianInSymmetricPart 𝔱 :=
  Submodule.IsMaximalAbelianIn.mk (fun A hA ↦ mem_symmetricPartSubmodule.2 (mem_symmetricPart A hA))
    (fun A hA B hB ↦ commute_iff_lie_eq.1 (commute A hA B hB)) fun _ h𝔟 h𝔟ab hle A hA ↦
      mem_of_forall_commute A (mem_symmetricPartSubmodule.1 (h𝔟 hA)) fun B hB ↦
        commute_iff_lie_eq.2 (h𝔟ab A hA B (hle hB))

/-- The elements of `𝔱` lie in the symmetric part of `G`. -/
theorem mem_symmetricPart (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱) :
    ∀ A ∈ 𝔱, A ∈ G.symmetricPart :=
  fun _ hA ↦ mem_symmetricPartSubmodule.1 (Submodule.IsMaximalAbelianIn.le h𝔱 hA)

/-- The elements of `𝔱` are self-adjoint. -/
theorem isSelfAdjoint (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱) : ∀ A ∈ 𝔱, IsSelfAdjoint A :=
  fun A hA ↦ (Subgroup.mem_symmetricPart.1 (h𝔱.mem_symmetricPart A hA)).1

/-- The elements of `𝔱` commute. -/
theorem commute (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱) {B : V →L[ℝ] V} (hA : A ∈ 𝔱)
    (hB : B ∈ 𝔱) : Commute A B :=
  commute_iff_lie_eq.2 (Submodule.IsMaximalAbelianIn.lie_eq_zero h𝔱 hA hB)

/-- The elements of `𝔱` commute, as a statement about the set `𝔱`. -/
theorem pairwise_commute (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱) :
    (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute :=
  fun _ hA _ hB _ ↦ h𝔱.commute hA hB

/-- An element of the symmetric part of `G` commuting with all of `𝔱` lies in `𝔱`. -/
theorem mem_of_forall_commute (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱)
    (hA : A ∈ G.symmetricPart) (hc : ∀ B ∈ 𝔱, Commute A B) : A ∈ 𝔱 :=
  Submodule.IsMaximalAbelianIn.mem_of_forall_lie_eq_zero h𝔱 (mem_symmetricPartSubmodule.2 hA)
    fun B hB ↦ commute_iff_lie_eq.1 (hc B hB).symm

/-- Comparable maximal abelian subspaces of the symmetric part are equal. -/
theorem eq_of_le {𝔱' : Submodule ℝ (V →L[ℝ] V)} (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱)
    (h𝔱' : G.IsMaximalAbelianInSymmetricPart 𝔱') (hle : 𝔱 ≤ 𝔱') : 𝔱 = 𝔱' :=
  le_antisymm hle fun _ hA ↦ h𝔱.mem_of_forall_commute (h𝔱'.mem_symmetricPart _ hA)
    fun _ hB ↦ h𝔱'.commute hA (hle hB)

end IsMaximalAbelianInSymmetricPart

/-- Every element of the symmetric part of `G` lies in a maximal abelian subspace of the symmetric
part. -/
theorem exists_isMaximalAbelianInSymmetricPart_mem (hA : A ∈ G.symmetricPart) :
    ∃ 𝔱, G.IsMaximalAbelianInSymmetricPart 𝔱 ∧ A ∈ 𝔱 :=
  Submodule.exists_isMaximalAbelianIn_mem (mem_symmetricPartSubmodule.2 hA)

variable (G) in
/-- The symmetric part of `G` has a maximal abelian subspace. -/
theorem exists_isMaximalAbelianInSymmetricPart : ∃ 𝔱, G.IsMaximalAbelianInSymmetricPart 𝔱 :=
  (exists_isMaximalAbelianInSymmetricPart_mem zero_mem_symmetricPart).imp fun _ h ↦ h.1

/-- The matrix of `A` lies in the image of `𝔱` exactly when `A` lies in `𝔱`. -/
private theorem toMatrixOrthonormal_mem_map_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) : ContinuousLinearMap.toMatrixOrthonormal b A ∈
      𝔱.map (ContinuousLinearMap.toMatrixOrthonormal b).toAlgEquiv.toLinearMap ↔ A ∈ 𝔱 := by
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

/-- Maximal abelian subspaces of the symmetric part of `G` correspond to those of the matrix group
of `G` in an orthonormal basis. -/
theorem isMaximalAbelianSymmetric_map_toMatrixOrthonormal_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) :
    (G.toMatrixOrthonormal b).IsMaximalAbelianSymmetric
        (𝔱.map (ContinuousLinearMap.toMatrixOrthonormal b).toAlgEquiv.toLinearMap) ↔
      G.IsMaximalAbelianInSymmetricPart 𝔱 := by
  let e := ContinuousLinearMap.toMatrixOrthonormal b
  have hmem {A : V →L[ℝ] V} : e A ∈ 𝔱.map e.toAlgEquiv.toLinearMap ↔ A ∈ 𝔱 :=
    toMatrixOrthonormal_mem_map_iff b
  have hcomm {A B : V →L[ℝ] V} : Commute (e A) (e B) ↔ Commute A B :=
    commute_map_iff e.injective
  have hp {A : V →L[ℝ] V} := mem_symmetricPart_iff_toMatrixOrthonormal (G := G) (A := A) b
  constructor
  · intro h
    exact .mk (fun A hA ↦ hp.2 ⟨h.isSymm _ (hmem.2 hA), h.mem_linearLieAlgebra _ (hmem.2 hA)⟩)
      (fun A hA B hB ↦ hcomm.1 (h.commute _ (hmem.2 hA) _ (hmem.2 hB)))
      fun A hA hc ↦ hmem.1 (h.mem_of_forall_commute _ (hp.1 hA).2 (hp.1 hA).1 (by
        rintro _ ⟨B, hB, rfl⟩
        exact hcomm.2 (hc B hB)))
  · intro h
    refine .mk ?_ ?_ ?_ fun Z hZ hZs hc ↦ ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact (hp.1 (h.mem_symmetricPart A hA)).1
    · rintro _ ⟨A, hA, rfl⟩
      exact (hp.1 (h.mem_symmetricPart A hA)).2
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact hcomm.2 (h.commute hA hB)
    · obtain ⟨A, rfl⟩ := e.surjective Z
      exact hmem.2 (h.mem_of_forall_commute (hp.2 ⟨hZs, hZ⟩) fun B hB ↦
        hcomm.1 (hc _ (hmem.2 hB)))

/-- **`𝔭` is the union of the conjugates of `𝔱` under `K`**: for a closed subgroup `G` of `GL(V)` on
a finite-dimensional space and a maximal abelian subspace `𝔱` of its symmetric part `𝔭`, every
element of `𝔭` is carried into `𝔱` by conjugation with an isometry in `G`. -/
theorem IsMaximalAbelianInSymmetricPart.exists_conj_mem (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱)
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
  rwa [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv,
    ContinuousLinearMap.val_unitsToMatrixOrthonormal_apply,
    ContinuousLinearMap.val_unitsToMatrixOrthonormal_apply, ← map_mul, ← map_mul,
    toMatrixOrthonormal_mem_map_iff] at h

/-- **The decomposition `G = K exp(𝔱) K` of a real reductive linear group** on a finite-dimensional
real inner product space, where `K` is the group of isometries in `G` and `𝔱` is a maximal abelian
subspace of the symmetric part of `G`. -/
theorem IsRealReductiveLinearGroup.exists_mul_expUnit_mul_eq (hG : G.IsRealReductiveLinearGroup)
    (h𝔱 : G.IsMaximalAbelianInSymmetricPart 𝔱) {g : (V →L[ℝ] V)ˣ} (hg : g ∈ G) :
    ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ, ∃ A ∈ 𝔱, ∃ c ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ,
      k * TauCeti.expUnit A * c = g := by
  obtain ⟨k, hk, A, hA, rfl⟩ :=
    hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG.hasPolarDecomposition g hg
  obtain ⟨c, hc, h⟩ := h𝔱.exists_conj_mem hG.isClosed hA
  refine ⟨k * c⁻¹, mul_mem hk (inv_mem hc), _, h, c, hc, ?_⟩
  rw [TauCeti.expUnit_units_conj]
  group

end Subgroup
