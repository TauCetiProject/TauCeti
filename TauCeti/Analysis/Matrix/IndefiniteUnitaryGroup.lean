/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.DotProduct
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The indefinite unitary group `U(p, q)` over `ℝ` and `ℂ`

This file records the facts about the unitary group `Matrix.unitaryGroupOf A` of a Gram
matrix `A`, and about the indefinite unitary group `TauCeti.Matrix.indefiniteUnitaryGroup p q 𝕜`,
that use the topology or the order of `ℝ` and `ℂ`.

* Over `ℝ` or `ℂ` (any `RCLike` field) and for Hermitian `A`, a matrix lies in `unitaryGroupOf A`
  exactly when it preserves the values `⟨z, z⟩ = star z ⬝ᵥ A *ᵥ z` of the form on the diagonal. By
  polarization the diagonal values determine the form, so this does not depend on which slot of
  the form is taken conjugate-linear: for `U(p, q)`, the form
  `z ⬝ᵥ J *ᵥ star w = Σ_{i ∈ p} zᵢ star wᵢ - Σ_{j ∈ q} zⱼ star wⱼ`, linear in the first slot, has
  the same values on the diagonal and so the same isometries.
* Over `ℝ` or `ℂ`, the form `⟨z, z⟩` of `J = indefiniteDiagonal p q 𝕜` is the real number
  `Σ_{i ∈ p} ‖zᵢ‖² - Σ_{j ∈ q} ‖zⱼ‖²`.
* For invertible `A` over a Hausdorff commutative topological ring with continuous star,
  `unitaryGroupOf A` is a closed subset of the matrices with the subspace topology
  (`Matrix.unitaryGroupOf.isClosedEmbedding_val`, in
  `TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic`); over `ℝ` or `ℂ` this makes
  `U(p, q)` locally compact and second countable, and makes `U(diag s)` locally compact for
  every sign vector `s`.
* Over a topological ring, the conjugation `g ↦ b⁻¹ g b` and the bijection `g ↦ a g b` between the
  unitary groups of congruent forms `A` and `bᴴ (t A) b` are continuous.
* For a unitary Gram matrix `A` over `ℝ` or `ℂ`, such as `diag(1, …, 1, -1, …, -1)`, the inverse
  `A⁻¹ * star g * A` of `g ∈ unitaryGroupOf A` has the operator norm of `g`, since multiplying by
  a unitary matrix and taking adjoints preserve the operator norm. As `1 ≤ ‖g‖ * ‖g⁻¹‖`, every such
  `g` has operator norm at least `1` when the size is positive.
* The block-diagonal embedding of `U(p) × U(q)` in `U(p, q)` is continuous, so over `ℝ` or `ℂ`
  its image is compact, being the continuous image of a product of compact unitary groups. The
  centre of `U(p, q)`, the group of unit scalars, lies in this image and is closed, so it is
  compact too.

## Main results

* `Matrix.mem_unitaryGroupOf_iff_forall_dotProduct_self`: membership in
  `unitaryGroupOf A`, for Hermitian `A`, as the preservation of the values `⟨z, z⟩`.
* `LieAlgebra.Orthogonal.star_dotProduct_indefiniteDiagonal_mulVec_self`: the values of the
  indefinite Hermitian form.
* `Matrix.sum_norm_sq_mulVec_of_mem_unitaryGroupOf_one`: over `ℝ` or `ℂ`, `unitaryGroupOf 1`
  preserves the squared Euclidean norm `∑ i, ‖v i‖ ^ 2`.
* `Matrix.norm_det_eq_one_of_mem_unitaryGroupOf`: over `ℝ` or `ℂ` and for invertible `A`,
  `‖det g‖ = 1`.
* `Matrix.det_eq_one_of_mem_unitaryGroupOf_of_posDef`: over `ℝ` or `ℂ` and for invertible `A`,
  a positive definite `g` has `det g = 1`.
* `Matrix.norm_val_inv_of_mem_unitaryGroupOf`: for unitary `A`, `‖g⁻¹‖ = ‖g‖` in the operator
  norm.
* `Matrix.one_le_norm_val_of_mem_unitaryGroupOf`: for unitary `A`, `1 ≤ ‖g‖` in the operator norm.
* `Matrix.unitaryGroupOf.isCompact_setOf_norm_sub_le` and
  `Matrix.unitaryGroupOf.isCompact_setOf_norm_le`:
  for invertible `A`, closed balls and norm balls `{g | ‖g‖ ≤ T}` of `unitaryGroupOf A` in the
  operator norm are compact.
* `Matrix.unitaryGroupOf.norm_conj_fromBlocksInl_le`: for unitary Gram matrices `A`, `D`,
  `‖w (g ⊕ 1) w⁻¹‖ ≤ 1 + ‖w‖ ^ 2 ‖g - 1‖` for `w` in the unitary group of `A ⊕ D`.
* `Matrix.unitaryGroupOf.continuous_conjEquiv`, `Matrix.unitaryGroupOf.continuous_transport`: the
  conjugation and transport maps between unitary groups of congruent forms are continuous.
* `TauCeti.Matrix.indefiniteUnitaryGroup.continuous_fromBlocksHom`: the block-diagonal embedding
  of `U(p) × U(q)` is continuous.
* `TauCeti.Matrix.indefiniteUnitaryGroup.isCompact_range_fromBlocksHom`: the block-diagonal
  subgroup `U(p) × U(q)` is compact.
* `TauCeti.Matrix.indefiniteUnitaryGroup.isCompact_center`: the centre of `U(p, q)` is compact.
* `TauCeti.Matrix.indefiniteUnitaryGroup.instLocallyCompactSpace` and
  `TauCeti.Matrix.indefiniteUnitaryGroup.instSecondCountableTopology`: over `ℝ` or `ℂ`, `U(p, q)`
  is locally compact and second countable.
* `TauCeti.Matrix.finite_connectedComponents_indefiniteUnitaryGroup_inf_ker_det_of_finite`: over
  `ℝ` or `ℂ`, if `U(p, q)` has finitely many connected components then so does `SU(p, q)`.
* `Matrix.unitaryGroupOf.instLocallyCompactSpaceDiagonal`: over `ℝ` or `ℂ`, for a sign vector
  `s`, the unitary group `U(diag s)` of the diagonal form is locally compact, so it carries Haar
  measures.

## Provenance

`Matrix.norm_val_inv_of_mem_unitaryGroupOf` and `Matrix.one_le_norm_val_of_mem_unitaryGroupOf` are
adapted from `New.U.norm_inv` and `New.U.one_le_norm` (file
`src/Lib/General/LinearAlgebra/HermitianMatrices.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the source
treats complex Hermitian involutions `J`, and the generalisation to unitary Gram matrices over `ℝ`
or `ℂ` is new here. `Matrix.unitaryGroupOf.isCompact_setOf_norm_le` is adapted from
`New.isCompact_U_norm_le` (file `src/Lib/DiscreteSeries/Haar/TotalMass.lean`) there, stated for
any invertible Gram matrix over `ℝ` or `ℂ` and generalised to closed balls around any matrix.
`Matrix.unitaryGroupOf.norm_conj_fromBlocksInl_le` is adapted from
`New.DiscreteSeries.norm_conj_inl_le` (file `src/New/Appendix/DiscreteSeries/PositionGroup.lean`,
same project), generalised from `ℂ`, a `Unit` second block and `‖g - 1‖ ≤ 1`.
`Matrix.det_eq_one_of_mem_unitaryGroupOf_of_posDef` is adapted from a step of
`New.Fock.fockInner_detTwist_pos` (file `src/Lib/Weil/Fock/OscillatorPair.lean`) in
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, Apache 2.0,
descended from grh-lean), generalised from the signed forms over `ℂ`.
`Matrix.exists_indefiniteUnitaryGroup_mulVec_eq_single_of_pos` adapts
`New.Exchange.exists_unitary_mulVec_eq_single` from
[lsernau/grh-lean, `NegativeIndices.lean` at `72fead1`][negative-indices]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[negative-indices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/NegativeIndices.lean
-/

public section

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section Congruence

variable {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {A A' : Matrix n n R} {b : GL n R} {K : Type*} [Semifield K] [Algebra K R] {t : K}

/-- The conjugation isomorphism `g ↦ b⁻¹ g b` between unitary groups of congruent forms is
continuous. -/
theorem unitaryGroupOf.continuous_conjEquiv (ht : t ≠ 0)
    (hb : star (b : Matrix n n R) * (t • A) * b = A') : Continuous (conjEquiv ht hb) :=
  (((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk
    fun g ↦ inv_mul_mul_mem hb g.property).congr fun g ↦ (conjEquiv_apply ht hb g).symm

/-- The bijection `g ↦ a g b` between unitary groups of congruent forms
(`Matrix.unitaryGroupOf.transport`) is continuous. -/
theorem unitaryGroupOf.continuous_transport (ht : t ≠ 0)
    (hb : star (b : Matrix n n R) * (t • A) * b = A') {a : GL n R}
    (hab : a * b ∈ unitaryGroupOf A') : Continuous (transport ht hb hab) :=
  ((continuous_const (y := (⟨a * b, hab⟩ : unitaryGroupOf A'))).mul
    (continuous_conjEquiv ht hb)).congr fun g ↦ (transport_apply ht hb hab g).symm

end Congruence

/-- **Membership in `unitaryGroupOf A` by polarization.** Over `ℝ` or `ℂ` and for Hermitian `A`,
`g ∈ unitaryGroupOf A` exactly when `⟨g z, g z⟩ = ⟨z, z⟩` for every `z`, where
`⟨z, z⟩ = star z ⬝ᵥ A *ᵥ z`. -/
theorem mem_unitaryGroupOf_iff_forall_dotProduct_self {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {g : GL n 𝕜} :
    g ∈ unitaryGroupOf A ↔ ∀ z : n → 𝕜,
      star ((g : Matrix n n 𝕜) *ᵥ z) ⬝ᵥ A *ᵥ (g *ᵥ z) = star z ⬝ᵥ A *ᵥ z := by
  refine ⟨fun h z => mem_unitaryGroupOf_iff_forall_dotProduct.mp h z z, fun h => ?_⟩
  set M : Matrix n n 𝕜 := (g : Matrix n n 𝕜)
  have hA' : (star M * A * M - A).IsHermitian := by
    refine IsHermitian.sub ?_ hA
    rw [star_eq_conjTranspose]
    exact isHermitian_conjTranspose_mul_mul M hA
  rw [mem_unitaryGroupOf_iff, ← sub_eq_zero, ← hA'.forall_star_dotProduct_mulVec_self_eq_zero_iff]
  intro z
  rw [sub_mulVec, dotProduct_sub, sub_eq_zero, ← h z, star_eq_conjTranspose,
    star_dotProduct_conjTranspose_mul_mul_mulVec]

/-- Over `ℝ` or `ℂ`, an element of the unitary group `unitaryGroupOf 1` preserves the squared
Euclidean norm `∑ i, ‖v i‖ ^ 2` of every vector `v`: its matrix lies in `unitaryGroup n 𝕜`
(`Matrix.sum_norm_sq_mulVec_of_mem_unitaryGroup`). -/
theorem sum_norm_sq_mulVec_of_mem_unitaryGroupOf_one {𝕜 : Type*} [RCLike 𝕜] {g : GL n 𝕜}
    (hg : g ∈ unitaryGroupOf (1 : Matrix n n 𝕜)) (v : n → 𝕜) :
    ∑ i, ‖((g : Matrix n n 𝕜) *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  sum_norm_sq_mulVec_of_mem_unitaryGroup
    (mem_unitaryGroup_iff'.2 (by simpa using mem_unitaryGroupOf_iff.1 hg)) v

/-- Over `ℝ` or `ℂ`, an element of `unitaryGroupOf A`, for invertible `A`, has determinant of
norm `1`: the determinant is a unitary scalar (`Matrix.det_mem_unitary_of_mem_unitaryGroupOf`). -/
theorem norm_det_eq_one_of_mem_unitaryGroupOf {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : IsUnit A) {g : GL n 𝕜} (hg : g ∈ unitaryGroupOf A) : ‖(g : Matrix n n 𝕜).det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (det_mem_unitary_of_mem_unitaryGroupOf hA hg)

open scoped ComplexOrder in
/-- Over `ℝ` or `ℂ`, a positive definite element of `unitaryGroupOf A`, for invertible `A`, has
determinant `1`: the determinant is positive and has norm `1`
(`Matrix.norm_det_eq_one_of_mem_unitaryGroupOf`). -/
theorem det_eq_one_of_mem_unitaryGroupOf_of_posDef {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : IsUnit A) {g : GL n 𝕜} (hg : g ∈ unitaryGroupOf A) (hg_pos : (g : Matrix n n 𝕜).PosDef) :
    (g : Matrix n n 𝕜).det = 1 := by
  obtain ⟨x, hx, hx_det⟩ := RCLike.nonneg_iff_exists_ofReal.1 hg_pos.det_pos.le
  have h_norm := norm_det_eq_one_of_mem_unitaryGroupOf hA hg
  rw [← hx_det, RCLike.norm_ofReal, abs_of_nonneg hx] at h_norm
  rw [← hx_det, h_norm, RCLike.ofReal_one]

section OperatorNorm

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- For a unitary Gram matrix `A`, an element `g` of `unitaryGroupOf A` and its inverse
`A⁻¹ * star g * A` have the same operator norm. -/
theorem norm_val_inv_of_mem_unitaryGroupOf (hA : A ∈ unitary (Matrix n n 𝕜)) {g : GL n 𝕜}
    (hg : g ∈ unitaryGroupOf A) :
    ‖((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖ = ‖(g : Matrix n n 𝕜)‖ := by
  rw [val_inv_of_mem_unitaryGroupOf (Unitary.isUnit_coe (U := ⟨A, hA⟩)) hg,
    inv_eq_left_inv (Unitary.star_mul_self_of_mem hA), CStarRing.norm_mul_mem_unitary _ hA,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hA), norm_star]

/-- For a unitary Gram matrix `A` of positive size, every element of `unitaryGroupOf A` has
operator norm at least `1`: `1 = ‖g * g⁻¹‖ ≤ ‖g‖ * ‖g⁻¹‖ = ‖g‖ ^ 2`. -/
theorem one_le_norm_val_of_mem_unitaryGroupOf [Nonempty n] (hA : A ∈ unitary (Matrix n n 𝕜))
    {g : GL n 𝕜} (hg : g ∈ unitaryGroupOf A) : 1 ≤ ‖(g : Matrix n n 𝕜)‖ := by
  have h : (1 : ℝ) ≤ ‖(g : Matrix n n 𝕜)‖ ^ 2 :=
    calc (1 : ℝ) = ‖((g * g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖ := by simp
      _ ≤ ‖(g : Matrix n n 𝕜)‖ * ‖((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)‖ := by
        rw [Units.val_mul]
        exact norm_mul_le _ _
      _ = ‖(g : Matrix n n 𝕜)‖ ^ 2 := by rw [norm_val_inv_of_mem_unitaryGroupOf hA hg, sq]
  exact (one_le_sq_iff₀ (norm_nonneg _)).1 h

/-- **Closed balls of `unitaryGroupOf A` are compact.** For an invertible matrix `A`, the elements
`g` of `unitaryGroupOf A` with `‖g - x‖ ≤ r` in the operator norm form a compact set, as
`unitaryGroupOf A` is closed in the matrices. -/
theorem unitaryGroupOf.isCompact_setOf_norm_sub_le (hA : IsUnit A) (x : Matrix n n 𝕜) (r : ℝ) :
    IsCompact {g : unitaryGroupOf A | ‖((g : GL n 𝕜) : Matrix n n 𝕜) - x‖ ≤ r} := by
  have : ProperSpace (Matrix n n 𝕜) := FiniteDimensional.proper_rclike 𝕜 _
  have hset : {g : unitaryGroupOf A | ‖((g : GL n 𝕜) : Matrix n n 𝕜) - x‖ ≤ r} =
      (fun g : unitaryGroupOf A ↦ ((g : GL n 𝕜) : Matrix n n 𝕜)) ⁻¹' Metric.closedBall x r := by
    ext g
    exact mem_closedBall_iff_norm.symm
  rw [hset]
  exact (unitaryGroupOf.isClosedEmbedding_val hA).isCompact_preimage (isCompact_closedBall x r)

/-- **Norm balls of `unitaryGroupOf A` are compact.** For an invertible matrix `A`, the elements
`g` of `unitaryGroupOf A` with `‖g‖ ≤ T` in the operator norm form a compact set. -/
theorem unitaryGroupOf.isCompact_setOf_norm_le (hA : IsUnit A) (T : ℝ) :
    IsCompact {g : unitaryGroupOf A | ‖((g : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ T} := by
  simpa using unitaryGroupOf.isCompact_setOf_norm_sub_le hA 0 T

/-- For unitary Gram matrices `A` and `D`, `w ∈ unitaryGroupOf (fromBlocks A 0 0 D)`, and
`g ∈ unitaryGroupOf A`, the `ℓ²` operator norm of `w * fromBlocksInl A D g * w⁻¹` is at most
`1 + ‖w‖ ^ 2 * ‖g - 1‖`. -/
theorem unitaryGroupOf.norm_conj_fromBlocksInl_le {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A ∈ unitary (Matrix m m 𝕜))
    {D : Matrix n n 𝕜} (hD : D ∈ unitary (Matrix n n 𝕜))
    (w : unitaryGroupOf (fromBlocks A 0 0 D)) (g : unitaryGroupOf A) :
    ‖(((w * unitaryGroupOf.fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜)‖ ≤
      1 + ‖((w : GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜)‖ ^ 2 *
        ‖((g : GL m 𝕜) : Matrix m m 𝕜) - 1‖ := by
  let J : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks A 0 0 D
  have hJ : J ∈ unitary (Matrix (m ⊕ n) (m ⊕ n) 𝕜) :=
    fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hA, hD⟩
  let W : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := ((w : GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜)
  let Y : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks (((g : GL m 𝕜) : Matrix m m 𝕜) - 1) 0 0 0
  have hinv : ‖(((w⁻¹ : unitaryGroupOf J) : GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜)‖ = ‖W‖ := by
    simpa [W, Subgroup.coe_inv] using norm_val_inv_of_mem_unitaryGroupOf hJ w.property
  -- The conjugate minus `1` is `W Y w⁻¹`. It is stated with the names `W`, `Y`, which unfold to
  -- the right side of `conj_fromBlocksInl_sub_one`, so the rewrite below matches syntactically.
  have hconj : (((w * unitaryGroupOf.fromBlocksInl A D g * w⁻¹ : unitaryGroupOf J) :
      GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜) - 1 =
        W * Y * (((w⁻¹ : unitaryGroupOf J) : GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :=
    unitaryGroupOf.conj_fromBlocksInl_sub_one w g
  calc ‖(((w * unitaryGroupOf.fromBlocksInl A D g * w⁻¹ : unitaryGroupOf J) : GL (m ⊕ n) 𝕜) :
          Matrix (m ⊕ n) (m ⊕ n) 𝕜)‖
      = ‖1 + W * Y * (((w⁻¹ : unitaryGroupOf J) : GL (m ⊕ n) 𝕜) :
          Matrix (m ⊕ n) (m ⊕ n) 𝕜)‖ := by
        rw [← hconj, add_sub_cancel]
    _ ≤ ‖(1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜)‖ + ‖W * Y * (((w⁻¹ : unitaryGroupOf J) :
          GL (m ⊕ n) 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜)‖ := norm_add_le _ _
    _ ≤ 1 + ‖W‖ * ‖Y‖ * ‖W‖ := by
        refine add_le_add l2_opNorm_one_le ?_
        calc ‖W * Y * _‖ ≤ ‖W * Y‖ * ‖_‖ := norm_mul_le _ _
          _ ≤ ‖W‖ * ‖Y‖ * ‖W‖ := by
              rw [hinv]; exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 + ‖W‖ * ‖((g : GL m 𝕜) : Matrix m m 𝕜) - 1‖ * ‖W‖ := by
        gcongr; exact (l2_opNorm_fromBlocks_zero₁₂_zero₂₁_zero₂₂ _).le
    _ = 1 + ‖W‖ ^ 2 * ‖((g : GL m 𝕜) : Matrix m m 𝕜) - 1‖ := by ring

end OperatorNorm

/-- Over `ℝ` or `ℂ`, for a sign vector `s`, the unitary group `U(diag s)` of the diagonal form is
locally compact, being a closed subset of the matrices
(`Matrix.unitaryGroupOf.isClosedEmbedding_val`). -/
instance unitaryGroupOf.instLocallyCompactSpaceDiagonal {𝕜 : Type*} [RCLike 𝕜] (s : n → ℤˣ) :
    LocallyCompactSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : 𝕜))) :=
  (unitaryGroupOf.isClosedEmbedding_val
    (TauCeti.isUnit_diagonal_intCast_units s)).locallyCompactSpace

end Matrix

namespace LieAlgebra.Orthogonal

/-- **The values of the indefinite Hermitian form.** Over `ℝ` or `ℂ`, the form
`⟨z, z⟩ = star z ⬝ᵥ J *ᵥ z` of `J = indefiniteDiagonal p q 𝕜` is the real number
`Σ_{i ∈ p} ‖zᵢ‖² - Σ_{j ∈ q} ‖zⱼ‖²`. -/
theorem star_dotProduct_indefiniteDiagonal_mulVec_self {p q 𝕜 : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [RCLike 𝕜] (z : p ⊕ q → 𝕜) :
    star z ⬝ᵥ indefiniteDiagonal p q 𝕜 *ᵥ z =
      ((∑ i, ‖z (Sum.inl i)‖ ^ 2 - ∑ j, ‖z (Sum.inr j)‖ ^ 2 : ℝ) : 𝕜) := by
  simp [dotProduct, Fintype.sum_sum_type, indefiniteDiagonal, mulVec_diagonal, RCLike.conj_mul,
    sub_eq_add_neg]

/-- For the form of signature `(p, q)`, a nonpositive vector with zero negative coordinates
vanishes. -/
theorem eq_zero_of_re_indefiniteDiagonal_nonpos_of_forall_inr_eq_zero {p q 𝕜 : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [RCLike 𝕜] {x : p ⊕ q → 𝕜}
    (hx : RCLike.re (star x ⬝ᵥ indefiniteDiagonal p q 𝕜 *ᵥ x) ≤ 0)
    (hneg : ∀ j : q, x (.inr j) = 0) : x = 0 := by
  rw [star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re] at hx
  simp only [hneg, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, sub_zero] at hx
  have hpos : (fun i : p ↦ x (.inl i)) = 0 :=
    by_contra fun h ↦ (TauCeti.sum_norm_sq_pos h).not_ge hx
  exact funext (Sum.forall.2 ⟨congrFun hpos, hneg⟩)

/-- For the form of signature `(p, q)`, a nonnegative vector with zero positive coordinates
vanishes. -/
theorem eq_zero_of_re_indefiniteDiagonal_nonneg_of_forall_inl_eq_zero {p q 𝕜 : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [RCLike 𝕜] {x : p ⊕ q → 𝕜}
    (hx : 0 ≤ RCLike.re (star x ⬝ᵥ indefiniteDiagonal p q 𝕜 *ᵥ x))
    (hpos : ∀ i : p, x (.inl i) = 0) : x = 0 := by
  rw [star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re] at hx
  simp only [hpos, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_sub,
    Left.nonneg_neg_iff] at hx
  have hneg : (fun j : q ↦ x (.inr j)) = 0 :=
    by_contra fun h ↦ (TauCeti.sum_norm_sq_pos h).not_ge hx
  exact funext (Sum.forall.2 ⟨hpos, congrFun hneg⟩)

end LieAlgebra.Orthogonal

namespace Matrix

open LieAlgebra.Orthogonal

open scoped ComplexOrder in
/-- An indefinite unitary matrix carries a vector of positive square onto any specified
positive coordinate line. -/
theorem exists_indefiniteUnitaryGroup_mulVec_eq_single_of_pos {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (y : p ⊕ q → 𝕜) (i : p) (hy : 0 < star y ⬝ᵥ indefiniteDiagonal p q 𝕜 *ᵥ y) :
    ∃ (u : TauCeti.Matrix.indefiniteUnitaryGroup p q 𝕜) (c : 𝕜), c ≠ 0 ∧
      (u.val : Matrix (p ⊕ q) (p ⊕ q) 𝕜) *ᵥ y = Pi.single (Sum.inl i) c := by
  let J := indefiniteDiagonal p q 𝕜
  obtain ⟨c, hc, hc₂⟩ := RCLike.exists_ofReal_mul_self_eq_of_pos hy
  have hxy : star (Pi.single (Sum.inl i) (c : 𝕜)) ⬝ᵥ
      J *ᵥ Pi.single (Sum.inl i) (c : 𝕜) = star y ⬝ᵥ J *ᵥ y := by
    rw [← hc₂, Pi.star_single, single_dotProduct]
    simp [J, indefiniteDiagonal]
  obtain ⟨u, hu⟩ := unitaryGroupOf.exists_mulVec_eq_of_eq_of_ne_zero
    isHermitian_indefiniteDiagonal hxy (ne_of_gt hy)
  exact ⟨u, c, RCLike.ofReal_ne_zero.mpr hc.ne', hu⟩

/-- A nonpositive vector orthogonal to an independent nonpositive family of at least `#q`
columns belongs to its column space. -/
theorem mem_range_mulVecLin_of_nonpos_of_conjTranspose_mulVec_eq_zero
    {p q 𝕜 : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [RCLike 𝕜]
    {m : Type*} [Fintype m] (F : Matrix (p ⊕ q) m 𝕜) (hq : Fintype.card q ≤ Fintype.card m)
    (hF : Function.Injective F.mulVec)
    (hnonpos : ∀ c, RCLike.re (star c ⬝ᵥ (Fᴴ * indefiniteDiagonal p q 𝕜 * F) *ᵥ c) ≤ 0)
    {x : p ⊕ q → 𝕜} (hx : RCLike.re (star x ⬝ᵥ indefiniteDiagonal p q 𝕜 *ᵥ x) ≤ 0)
    (horth : Fᴴ *ᵥ (indefiniteDiagonal p q 𝕜 *ᵥ x) = 0) :
    x ∈ LinearMap.range F.mulVecLin := by
  let J := indefiniteDiagonal p q 𝕜
  let f := (F.submatrix Sum.inr id).mulVecLin
  have hf_apply (v : m → 𝕜) (j : q) : f v j = (F *ᵥ v) (.inr j) := rfl
  have hQ (v : m → 𝕜) : RCLike.re (star (F *ᵥ v) ⬝ᵥ J *ᵥ (F *ᵥ v)) ≤ 0 := by
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec]
    exact hnonpos v
  have hf : Function.Injective f := by
    refine (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv ↦ ?_))
    apply hF
    simpa using eq_zero_of_re_indefiniteDiagonal_nonpos_of_forall_inr_eq_zero (hQ v)
      (fun j ↦ (hf_apply v j).symm.trans (congrFun hv j))
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_fintype_fun_eq_card] at hdim
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa only [Module.finrank_fintype_fun_eq_card] using hdim.antisymm hq) (f := f)).mp hf
  obtain ⟨v, hv⟩ := hsurj (fun j ↦ x (.inr j))
  -- Subtract the unique vector of the column space with the same negative coordinates.
  let y := F *ᵥ v
  have hy : star y = star v ᵥ* Fᴴ := by simp [y, star_mulVec]
  have hyx : star y ⬝ᵥ J *ᵥ x = 0 := by
    rw [hy, ← dotProduct_mulVec, horth, dotProduct_zero]
  have hxy : star x ⬝ᵥ J *ᵥ y = 0 := by
    have hJ : J.IsHermitian := isHermitian_indefiniteDiagonal
    rw [← hJ.star_dotProduct_mulVec_comm y x, hyx, star_zero]
  have hsub : RCLike.re (star (x - y) ⬝ᵥ J *ᵥ (x - y)) ≤ 0 := by
    simp only [mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, hxy, hyx,
      sub_zero, zero_sub, sub_neg_eq_add, map_add]
    exact add_nonpos hx (hQ v)
  have hzero := eq_zero_of_re_indefiniteDiagonal_nonpos_of_forall_inr_eq_zero hsub
    (fun j ↦ sub_eq_zero.mpr ((congrFun hv j).symm.trans (hf_apply v j)))
  exact ⟨v, (sub_eq_zero.mp hzero).symm⟩

end Matrix

namespace TauCeti

namespace Matrix

namespace indefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The block-diagonal embedding of `U(p) × U(q)` in `U(p, q)` is continuous. -/
theorem continuous_fromBlocksHom {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R]
    [ContinuousStar R] : Continuous (fromBlocksHom p q R) :=
  continuous_induced_rng.mpr <|
    (Unitary.continuous_toUnits.comp UnitaryGroup.continuous_sum).congr fun _ =>
      Units.ext <| by simp

/-- **The block-diagonal subgroup `U(p) × U(q)` of `U(p, q)` is compact** over `ℝ` or `ℂ`. -/
theorem isCompact_range_fromBlocksHom {𝕜 : Type*} [RCLike 𝕜] :
    IsCompact ((fromBlocksHom p q 𝕜).range : Set (indefiniteUnitaryGroup p q 𝕜)) := by
  rw [MonoidHom.coe_range]
  exact isCompact_range continuous_fromBlocksHom

/-- **The centre of `U(p, q)` is compact** over `ℝ` or `ℂ`: it is the image of the compact group of
unit scalars. -/
theorem isCompact_center {𝕜 : Type*} [RCLike 𝕜] :
    IsCompact (Subgroup.center (indefiniteUnitaryGroup p q 𝕜) :
      Set (indefiniteUnitaryGroup p q 𝕜)) := by
  refine isCompact_range_fromBlocksHom.of_isClosed_subset Subgroup.isClosed_center fun g hg ↦ ?_
  rw [SetLike.mem_coe] at hg
  rw [center_eq_range_scalarHom] at hg
  obtain ⟨u, rfl⟩ := hg
  rw [SetLike.mem_coe, mem_range_fromBlocksHom_iff]
  ext i j
  simp [Matrix.toBlocks₂₁]

/-- `U(p, q)` over `ℝ` or `ℂ` is locally compact, being a closed subset of the matrices
(`Matrix.unitaryGroupOf.isClosedEmbedding_val`). -/
instance instLocallyCompactSpace {𝕜 : Type*} [RCLike 𝕜] :
    LocallyCompactSpace (indefiniteUnitaryGroup p q 𝕜) :=
  (unitaryGroupOf.isClosedEmbedding_val
    LieAlgebra.Orthogonal.isUnit_indefiniteDiagonal).locallyCompactSpace

/-- `U(p, q)` over `ℝ` or `ℂ` is second countable, being a subspace of the matrices. -/
instance instSecondCountableTopology {𝕜 : Type*} [RCLike 𝕜] :
    SecondCountableTopology (indefiniteUnitaryGroup p q 𝕜) :=
  (unitaryGroupOf.isClosedEmbedding_val
    LieAlgebra.Orthogonal.isUnit_indefiniteDiagonal).isEmbedding.secondCountableTopology

end indefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

open _root_.Matrix.GeneralLinearGroup in
/-- Over `ℝ` or `ℂ`, if `U(p, q)` has finitely many connected components then so does `SU(p, q)`,
the subgroup of elements of determinant `1`: it is a continuous image of `U(p, q)`, by dividing
one column of a matrix by its determinant. -/
theorem finite_connectedComponents_indefiniteUnitaryGroup_inf_ker_det_of_finite {𝕜 : Type*}
    [RCLike 𝕜] (h : Finite (ConnectedComponents (indefiniteUnitaryGroup p q 𝕜))) :
    Finite (ConnectedComponents ↥(indefiniteUnitaryGroup p q 𝕜 ⊓
      MonoidHom.ker (det : GL (p ⊕ q) 𝕜 →* 𝕜ˣ))) := by
  rcases isEmpty_or_nonempty (p ⊕ q) with _ | ⟨⟨i₀⟩⟩
  · have : Subsingleton (GL (p ⊕ q) 𝕜) := ⟨fun g h ↦ Units.ext (Subsingleton.elim _ _)⟩
    infer_instance
  let D (g : GL (p ⊕ q) 𝕜) : GL (p ⊕ q) 𝕜 :=
    GeneralLinearGroup.diagonal (Pi.mulSingle i₀ (det g)⁻¹)
  have hDdet (g) : det (D g) = (det g)⁻¹ := det_diagGL_mulSingle _ _
  have hD (g) (hg : g ∈ indefiniteUnitaryGroup p q 𝕜) : D g ∈ indefiniteUnitaryGroup p q 𝕜 := by
    have h1 : ‖(g : _root_.Matrix (p ⊕ q) (p ⊕ q) 𝕜).det‖ = 1 :=
      _root_.Matrix.norm_det_eq_one_of_mem_unitaryGroupOf
        LieAlgebra.Orthogonal.isUnit_indefiniteDiagonal hg
    have h2 : star (g : _root_.Matrix (p ⊕ q) (p ⊕ q) 𝕜).det *
        (g : _root_.Matrix (p ⊕ q) (p ⊕ q) 𝕜).det = 1 := by
      rw [RCLike.star_def, RCLike.conj_mul, h1]
      simp
    rw [_root_.Matrix.mem_unitaryGroupOf_iff, coe_diagonal_apply,
      star_diagonal_mul_indefiniteDiagonal_mul_diagonal_eq_iff]
    intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [Pi.mulSingle_eq_same, Units.val_inv_eq_inv_val, val_det_apply, star_inv₀,
        ← mul_inv, h2, inv_one]
    · simp [hi]
  let f (g : indefiniteUnitaryGroup p q 𝕜) : ↥(indefiniteUnitaryGroup p q 𝕜 ⊓
      MonoidHom.ker (det : GL (p ⊕ q) 𝕜 →* 𝕜ˣ)) :=
    ⟨g * D g, mul_mem g.property (hD _ g.property),
      MonoidHom.mem_ker.2 (by rw [map_mul, hDdet, mul_inv_cancel])⟩
  have hf : Continuous f :=
    (continuous_subtypeVal.mul (continuous_diagGL.comp ((continuous_mulSingle i₀).comp
      (GeneralLinearGroup.continuous_det.comp continuous_subtypeVal).inv))).subtype_mk _
  refine hf.finite_connectedComponents_of_surjective fun g ↦ ⟨⟨g, g.property.1⟩, ?_⟩
  refine Subtype.ext ?_
  simp only [f, D, MonoidHom.mem_ker.1 g.property.2, inv_one, Pi.mulSingle_one, map_one, mul_one]

end Matrix

end TauCeti
