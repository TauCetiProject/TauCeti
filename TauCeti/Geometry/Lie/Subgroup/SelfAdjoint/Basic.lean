/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Matrix
public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Hermitian.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Geometry.Lie.Exponential.Unitary

/-!
# Self-adjoint linear groups

A subgroup `G` of `GL m ℝ`, for a finite index type `m`, is a *self-adjoint linear group*
(`Subgroup.IsSelfAdjointLinearGroup`) if it is closed, stable under transposition, and has finitely
many connected components. Examples are `GL(n, ℝ)`, `SL(n, ℝ)`, `O(p, q)`, `Sp(2n, ℝ)`, and
`SU(p, q)` embedded in the real matrices of twice the size.

Transposition is written `star`, which over `ℝ` is the transpose. Let
`𝔤 = {X | ∀ t : ℝ, exp (t X) ∈ G}` be the Lie algebra of `G` (`Subgroup.linearLieAlgebra`), and let
`K = G ⊓ O(m)`, where `O(m)` is written `unitarySubgroup (GL m ℝ)`.

The hypotheses are used as follows.

* `K` is the fixed group of `θ g = (gᵀ)⁻¹` in `G`, for any `G`, and is compact when `G` is closed.
* The Lie algebra of `K` is the skew part of `𝔤`, for any `G`. When `G` is transpose-stable, so is
  `𝔤`, and when `G` is moreover closed, `𝔤` is the direct sum of its symmetric and skew parts.
  The trace form `tr (X Y)` is positive definite on the first and negative definite on the second,
  and the two are orthogonal.
* When `G` is closed and transpose-stable, `𝔤` is reductive: it is the direct sum of its centre and
  its derived algebra, which is semisimple.
* Finiteness of the set of components is needed for the polar decomposition: every `g ∈ G` is
  uniquely `k * exp X` with `k ∈ K` and `X ∈ 𝔤` symmetric.

The homeomorphism `K × 𝔭 ≃ₜ G` behind the polar decomposition is
`Subgroup.cartanHomeomorphOfIsClosed`.

## Main definitions

* `Subgroup.IsSelfAdjointLinearGroup`.

## Main results

* `Subgroup.IsSelfAdjointLinearGroup.existsUnique_mul_expUnit`: the polar decomposition.
* `Subgroup.IsSelfAdjointLinearGroup.isCompact_inf_unitarySubgroup`.
* `Subgroup.IsSelfAdjointLinearGroup.existsUnique_isSymm_add_skew`: `𝔤 = 𝔭 ⊕ 𝔨`.
* `Subgroup.IsSelfAdjointLinearGroup.isCompl_center_derivedSeries`,
  `Subgroup.IsSelfAdjointLinearGroup.isSemisimple_derivedSeries`: `𝔤` is reductive.
* `Subgroup.iSup_eigenspace_ad_eq_top`: `ad X` is diagonalizable on `𝔤` for symmetric `X ∈ 𝔤`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Ch. 2 §2.1.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup TauCeti

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : Type*} [Fintype m]

namespace Matrix

/-! ### The trace form on symmetric and skew matrices -/

/-- The trace form `tr (X Y)` is positive definite on real symmetric matrices. -/
theorem IsSymm.trace_mul_self_pos {X : Matrix m m ℝ} (hX : X.IsSymm) (h0 : X ≠ 0) :
    0 < (X * X).trace := by
  have h : (X * X).trace = (X * Xᴴ).trace := by
    rw [conjTranspose_eq_transpose_of_trivial, hX.eq]
  exact h ▸ (posSemidef_self_mul_conjTranspose X).trace_nonneg.lt_of_ne'
    (mt trace_mul_conjTranspose_self_eq_zero_iff.1 h0)

/-- The trace form `tr (X Y)` is negative definite on real skew matrices. -/
theorem trace_mul_self_neg_of_transpose_eq_neg {X : Matrix m m ℝ} (hX : Xᵀ = -X) (h0 : X ≠ 0) :
    (X * X).trace < 0 := by
  have h : (X * X).trace = -(X * Xᴴ).trace := by
    rw [conjTranspose_eq_transpose_of_trivial, hX, mul_neg, trace_neg, neg_neg]
  exact h ▸ neg_neg_of_pos ((posSemidef_self_mul_conjTranspose X).trace_nonneg.lt_of_ne'
    (mt trace_mul_conjTranspose_self_eq_zero_iff.1 h0))

/-- A symmetric and a skew matrix are orthogonal for the trace form `tr (X Y)`. -/
theorem IsSymm.trace_mul_eq_zero {X Y : Matrix m m ℝ} (hX : X.IsSymm) (hY : Yᵀ = -Y) :
    (X * Y).trace = 0 :=
  IsHermitian.re_trace_mul_eq_zero_of_conjTranspose_eq_neg (𝕜 := ℝ)
    ((conjTranspose_eq_transpose_of_trivial X).trans hX)
    ((conjTranspose_eq_transpose_of_trivial Y).trans hY)

end Matrix

variable [DecidableEq m]

namespace Subgroup

variable {G : Subgroup (GL m ℝ)}

/-- A **self-adjoint linear group**: a closed subgroup of `GL m ℝ` that is stable under
transposition and has finitely many connected components. -/
structure IsSelfAdjointLinearGroup (G : Subgroup (GL m ℝ)) : Prop where
  /-- `G` is closed in `GL m ℝ`. -/
  isClosed : IsClosed (G : Set (GL m ℝ))
  /-- `G` is stable under transposition, which over `ℝ` is `star`. -/
  star_mem : ∀ g ∈ G, star g ∈ G
  /-- `G` has finitely many connected components. -/
  finite_connectedComponents : Finite (ConnectedComponents G)

/-! ### Results that do not need all three conditions -/

/-- `K = G ∩ O(m)` is the fixed group in `G` of the involution `θ g = (gᵀ)⁻¹`. -/
theorem mem_inf_unitarySubgroup_iff_inverseTranspose_eq {g : GL m ℝ} :
    g ∈ G ⊓ unitarySubgroup (GL m ℝ) ↔ g ∈ G ∧ inverseTranspose g = g := by
  rw [mem_inf, mem_unitarySubgroup_GL_iff_inverseTranspose_eq]
  have h : Matrix.GeneralLinearGroup.map (starRingEnd ℝ) g = g := by ext; simp
  rw [h]

/-- The Lie algebra of `K = G ∩ O(m)` is the skew part of the Lie algebra of `G`. -/
theorem mem_linearLieAlgebra_inf_unitarySubgroup_iff {X : Matrix m m ℝ} :
    X ∈ (G ⊓ unitarySubgroup (GL m ℝ)).linearLieAlgebra ↔
      X ∈ G.linearLieAlgebra ∧ Xᵀ = -X := by
  simp only [mem_linearLieAlgebra_iff, mem_inf, forall_and]
  refine and_congr_right fun _ ↦ ?_
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, ← skewAdjoint.mem_iff,
    ← forall_exp_smul_mem_unitary_iff_mem_skewAdjoint]
  simp only [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, expUnit_coe]

/-- For a symmetric element `X` of the Lie algebra of any subgroup of `GL m ℝ`, `ad X` is
diagonalizable over `ℝ`. On all matrices this is
`Matrix.IsHermitian.iSup_eigenspace_mulLeft_sub_mulRight_eq_top`. -/
theorem iSup_eigenspace_ad_eq_top {X : G.linearLieSubalgebra}
    (hX : (X : Matrix m m ℝ).IsSymm) :
    ⨆ μ : ℝ, Module.End.eigenspace (LieAlgebra.ad ℝ G.linearLieSubalgebra X) μ = ⊤ := by
  have h := IsHermitian.iSup_eigenspace_mulLeft_sub_mulRight_eq_top (𝕜 := ℝ)
    ((conjTranspose_eq_transpose_of_trivial (X : Matrix m m ℝ)).trans hX)
  have hmem (Y) (hY : Y ∈ G.linearLieSubalgebra.toSubmodule) :
      (LinearMap.mulLeft ℝ (X : Matrix m m ℝ) - LinearMap.mulRight ℝ (X : Matrix m m ℝ)) Y ∈
        G.linearLieSubalgebra.toSubmodule :=
    G.linearLieSubalgebra.lie_mem X.property hY
  have had : LieAlgebra.ad ℝ G.linearLieSubalgebra X = LinearMap.restrict _ hmem :=
    LinearMap.ext fun Y ↦ Subtype.ext rfl
  rw [had]
  exact Module.End.genEigenspace_restrict_eq_top (k := 1) hmem h

namespace IsSelfAdjointLinearGroup

variable (hG : G.IsSelfAdjointLinearGroup)

include hG

/-- Transposition maps `G` onto itself. -/
theorem star_mem_iff {g : GL m ℝ} : star g ∈ G ↔ g ∈ G :=
  ⟨fun h ↦ star_star g ▸ hG.star_mem _ h, hG.star_mem g⟩

/-- `G` is stable under `θ g = (gᵀ)⁻¹`. -/
theorem inverseTranspose_mem {g : GL m ℝ} (hg : g ∈ G) : inverseTranspose g ∈ G := by
  have h : inverseTranspose g = (star g)⁻¹ := by
    rw [← star_inv]
    refine Units.ext ?_
    rw [coe_inverseTranspose, Units.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  exact h ▸ G.inv_mem (hG.star_mem g hg)

/-- Being a self-adjoint linear group does not depend on the labelling of the coordinates. -/
theorem map_reindexGL {n : Type*} [Fintype n] [DecidableEq n] (e : m ≃ n) :
    (G.map (e.reindexGL ℝ : GL m ℝ →* GL n ℝ)).IsSelfAdjointLinearGroup where
  isClosed := Equiv.isClosed_map_reindexGL hG.isClosed
  star_mem := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨star g, hG.star_mem g hg, by ext; simp⟩
  finite_connectedComponents := by
    have := hG.finite_connectedComponents
    have hc : Continuous (G.equivMapOfInjective (e.reindexGL ℝ : GL m ℝ →* GL n ℝ)
        (e.reindexGL ℝ).injective) :=
      (Equiv.continuous_reindexGL.comp continuous_subtypeVal).subtype_mk _
    exact hc.finite_connectedComponents_of_surjective (MulEquiv.surjective _)

/-- `K = G ∩ O(m)` is compact. -/
theorem isCompact_inf_unitarySubgroup :
    IsCompact ((G ⊓ unitarySubgroup (GL m ℝ) : Subgroup (GL m ℝ)) : Set (GL m ℝ)) :=
  isCompact_unitarySubgroup.inter_left hG.isClosed

/-- `K = G ∩ O(m)` is a maximal compact subgroup of `G`. -/
theorem maximal_isCompact_subgroupOf :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G))
      ((unitarySubgroup (GL m ℝ)).subgroupOf G) :=
  maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed hG.isClosed hG.star_mem
    hG.finite_connectedComponents

/-- **The polar decomposition of a self-adjoint linear group**: every `g ∈ G` is uniquely
`k * exp X` with `k ∈ G ∩ O(m)` and `X` a symmetric element of the Lie algebra of `G`. -/
theorem existsUnique_mul_expUnit {g : GL m ℝ} (hg : g ∈ G) :
    ∃! p : GL m ℝ × Matrix m m ℝ, p.1 ∈ G ⊓ unitarySubgroup (GL m ℝ) ∧
      p.2 ∈ G.linearLieAlgebra ∧ p.2.IsSymm ∧ g = p.1 * expUnit p.2 := by
  have hsymm (X : Matrix m m ℝ) : IsSelfAdjoint X ↔ X.IsSymm := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, IsSymm]
  obtain ⟨⟨k, X⟩, hkX, huniq⟩ := G.existsUnique_unitary_mul_exp_of_isClosed hG.isClosed
    hG.star_mem hG.finite_connectedComponents hg
  have hX := mem_hermitianLieSubmodule.1 X.property
  refine ⟨(Unitary.toUnits (k : unitary (Matrix m m ℝ)), X),
    ⟨⟨mem_unitaryPart.1 k.property, ?_⟩, (mem_linearLieSubalgebra_iff hG.isClosed).1 hX.2,
      (hsymm _).1 hX.1, Units.ext ?_⟩, ?_⟩
  · exact mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 k.val.property
  · simpa using hkX
  · rintro ⟨k', X'⟩ ⟨hk', hX', hs, h⟩
    let u : unitary (Matrix m m ℝ) := ⟨k', mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk'.2⟩
    have hu : Unitary.toUnits u = k' := Units.ext rfl
    have := huniq (⟨u, mem_unitaryPart.2 (hu ▸ hk'.1)⟩,
      ⟨X', mem_hermitianLieSubmodule.2
        ⟨(hsymm _).2 hs, (mem_linearLieSubalgebra_iff hG.isClosed).2 hX'⟩⟩)
      (by simpa using congrArg Units.val h)
    rw [Prod.ext_iff] at this
    refine Prod.ext (Units.ext ?_) (congrArg Subtype.val this.2)
    exact congrArg Subtype.val (congrArg Subtype.val this.1)

/-! ### The Lie algebra -/

/-- The Lie algebra of `G` is stable under transposition. -/
theorem transpose_mem_linearLieAlgebra {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra) :
    Xᵀ ∈ G.linearLieAlgebra := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact star_mem_linearLieAlgebra hG.star_mem hX

/-- The Lie algebra of `G`, as a Lie subalgebra of the matrices, is stable under (conjugate)
transposition. -/
theorem conjTranspose_mem_linearLieSubalgebra {X : Matrix m m ℝ} (hX : X ∈ G.linearLieSubalgebra) :
    Xᴴ ∈ G.linearLieSubalgebra :=
  star_mem_linearLieSubalgebra hG.isClosed hG.star_mem hX

/-- **The Lie algebra of a self-adjoint linear group is the direct sum of its symmetric and skew
parts.** Every `X ∈ 𝔤` is uniquely `P + Z` with `P, Z ∈ 𝔤`, `P` symmetric and `Z` skew. -/
theorem existsUnique_isSymm_add_skew {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra) :
    ∃! p : Matrix m m ℝ × Matrix m m ℝ, (p.1 ∈ G.linearLieAlgebra ∧ p.1.IsSymm) ∧
      (p.2 ∈ G.linearLieAlgebra ∧ p.2ᵀ = -p.2) ∧ X = p.1 + p.2 := by
  have hT := hG.transpose_mem_linearLieAlgebra hX
  refine ⟨((2⁻¹ : ℝ) • (X + Xᵀ), (2⁻¹ : ℝ) • (X + -Xᵀ)),
    ⟨⟨smul_mem_linearLieAlgebra _ (add_mem_linearLieAlgebra hG.isClosed hX hT), ?_⟩,
      ⟨smul_mem_linearLieAlgebra _ (add_mem_linearLieAlgebra hG.isClosed hX
        (neg_mem_linearLieAlgebra hT)), ?_⟩, ?_⟩, ?_⟩
  · simp [IsSymm, add_comm]
  · simp [← smul_neg]
  · dsimp only
    module
  · rintro ⟨P, Z⟩ ⟨⟨-, hP⟩, ⟨-, hZ⟩, rfl⟩
    dsimp only at hP hZ
    refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [transpose_add, hP.eq, hZ] <;> module

/-- `X ↦ -Xᵀ` is a reductive Cartan involution of the Lie algebra of `G`. -/
theorem isReductiveCartanInvolution :
    (G.linearLieSubalgebra.restrictNegConjTranspose
      fun _ ↦ hG.conjTranspose_mem_linearLieSubalgebra).IsReductiveCartanInvolution :=
  G.linearLieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose _

/-- The Lie algebra of a self-adjoint linear group is the direct sum of its centre and its derived
algebra. -/
theorem isCompl_center_derivedSeries :
    IsCompl (LieAlgebra.center ℝ G.linearLieSubalgebra)
      (LieAlgebra.derivedSeries ℝ G.linearLieSubalgebra 1) :=
  hG.isReductiveCartanInvolution.isCompl_center_derivedSeries

/-- The derived algebra of the Lie algebra of a self-adjoint linear group is semisimple. -/
theorem isSemisimple_derivedSeries :
    LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ G.linearLieSubalgebra 1) :=
  hG.isReductiveCartanInvolution.isSemisimple_derivedSeries

end IsSelfAdjointLinearGroup

end Subgroup
