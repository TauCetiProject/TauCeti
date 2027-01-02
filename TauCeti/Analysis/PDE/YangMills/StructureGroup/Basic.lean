/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Algebra.Lie.BracketNorm
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef
public import TauCeti.Topology.Algebra.Lie.Bracket
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic

/-!
# Compact matrix structure groups

The gauge theory of connections on Euclidean space takes as structure group a compact group `G`
of unitary matrices, with Lie algebra `𝔤 = {X : exp (t X) ∈ G for all real t}` acting on itself
by `Ad(g) X = g X g⁻¹`, together with an inner product `⟨·,·⟩` on `𝔤` that is invariant
under `Ad(G)`. Curvatures are `𝔤`-valued two-forms transforming homogeneously by `Ad(g)`, so
their pointwise norms `|F|² = ∑_{i < j} ⟨Fᵢⱼ, Fᵢⱼ⟩` formed with this inner product are gauge
invariant; by contrast, the gauge transformation of a connection includes an inhomogeneous
derivative term `-(∂ g) g⁻¹` alongside `Ad(g) A`, so the pointwise norm of a connection is not
gauge invariant.

This file bundles such a triple as `TauCeti.CompactMatrixStructureGroup n`: a closed subgroup of
`Matrix.unitaryGroup n ℂ` (closed subgroups of `U(n)` are exactly the compact ones), with a
symmetric positive-definite `Ad`-invariant bilinear form on its Lie algebra
`ClosedSubgroup.matrixLieAlgebra`. The group need not be connected, so `Ad`-invariance is part of
the data: it implies that every `ad X` is skew-adjoint, but the converse fails for disconnected
groups.

To expose Mathlib's `InnerProductSpace`, norm, isometry, and operator-adjoint API for the chosen
metric, `S.NormedLieAlgebra` wraps `S.group.matrixLieAlgebra` as a finite-dimensional real inner
product space and Lie algebra with `⟪X, Y⟫ = S.innerForm X.toMatrixLieAlgebra Y.toMatrixLieAlgebra`.
On `S.NormedLieAlgebra`, `S.Ad g` packages `Ad(g)` as a linear isometry equivalence and
`S.adjoint_ad X` gives `(ad X)† = -ad X`.

The structure constant `γ₀ = max {|⁅X, Y⁆| : |X| ≤ 1, |Y| ≤ 1}` of a structure group is the
norm `S.innerForm.toQuadraticMap.lieBracketNorm` of the bracket of `𝔤` for its inner product
(`QuadraticMap.lieBracketNorm`). It does not increase under restriction, and the structure
constant of a block-diagonal product is the larger of those of the factors.

## Main definitions

* `TauCeti.CompactMatrixStructureGroup`: a closed subgroup of `U(n)` with an `Ad`-invariant inner
  product on its Lie algebra.
* `TauCeti.CompactMatrixStructureGroup.NormedLieAlgebra`: the Lie algebra of a structure group
  equipped with the `InnerProductSpace ℝ` and `NormedAddCommGroup` structures induced by
  `S.innerForm`.
* `TauCeti.CompactMatrixStructureGroup.Ad`: the adjoint action `Ad(g)` on `S.NormedLieAlgebra` as
  a linear isometry equivalence `S.NormedLieAlgebra ≃ₗᵢ[ℝ] S.NormedLieAlgebra`.
* `TauCeti.CompactMatrixStructureGroup.ofTraceForm`: every closed subgroup of `U(n)` with the
  trace form `⟨X, Y⟩ = -Re tr (X Y)`.
* `TauCeti.CompactMatrixStructureGroup.unitary`,
  `TauCeti.CompactMatrixStructureGroup.specialUnitary`: `U(n)` and `SU(n)` with the unscaled
  trace form `⟨X, Y⟩ = -Re tr (X Y)`.
* `TauCeti.CompactMatrixStructureGroup.restrict`: the restriction to a closed subgroup, with
  isometric inclusion `restrictLinearIsometry` and Lie homomorphism `restrictLieHom` on
  `NormedLieAlgebra`.
* `TauCeti.CompactMatrixStructureGroup.reindex`: transports a structure group along a bijection
  `e : n ≃ m`, with `reindexLinearIsometryEquiv` and `reindexLieEquiv` on `NormedLieAlgebra`.
* `TauCeti.CompactMatrixStructureGroup.prod`: the block-diagonal product of two structure groups,
  with the orthogonal sum of the inner products and Lie equivalence `prodLieEquiv` on
  `NormedLieAlgebra`.
* `TauCeti.CompactMatrixStructureGroup.blockProd`: the `Fin (N₁ + N₂)`-indexed block-diagonal
  product via `finSumFinEquiv`, with Lie isomorphisms `blockProdLieEquiv` on `matrixLieAlgebra`
  and `blockProdNormedLieEquiv` on `NormedLieAlgebra`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.ext`: extensionality for compact matrix structure groups.
* `TauCeti.CompactMatrixStructureGroup.innerForm_matrixAdjointRepresentation`: each `Ad(g)` is an
  isometry of the inner product.
* `TauCeti.CompactMatrixStructureGroup.innerForm_lie_left`: each `ad X` is skew-adjoint,
  `⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩`.
* `TauCeti.CompactMatrixStructureGroup.adjoint_ad`: on `S.NormedLieAlgebra`,
  `LinearMap.adjoint (LieAlgebra.ad ℝ S.NormedLieAlgebra X) =`
  `-LieAlgebra.ad ℝ S.NormedLieAlgebra X`.
* `TauCeti.CompactMatrixStructureGroup.unitary_innerForm`,
  `TauCeti.CompactMatrixStructureGroup.specialUnitary_innerForm`: the inner forms of `U(n)` and
  `SU(n)` are the unscaled matrix trace forms `⟨X, Y⟩ = -Re tr (X Y)`.
* `TauCeti.CompactMatrixStructureGroup.reindex_refl`,
  `TauCeti.CompactMatrixStructureGroup.reindex_trans`: functoriality of `reindex`.
* `TauCeti.CompactMatrixStructureGroup.prod_real_inner_eq`,
  `TauCeti.CompactMatrixStructureGroup.prod_norm_sq_eq`,
  `TauCeti.CompactMatrixStructureGroup.blockProd_real_inner_eq`,
  `TauCeti.CompactMatrixStructureGroup.blockProd_norm_sq_eq`: orthogonal-sum inner product and
  squared norm identities on the normed Lie algebras of `prod` and `blockProd`.
* `TauCeti.CompactMatrixStructureGroup.lieBracketNorm_restrict_le`: restriction does not increase
  the structure constant.
* `TauCeti.CompactMatrixStructureGroup.lieBracketNorm_prod`: the structure constant of a
  block-diagonal product is the maximum of those of the factors.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1 (the structure group and its invariant inner product).
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix RealInnerProductSpace

namespace TauCeti

/-- A **compact matrix structure group**: a closed (equivalently, compact) subgroup `group` of the
unitary group `U(n)`, together with an inner product `innerForm` on its Lie algebra
`group.matrixLieAlgebra`, given as a symmetric positive-definite real bilinear form invariant under
the adjoint action `Ad(g) X = g X g⁻¹` of every `g ∈ group`. -/
structure CompactMatrixStructureGroup (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The structure group, a closed subgroup of the unitary group. -/
  group : ClosedSubgroup (Matrix.unitaryGroup n ℂ)
  /-- The inner product on the Lie algebra of the structure group. -/
  innerForm : LinearMap.BilinForm ℝ group.matrixLieAlgebra
  /-- The inner product is symmetric. -/
  isSymm_innerForm : innerForm.IsSymm
  /-- The inner product is positive definite. -/
  posDef_innerForm : innerForm.toQuadraticMap.PosDef
  /-- The inner product is invariant under the adjoint action of the structure group. -/
  isInvariantForm_innerForm :
    Representation.IsInvariantForm group.matrixAdjointRepresentation innerForm

namespace CompactMatrixStructureGroup

/-- Two compact matrix structure groups are equal if they have the same underlying closed subgroup
and their inner products agree on every pair of elements of the Lie algebra. -/
@[ext]
theorem ext {k : Type*} [Fintype k] [DecidableEq k]
    {S₁ S₂ : CompactMatrixStructureGroup k} (hg : S₁.group = S₂.group)
    (hform : ∀ (X Y : Matrix k k ℂ)
      (hX₁ : X ∈ S₁.group.matrixLieAlgebra) (hY₁ : Y ∈ S₁.group.matrixLieAlgebra)
      (hX₂ : X ∈ S₂.group.matrixLieAlgebra) (hY₂ : Y ∈ S₂.group.matrixLieAlgebra),
      S₁.innerForm ⟨X, hX₁⟩ ⟨Y, hY₁⟩ = S₂.innerForm ⟨X, hX₂⟩ ⟨Y, hY₂⟩) :
    S₁ = S₂ := by
  cases S₁; cases S₂; dsimp at hg; subst hg; congr; ext X Y
  exact hform (X : Matrix k k ℂ) (Y : Matrix k k ℂ) X.property Y.property X.property Y.property

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)

/-- Each `Ad(g)`, `g ∈ G`, is an isometry of the inner product. -/
@[simp]
theorem innerForm_matrixAdjointRepresentation (g : S.group) (X Y : S.group.matrixLieAlgebra) :
    S.innerForm (S.group.matrixAdjointRepresentation g X)
      (S.group.matrixAdjointRepresentation g Y) = S.innerForm X Y :=
  Representation.isInvariantForm_iff.mp S.isInvariantForm_innerForm g X Y

/-- The inner product is invariant under every `ad X`, in the sense of Mathlib's
`LinearMap.BilinForm.lieInvariant`. -/
theorem lieInvariant_innerForm : S.innerForm.lieInvariant S.group.matrixLieAlgebra :=
  ClosedSubgroup.lieInvariant_of_isInvariantForm S.isInvariantForm_innerForm

/-- Each `ad X` is skew-adjoint for the inner product: `⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩`. -/
theorem innerForm_lie_left (X Y Z : S.group.matrixLieAlgebra) :
    S.innerForm ⁅X, Y⁆ Z = -S.innerForm Y ⁅X, Z⁆ := S.lieInvariant_innerForm X Y Z

/-- The inner product is symmetric. -/
theorem innerForm_comm (X Y : S.group.matrixLieAlgebra) : S.innerForm X Y = S.innerForm Y X :=
  S.isSymm_innerForm.eq X Y

/-- The inner product of a nonzero element with itself is positive. -/
theorem innerForm_self_pos {X : S.group.matrixLieAlgebra} (hX : X ≠ 0) : 0 < S.innerForm X X :=
  S.posDef_innerForm X hX

/-- The inner product of an element with itself is nonnegative. -/
theorem innerForm_self_nonneg (X : S.group.matrixLieAlgebra) : 0 ≤ S.innerForm X X :=
  S.posDef_innerForm.nonneg X

/-- An element is zero exactly when its inner product with itself vanishes. -/
@[simp]
theorem innerForm_self_eq_zero {X : S.group.matrixLieAlgebra} : S.innerForm X X = 0 ↔ X = 0 :=
  S.posDef_innerForm.anisotropic.eq_zero_iff

section NormedLieAlgebra

/-- The Lie algebra of a compact matrix structure group `S`, as a standalone type carrying the
inner product `S.innerForm` through Mathlib's `InnerProductSpace`, norm, isometry, and
operator-adjoint API. -/
@[ext]
structure NormedLieAlgebra {n : Type*} [Fintype n] [DecidableEq n]
    (S : CompactMatrixStructureGroup n) where
  /-- The underlying element of `S.group.matrixLieAlgebra`. -/
  toMatrixLieAlgebra : S.group.matrixLieAlgebra

/-- `NormedLieAlgebra.toMatrixLieAlgebra` is injective. -/
theorem NormedLieAlgebra.toMatrixLieAlgebra_injective :
    Function.Injective (NormedLieAlgebra.toMatrixLieAlgebra (S := S)) := fun _ _ h ↦
  NormedLieAlgebra.ext h

instance : CoeOut S.NormedLieAlgebra (Matrix n n ℂ) where
  coe X := (X.toMatrixLieAlgebra : Matrix n n ℂ)

/-- An element of `S.NormedLieAlgebra` is determined by its underlying matrix. -/
theorem NormedLieAlgebra.coe_injective :
    Function.Injective fun X : S.NormedLieAlgebra => (X : Matrix n n ℂ) :=
  Subtype.val_injective.comp (NormedLieAlgebra.toMatrixLieAlgebra_injective S)

/-- The underlying equivalence between `S.NormedLieAlgebra` and `S.group.matrixLieAlgebra`. -/
@[expose]
def NormedLieAlgebra.equiv : S.NormedLieAlgebra ≃ S.group.matrixLieAlgebra where
  toFun := NormedLieAlgebra.toMatrixLieAlgebra
  invFun X := ⟨X⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup S.NormedLieAlgebra := (NormedLieAlgebra.equiv S).addCommGroup
instance : Module ℝ S.NormedLieAlgebra := (NormedLieAlgebra.equiv S).addEquiv.module ℝ
instance : LieRing S.NormedLieAlgebra := (NormedLieAlgebra.equiv S).addEquiv.lieRing

instance : LieAlgebra ℝ S.NormedLieAlgebra :=
  ((NormedLieAlgebra.equiv S).addEquiv.linearEquiv ℝ).lieAlgebra

/-- `toMatrixLieAlgebra` commutes with zero. -/
@[simp] theorem NormedLieAlgebra.toMatrixLieAlgebra_zero :
    (0 : S.NormedLieAlgebra).toMatrixLieAlgebra = 0 := (rfl)

/-- `toMatrixLieAlgebra` commutes with addition. -/
@[simp] theorem NormedLieAlgebra.toMatrixLieAlgebra_add (X Y : S.NormedLieAlgebra) :
    (X + Y).toMatrixLieAlgebra = X.toMatrixLieAlgebra + Y.toMatrixLieAlgebra := (rfl)

/-- `toMatrixLieAlgebra` commutes with negation. -/
@[simp] theorem NormedLieAlgebra.toMatrixLieAlgebra_neg (X : S.NormedLieAlgebra) :
    (-X).toMatrixLieAlgebra = -X.toMatrixLieAlgebra := (rfl)

/-- `toMatrixLieAlgebra` commutes with subtraction. -/
@[simp] theorem NormedLieAlgebra.toMatrixLieAlgebra_sub (X Y : S.NormedLieAlgebra) :
    (X - Y).toMatrixLieAlgebra = X.toMatrixLieAlgebra - Y.toMatrixLieAlgebra := (rfl)

/-- `toMatrixLieAlgebra` commutes with scalar multiplication. -/
@[simp] theorem NormedLieAlgebra.toMatrixLieAlgebra_smul (r : ℝ) (X : S.NormedLieAlgebra) :
    (r • X).toMatrixLieAlgebra = r • X.toMatrixLieAlgebra := (rfl)

/-- `toMatrixLieAlgebra` commutes with the Lie bracket. -/
@[simp] theorem NormedLieAlgebra.toMatrixLieAlgebra_bracket (X Y : S.NormedLieAlgebra) :
    ⁅X, Y⁆.toMatrixLieAlgebra = ⁅X.toMatrixLieAlgebra, Y.toMatrixLieAlgebra⁆ := (rfl)

/-- The canonical Lie algebra isomorphism
`S.NormedLieAlgebra ≃ₗ⁅ℝ⁆ S.group.matrixLieAlgebra`. -/
def lieEquivMatrixLieAlgebra : S.NormedLieAlgebra ≃ₗ⁅ℝ⁆ S.group.matrixLieAlgebra :=
  ((NormedLieAlgebra.equiv S).addEquiv.linearEquiv ℝ).lieEquiv ℝ

/-- Evaluation of `lieEquivMatrixLieAlgebra`. -/
@[simp] theorem lieEquivMatrixLieAlgebra_apply (X : S.NormedLieAlgebra) :
    S.lieEquivMatrixLieAlgebra X = X.toMatrixLieAlgebra := (rfl)

/-- Evaluation of `lieEquivMatrixLieAlgebra.symm`. -/
@[simp] theorem lieEquivMatrixLieAlgebra_symm_apply (X : S.group.matrixLieAlgebra) :
    S.lieEquivMatrixLieAlgebra.symm X = ⟨X⟩ := (rfl)

/-- The `InnerProductSpace.Core` on `S.NormedLieAlgebra` induced by `S.innerForm`. -/
@[instance_reducible]
def NormedLieAlgebra.innerProductSpaceCore :
    InnerProductSpace.Core ℝ S.NormedLieAlgebra where
  inner X Y := S.innerForm X.toMatrixLieAlgebra Y.toMatrixLieAlgebra
  conj_inner_symm X Y := by simpa using S.innerForm_comm Y.toMatrixLieAlgebra X.toMatrixLieAlgebra
  re_inner_nonneg X := S.innerForm_self_nonneg X.toMatrixLieAlgebra
  add_left X Y Z := S.innerForm.add_left _ _ _
  smul_left X Y r := by simp
  definite X hX := NormedLieAlgebra.ext (S.innerForm_self_eq_zero.mp hX)

instance : NormedAddCommGroup S.NormedLieAlgebra :=
  (NormedLieAlgebra.innerProductSpaceCore S).toNormedAddCommGroup

instance : InnerProductSpace ℝ S.NormedLieAlgebra :=
  InnerProductSpace.ofCore (NormedLieAlgebra.innerProductSpaceCore S).toCore

/-- A shortcut to the normed space structure, needed to find the normed space structure on nested
spaces of continuous linear maps such as `E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra`. -/
instance instNormedSpaceNormedLieAlgebra : NormedSpace ℝ S.NormedLieAlgebra :=
  InnerProductSpace.toNormedSpace

instance : FiniteDimensional ℝ S.NormedLieAlgebra :=
  Module.Finite.equiv (lieEquivMatrixLieAlgebra S).symm.toLinearEquiv

/-- The Lie algebra of a finite, or countable, structure group is trivial. -/
theorem subsingleton_normedLieAlgebra_of_countable
    (hS : (S.group : Set (Matrix.unitaryGroup n ℂ)).Countable) :
    Subsingleton S.NormedLieAlgebra := by
  have : Subsingleton S.group.matrixLieAlgebra := by
    rw [ClosedSubgroup.matrixLieAlgebra_eq_bot_of_countable hS]
    exact LieSubalgebra.subsingleton_bot
  exact (NormedLieAlgebra.toMatrixLieAlgebra_injective (S := S)).subsingleton

/-- The real inner product on `S.NormedLieAlgebra` is `S.innerForm`. -/
@[simp] theorem real_inner_eq_innerForm (X Y : S.NormedLieAlgebra) :
    ⟪X, Y⟫ = S.innerForm X.toMatrixLieAlgebra Y.toMatrixLieAlgebra := (rfl)

/-- The squared norm on `S.NormedLieAlgebra` is `S.innerForm X X`. -/
theorem norm_sq_eq_innerForm (X : S.NormedLieAlgebra) :
    ‖X‖ ^ 2 = S.innerForm X.toMatrixLieAlgebra X.toMatrixLieAlgebra := by
  rw [← real_inner_self_eq_norm_sq, real_inner_eq_innerForm]

/-- The adjoint action `g ↦ Ad(g)` on `S.NormedLieAlgebra`, as a monoid homomorphism into the
linear isometry equivalences. -/
def Ad : S.group →* (S.NormedLieAlgebra ≃ₗᵢ[ℝ] S.NormedLieAlgebra) where
  toFun g :=
    ((S.lieEquivMatrixLieAlgebra.toLinearEquiv.trans
      (LinearMap.GeneralLinearGroup.toLinearEquiv
        (S.group.matrixAdjointRepresentation.asGroupHom g))).trans
    S.lieEquivMatrixLieAlgebra.symm.toLinearEquiv).isometryOfInner fun X Y ↦ by
      simp only [real_inner_eq_innerForm, LinearEquiv.trans_apply, LieEquiv.coe_toLinearEquiv,
        lieEquivMatrixLieAlgebra_apply, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
        Representation.asGroupHom_apply]
      exact S.innerForm_matrixAdjointRepresentation g X.toMatrixLieAlgebra Y.toMatrixLieAlgebra
  map_one' := LinearIsometryEquiv.ext fun X ↦ by simp [LinearEquiv.coe_isometryOfInner]
  map_mul' g h := LinearIsometryEquiv.ext fun X ↦ by
    simp [LinearEquiv.coe_isometryOfInner, map_mul, mul_apply_eq_comp]

/-- The underlying `matrixLieAlgebra` element of `S.Ad g X` is
`S.group.matrixAdjointRepresentation g X.toMatrixLieAlgebra`. -/
@[simp] theorem Ad_toMatrixLieAlgebra (g : S.group) (X : S.NormedLieAlgebra) :
    (S.Ad g X).toMatrixLieAlgebra =
      S.group.matrixAdjointRepresentation g X.toMatrixLieAlgebra := (rfl)

/-- Each `S.Ad g` preserves the Lie bracket. -/
@[simp] theorem Ad_lie (g : S.group) (X Y : S.NormedLieAlgebra) :
    S.Ad g ⁅X, Y⁆ = ⁅S.Ad g X, S.Ad g Y⁆ :=
  NormedLieAlgebra.ext
    (ClosedSubgroup.matrixAdjointRepresentation_lie g X.toMatrixLieAlgebra Y.toMatrixLieAlgebra)

/-- The adjoint action of a commutative structure group is trivial. -/
@[simp] theorem Ad_eq_one_of_isMulCommutative [IsMulCommutative S.group] (g : S.group) :
    S.Ad g = 1 :=
  LinearIsometryEquiv.ext fun X ↦ NormedLieAlgebra.ext (by simp)

/-- The normed Lie algebra of a structure group is abelian if its matrix Lie algebra is. This
applies to every commutative structure group, by `ClosedSubgroup.isLieAbelian_matrixLieAlgebra`. -/
instance isLieAbelian_normedLieAlgebra [IsLieAbelian S.group.matrixLieAlgebra] :
    IsLieAbelian S.NormedLieAlgebra where
  trivial X Y := NormedLieAlgebra.ext <| by
    rw [NormedLieAlgebra.toMatrixLieAlgebra_bracket, NormedLieAlgebra.toMatrixLieAlgebra_zero,
      trivial_lie_zero]

/-- On `S.NormedLieAlgebra`, `ad X` is skew-adjoint with respect to the inner product:
`⟪ad X Y, Z⟫ = -⟪Y, ad X Z⟫`. -/
theorem inner_ad_left (X Y Z : S.NormedLieAlgebra) :
    ⟪LieAlgebra.ad ℝ S.NormedLieAlgebra X Y, Z⟫ =
      -⟪Y, LieAlgebra.ad ℝ S.NormedLieAlgebra X Z⟫ :=
  S.innerForm_lie_left X.toMatrixLieAlgebra Y.toMatrixLieAlgebra Z.toMatrixLieAlgebra

/-- Every adjoint action operator `ad X` on `S.NormedLieAlgebra` is skew-adjoint:
`LinearMap.adjoint (LieAlgebra.ad ℝ S.NormedLieAlgebra X) =`
`-LieAlgebra.ad ℝ S.NormedLieAlgebra X`. -/
@[simp] theorem adjoint_ad (X : S.NormedLieAlgebra) :
    LinearMap.adjoint (LieAlgebra.ad ℝ S.NormedLieAlgebra X) =
      -LieAlgebra.ad ℝ S.NormedLieAlgebra X := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro Y Z
  simp only [LinearMap.neg_apply, inner_neg_left, S.inner_ad_left, neg_neg]

/-- The bracket with `X` is orthogonal to its argument: `⟪⁅X, Y⁆, Y⟫ = 0`. -/
theorem inner_lie_self_right (X Y : S.NormedLieAlgebra) : ⟪⁅X, Y⁆, Y⟫ = 0 := by
  simpa only [LieAlgebra.ad_apply] using inner_apply_self_eq_zero_of_skew (S.inner_ad_left X) Y

/-- The bracket as a continuous bilinear map is skew: `⟪[X, Y], Y⟫ = 0`. -/
theorem inner_lieL_self_right (X Y : S.NormedLieAlgebra) :
    ⟪lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra X Y, Y⟫ = 0 := by
  rw [lieL_apply, inner_lie_self_right]

end NormedLieAlgebra

section OfTraceForm

/-- **Every closed subgroup of `U(n)` is a structure group** for the trace form
`⟨X, Y⟩ = -Re tr (X Y)`. -/
-- The type of `innerForm` depends on `group`, so its value can only be stated once `group` reduces.
@[expose]
def ofTraceForm (G : ClosedSubgroup (Matrix.unitaryGroup n ℂ)) :
    CompactMatrixStructureGroup n where
  group := G
  innerForm := G.matrixTraceForm
  isSymm_innerForm := ClosedSubgroup.isSymm_matrixTraceForm
  posDef_innerForm := ClosedSubgroup.posDef_matrixTraceForm
  isInvariantForm_innerForm := ClosedSubgroup.isInvariantForm_matrixTraceForm

/-- The underlying closed subgroup of `ofTraceForm G` is `G`. -/
@[simp] theorem ofTraceForm_group (G : ClosedSubgroup (Matrix.unitaryGroup n ℂ)) :
    (ofTraceForm G).group = G := (rfl)

/-- The inner form of `ofTraceForm G` is the unscaled trace pairing `⟨X, Y⟩ = -Re tr (X Y)`. -/
@[simp] theorem ofTraceForm_innerForm (G : ClosedSubgroup (Matrix.unitaryGroup n ℂ)) :
    (ofTraceForm G).innerForm = G.matrixTraceForm := (rfl)

variable (n) in
/-- The full unitary group `U(n)` as a compact matrix structure group with the trace form
`⟨X, Y⟩ = -Re tr (X Y)`. -/
-- The type of `innerForm` depends on `group`, so `unitary_innerForm` needs `group` to reduce.
@[expose]
def unitary : CompactMatrixStructureGroup n := ofTraceForm (ClosedSubgroup.unitaryGroup n ℂ)

/-- The underlying closed subgroup of `unitary n` is `ClosedSubgroup.unitaryGroup n ℂ`. -/
@[simp] theorem unitary_group : (unitary n).group = ClosedSubgroup.unitaryGroup n ℂ := (rfl)

/-- The inner form of `unitary n` is the unscaled trace pairing `⟨X, Y⟩ = -Re tr (X Y)`
(`ClosedSubgroup.matrixTraceForm`). -/
@[simp] theorem unitary_innerForm :
    (unitary n).innerForm = (ClosedSubgroup.unitaryGroup n ℂ).matrixTraceForm := (rfl)

variable (n) in
/-- The special unitary group `SU(n)` as a compact matrix structure group with the trace form
`⟨X, Y⟩ = -Re tr (X Y)`. -/
-- The type of `innerForm` depends on `group`, so its value needs `group` to reduce.
@[expose]
def specialUnitary : CompactMatrixStructureGroup n :=
  ofTraceForm (ClosedSubgroup.specialUnitary n ℂ)

/-- The underlying closed subgroup of `specialUnitary n` is
`ClosedSubgroup.specialUnitary n ℂ`. -/
@[simp] theorem specialUnitary_group :
    (specialUnitary n).group = ClosedSubgroup.specialUnitary n ℂ := (rfl)

/-- The inner form of `specialUnitary n` is the unscaled trace pairing `⟨X, Y⟩ = -Re tr (X Y)`
(`ClosedSubgroup.matrixTraceForm`). -/
@[simp] theorem specialUnitary_innerForm :
    (specialUnitary n).innerForm = (ClosedSubgroup.specialUnitary n ℂ).matrixTraceForm := (rfl)

end OfTraceForm

section Restrict

variable {H : ClosedSubgroup (Matrix.unitaryGroup n ℂ)}

/-- **Restriction to a closed subgroup** `H ≤ G`: the Lie algebra of `H` is a Lie subalgebra of
that of `G`, and the inner product restricts to it. -/
-- The type of `innerForm` depends on `group`, so its value can only be stated once `group` reduces.
@[expose]
def restrict (S : CompactMatrixStructureGroup n) (hH : H ≤ S.group) :
    CompactMatrixStructureGroup n where
  group := H
  innerForm := S.innerForm.compl₁₂
    (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH)).toLinearMap
    (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH)).toLinearMap
  isSymm_innerForm := ⟨fun X Y ↦ S.innerForm_comm _ _⟩
  posDef_innerForm := LinearMap.BilinForm.posDef_toQuadraticMap_compl₁₂ _ S.posDef_innerForm _
    (LieSubalgebra.inclusion_injective (ClosedSubgroup.matrixLieAlgebra_mono hH))
  isInvariantForm_innerForm := Representation.isInvariantForm_iff.mpr fun g X Y ↦ by
    have hAd (Z : H.matrixLieAlgebra) :
        LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH)
            (H.matrixAdjointRepresentation g Z) =
          S.group.matrixAdjointRepresentation ⟨g, hH g.property⟩
            (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH) Z) :=
      Subtype.ext (by simp)
    simp only [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, hAd,
      innerForm_matrixAdjointRepresentation]

/-- The underlying closed subgroup of `S.restrict hH` is `H`. -/
@[simp] theorem restrict_group (hH : H ≤ S.group) : (S.restrict hH).group = H := (rfl)

/-- The inner product of the restriction is the inner product of the ambient Lie algebra. -/
@[simp]
theorem restrict_innerForm_apply (hH : H ≤ S.group) (X Y : H.matrixLieAlgebra) :
    (S.restrict hH).innerForm X Y =
      S.innerForm (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH) X)
        (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH) Y) := (rfl)

/-- The isometric inclusion `(S.restrict hH).NormedLieAlgebra →ₗᵢ[ℝ] S.NormedLieAlgebra`. -/
def restrictLinearIsometry (S : CompactMatrixStructureGroup n) (hH : H ≤ S.group) :
    (S.restrict hH).NormedLieAlgebra →ₗᵢ[ℝ] S.NormedLieAlgebra where
  toLinearMap :=
    (S.lieEquivMatrixLieAlgebra.symm.toLinearEquiv.toLinearMap.comp
      (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH)).toLinearMap).comp
      (S.restrict hH).lieEquivMatrixLieAlgebra.toLinearEquiv.toLinearMap
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_innerForm, norm_sq_eq_innerForm]
    exact (S.restrict_innerForm_apply hH X.toMatrixLieAlgebra X.toMatrixLieAlgebra).symm

/-- The Lie-algebra inclusion
`(S.restrict hH).NormedLieAlgebra →ₗ⁅ℝ⁆ S.NormedLieAlgebra`. -/
def restrictLieHom (S : CompactMatrixStructureGroup n) (hH : H ≤ S.group) :
    (S.restrict hH).NormedLieAlgebra →ₗ⁅ℝ⁆ S.NormedLieAlgebra :=
  (S.lieEquivMatrixLieAlgebra.symm.toLieHom.comp
    (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH))).comp
    (S.restrict hH).lieEquivMatrixLieAlgebra.toLieHom

/-- `restrictLieHom` has the same underlying map as `restrictLinearIsometry`. -/
@[simp] theorem restrictLieHom_apply (hH : H ≤ S.group) (X : (S.restrict hH).NormedLieAlgebra) :
    S.restrictLieHom hH X = S.restrictLinearIsometry hH X := (rfl)

/-- The underlying `matrixLieAlgebra` element of `S.restrictLinearIsometry hH X` is the
subalgebra inclusion of `X.toMatrixLieAlgebra`. -/
@[simp] theorem restrictLinearIsometry_toMatrixLieAlgebra (hH : H ≤ S.group)
    (X : (S.restrict hH).NormedLieAlgebra) :
    (S.restrictLinearIsometry hH X).toMatrixLieAlgebra =
      LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH)
        X.toMatrixLieAlgebra := (rfl)

/-- `S.restrictLinearIsometry hH` preserves the underlying matrix. -/
theorem coe_restrictLinearIsometry (hH : H ≤ S.group)
    (X : (S.restrict hH).NormedLieAlgebra) :
    ((S.restrictLinearIsometry hH X : S.NormedLieAlgebra) : Matrix n n ℂ) =
      (X : Matrix n n ℂ) := (rfl)

/-- `S.restrictLinearIsometry hH` preserves the Lie bracket. -/
@[simp] theorem restrictLinearIsometry_lie (hH : H ≤ S.group)
    (X Y : (S.restrict hH).NormedLieAlgebra) :
    S.restrictLinearIsometry hH ⁅X, Y⁆ =
      ⁅S.restrictLinearIsometry hH X, S.restrictLinearIsometry hH Y⁆ :=
  (S.restrictLieHom hH).map_lie X Y

end Restrict

section Reindex

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Transport a compact matrix structure group along a bijection of index types `e : n ≃ m`. -/
-- The type of `innerForm` depends on `group`, so its value can only be stated once `group` reduces.
@[expose]
def reindex (S : CompactMatrixStructureGroup n) (e : n ≃ m) :
    CompactMatrixStructureGroup m where
  group := (Matrix.unitaryReindexContinuousMulEquiv ℂ e).closedSubgroupOrderIso S.group
  innerForm := S.innerForm.compl₁₂
    (S.group.matrixLieAlgebraReindexEquiv e).symm.toLinearEquiv.toLinearMap
    (S.group.matrixLieAlgebraReindexEquiv e).symm.toLinearEquiv.toLinearMap
  isSymm_innerForm := ⟨fun X Y ↦ S.innerForm_comm _ _⟩
  posDef_innerForm := LinearMap.BilinForm.posDef_toQuadraticMap_compl₁₂ _ S.posDef_innerForm _
    (S.group.matrixLieAlgebraReindexEquiv e).symm.toLinearEquiv.injective
  isInvariantForm_innerForm := by
    let eu := Matrix.unitaryReindexContinuousMulEquiv ℂ e
    let fEquiv : S.group ≃* eu.closedSubgroupOrderIso S.group :=
      (eu.toMulEquiv.subgroupMap S.group.toSubgroup).trans
        (MulEquiv.subgroupCongr (eu.closedSubgroupOrderIso_apply_toSubgroup S.group).symm)
    let E : S.group.matrixAdjointRepresentation.Equiv
        ((eu.closedSubgroupOrderIso S.group).matrixAdjointRepresentation.comp
          fEquiv.toMonoidHom) :=
      Representation.Equiv.mk (S.group.matrixLieAlgebraReindexEquiv e).toLinearEquiv fun g ↦ by
        ext1 X
        have hadj := ClosedSubgroup.matrixLieAlgebraReindexEquiv_symm_matrixAdjointRepresentation e
          g.property ((S.group.matrixLieAlgebraReindexEquiv e) X)
        rw [LieEquiv.symm_apply_apply] at hadj
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
        exact ((S.group.matrixLieAlgebraReindexEquiv e).symm_apply_eq.mp hadj).symm
    exact S.isInvariantForm_innerForm.comp_equiv_symm E fEquiv.surjective

/-- The underlying closed subgroup of `S.reindex e` is
`(Matrix.unitaryReindexContinuousMulEquiv ℂ e).closedSubgroupOrderIso S.group`. -/
@[simp] theorem reindex_group (e : n ≃ m) :
    (S.reindex e).group =
      (Matrix.unitaryReindexContinuousMulEquiv ℂ e).closedSubgroupOrderIso S.group := (rfl)

/-- The inner product on
`((Matrix.unitaryReindexContinuousMulEquiv ℂ e).closedSubgroupOrderIso S.group).matrixLieAlgebra`
pulls back via inverse reindexing. -/
@[simp] theorem reindex_innerForm_apply (e : n ≃ m)
    (X Y : ((Matrix.unitaryReindexContinuousMulEquiv ℂ e).closedSubgroupOrderIso
      S.group).matrixLieAlgebra) :
    (S.reindex e).innerForm X Y =
      S.innerForm ((S.group.matrixLieAlgebraReindexEquiv e).symm X)
        ((S.group.matrixLieAlgebraReindexEquiv e).symm Y) := (rfl)

/-- Reindexing preserves the inner product on `S.group.matrixLieAlgebra`. -/
theorem reindex_innerForm_map (e : n ≃ m) (X Y : S.group.matrixLieAlgebra) :
    (S.reindex e).innerForm (S.group.matrixLieAlgebraReindexEquiv e X)
      (S.group.matrixLieAlgebraReindexEquiv e Y) = S.innerForm X Y := by simp

/-- Reindexing along `e : n ≃ m` induces a linear isometry equivalence
`S.NormedLieAlgebra ≃ₗᵢ[ℝ] (S.reindex e).NormedLieAlgebra`. -/
def reindexLinearIsometryEquiv (e : n ≃ m) :
    S.NormedLieAlgebra ≃ₗᵢ[ℝ] (S.reindex e).NormedLieAlgebra :=
  ({ toFun := fun X ↦ ⟨S.group.matrixLieAlgebraReindexEquiv e X.toMatrixLieAlgebra⟩
     invFun := fun Y ↦ ⟨(S.group.matrixLieAlgebraReindexEquiv e).symm Y.toMatrixLieAlgebra⟩
     map_add' := fun _ _ ↦ NormedLieAlgebra.ext (map_add _ _ _)
     map_smul' := fun _ _ ↦ NormedLieAlgebra.ext (map_smul _ _ _)
     left_inv := fun X ↦ NormedLieAlgebra.ext
       ((S.group.matrixLieAlgebraReindexEquiv e).symm_apply_apply _)
     right_inv := fun Y ↦ NormedLieAlgebra.ext
       ((S.group.matrixLieAlgebraReindexEquiv e).apply_symm_apply _) } :
    S.NormedLieAlgebra ≃ₗ[ℝ] (S.reindex e).NormedLieAlgebra).isometryOfInner fun X Y ↦ by
      simp only [real_inner_eq_innerForm, LinearEquiv.coe_mk]
      exact S.reindex_innerForm_map e X.toMatrixLieAlgebra Y.toMatrixLieAlgebra

/-- Reindexing along `e : n ≃ m` induces a Lie-algebra equivalence
`S.NormedLieAlgebra ≃ₗ⁅ℝ⁆ (S.reindex e).NormedLieAlgebra`. -/
def reindexLieEquiv (e : n ≃ m) :
    S.NormedLieAlgebra ≃ₗ⁅ℝ⁆ (S.reindex e).NormedLieAlgebra :=
  (S.lieEquivMatrixLieAlgebra.trans (S.group.matrixLieAlgebraReindexEquiv e)).trans
    (S.reindex e).lieEquivMatrixLieAlgebra.symm

/-- `reindexLieEquiv` has the same forward map as `reindexLinearIsometryEquiv`. -/
@[simp] theorem reindexLieEquiv_apply (e : n ≃ m) (X : S.NormedLieAlgebra) :
    S.reindexLieEquiv e X = S.reindexLinearIsometryEquiv e X := (rfl)

/-- `reindexLieEquiv` has the same inverse map as `reindexLinearIsometryEquiv`. -/
@[simp] theorem reindexLieEquiv_symm_apply (e : n ≃ m) (Y : (S.reindex e).NormedLieAlgebra) :
    (S.reindexLieEquiv e).symm Y = (S.reindexLinearIsometryEquiv e).symm Y := (rfl)

/-- The underlying `matrixLieAlgebra` element of `S.reindexLinearIsometryEquiv e X` is
`S.group.matrixLieAlgebraReindexEquiv e X.toMatrixLieAlgebra`. -/
@[simp] theorem reindexLinearIsometryEquiv_toMatrixLieAlgebra (e : n ≃ m) (X : S.NormedLieAlgebra) :
    (S.reindexLinearIsometryEquiv e X).toMatrixLieAlgebra =
      S.group.matrixLieAlgebraReindexEquiv e X.toMatrixLieAlgebra := (rfl)

/-- The underlying `matrixLieAlgebra` element of `(S.reindexLinearIsometryEquiv e).symm Y` is
`(S.group.matrixLieAlgebraReindexEquiv e).symm Y.toMatrixLieAlgebra`. -/
@[simp] theorem reindexLinearIsometryEquiv_symm_toMatrixLieAlgebra (e : n ≃ m)
    (Y : (S.reindex e).NormedLieAlgebra) :
    ((S.reindexLinearIsometryEquiv e).symm Y).toMatrixLieAlgebra =
      (S.group.matrixLieAlgebraReindexEquiv e).symm Y.toMatrixLieAlgebra := (rfl)

/-- The underlying matrix of `S.reindexLinearIsometryEquiv e X` is reindexed by `e`. -/
theorem coe_reindexLinearIsometryEquiv_apply (e : n ≃ m) (X : S.NormedLieAlgebra) :
    (S.reindexLinearIsometryEquiv e X : Matrix m m ℂ) =
      Matrix.reindex e e (X : Matrix n n ℂ) := by
  simpa only [reindexLinearIsometryEquiv_toMatrixLieAlgebra] using
    ClosedSubgroup.coe_matrixLieAlgebraReindexEquiv_apply e X.toMatrixLieAlgebra

/-- The underlying matrix of `(S.reindexLinearIsometryEquiv e).symm Y` is reindexed by `e.symm`.
-/
theorem coe_reindexLinearIsometryEquiv_symm_apply (e : n ≃ m)
    (Y : (S.reindex e).NormedLieAlgebra) :
    ((S.reindexLinearIsometryEquiv e).symm Y : Matrix n n ℂ) =
      Matrix.reindex e.symm e.symm (Y : Matrix m m ℂ) := by
  simpa only [reindexLinearIsometryEquiv_symm_toMatrixLieAlgebra] using
    ClosedSubgroup.coe_matrixLieAlgebraReindexEquiv_symm_apply e Y.toMatrixLieAlgebra

/-- `S.reindexLinearIsometryEquiv e` preserves the Lie bracket. -/
@[simp] theorem reindexLinearIsometryEquiv_lie (e : n ≃ m) (X Y : S.NormedLieAlgebra) :
    S.reindexLinearIsometryEquiv e ⁅X, Y⁆ =
      ⁅S.reindexLinearIsometryEquiv e X, S.reindexLinearIsometryEquiv e Y⁆ :=
  (S.reindexLieEquiv e).map_lie X Y

/-- Reindexing along the identity equivalence leaves a structure group unchanged. -/
@[simp]
theorem reindex_refl : S.reindex (Equiv.refl n) = S := by
  refine ext (ClosedSubgroup.closedSubgroupOrderIso_unitaryReindexContinuousMulEquiv_refl S.group)
    fun X Y hX₁ hY₁ hX₂ hY₂ ↦ ?_
  refine (reindex_innerForm_apply S (Equiv.refl n) ⟨X, hX₁⟩ ⟨Y, hY₁⟩).trans ?_
  have h {Z} (hZ₁ : Z ∈ _) (hZ₂ : Z ∈ _) :
      (S.group.matrixLieAlgebraReindexEquiv (Equiv.refl n)).symm ⟨Z, hZ₁⟩ = ⟨Z, hZ₂⟩ :=
    Subtype.ext (by simp [Matrix.reindex_apply])
  exact (congrArg (S.innerForm · _) (h hX₁ hX₂)).trans
    (congrArg (S.innerForm _) (h hY₁ hY₂))

/-- Reindexing along `e.trans f` equals reindexing along `e` followed by `f`. -/
@[simp]
theorem reindex_trans {p : Type*} [Fintype p] [DecidableEq p] (e : n ≃ m) (f : m ≃ p) :
    S.reindex (e.trans f) = (S.reindex e).reindex f := by
  refine ext
    (ClosedSubgroup.closedSubgroupOrderIso_unitaryReindexContinuousMulEquiv_trans S.group e f)
    fun X Y hX₁ hY₁ hX₂ hY₂ ↦ ?_
  refine (reindex_innerForm_apply S (e.trans f) ⟨X, hX₁⟩ ⟨Y, hY₁⟩).trans ?_
  refine Eq.trans ?_ (reindex_innerForm_apply (S.reindex e) f ⟨X, hX₂⟩ ⟨Y, hY₂⟩).symm
  refine Eq.trans ?_ (reindex_innerForm_apply S e _ _).symm
  have h {Z} (hZ₁ : Z ∈ _) (hZ₂ : Z ∈ _) :
      (S.group.matrixLieAlgebraReindexEquiv (e.trans f)).symm ⟨Z, hZ₁⟩ =
        (S.group.matrixLieAlgebraReindexEquiv e).symm
          ((((Matrix.unitaryReindexContinuousMulEquiv ℂ e).closedSubgroupOrderIso
            S.group).matrixLieAlgebraReindexEquiv f).symm ⟨Z, hZ₂⟩) :=
    Subtype.ext (by simp [Matrix.reindex_apply])
  exact (congrArg (S.innerForm · _) (h hX₁ hX₂)).trans
    (congrArg (S.innerForm _) (h hY₁ hY₂))

end Reindex

section Prod

variable {m : Type*} [Fintype m] [DecidableEq m]
  (S₁ : CompactMatrixStructureGroup n) (S₂ : CompactMatrixStructureGroup m)

/-- **The block-diagonal product of structure groups**: the closed subgroup
`G₁ × G₂ = {diag(g₁, g₂)}` of `U(n ⊕ m)`, whose Lie algebra is `𝔤₁ × 𝔤₂`, with the
orthogonal sum `⟨X, Y⟩ = ⟨X₁, Y₁⟩₁ + ⟨X₂, Y₂⟩₂` of the inner products on the diagonal
blocks. -/
-- The type of `innerForm` depends on `group`, so its value can only be stated once `group` reduces.
@[expose]
def prod : CompactMatrixStructureGroup (n ⊕ m) where
  group := S₁.group.fromBlocksProd S₂.group
  innerForm :=
    (S₁.innerForm.prod S₂.innerForm).compl₁₂
      (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).toLinearEquiv.toLinearMap
      (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).toLinearEquiv.toLinearMap
  isSymm_innerForm :=
    ⟨fun _ _ ↦ (LinearMap.BilinForm.isSymm_prod_iff.mpr
      ⟨S₁.isSymm_innerForm, S₂.isSymm_innerForm⟩).eq _ _⟩
  posDef_innerForm := by
    refine LinearMap.BilinForm.posDef_toQuadraticMap_compl₁₂ _ ?_ _
      (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).toLinearEquiv.injective
    rw [LinearMap.BilinForm.toQuadraticMap_prod]
    exact S₁.posDef_innerForm.prod S₂.posDef_innerForm
  isInvariantForm_innerForm := Representation.isInvariantForm_iff.mpr fun g X Y ↦ by
    obtain ⟨g₁, h₁, g₂, h₂, hg⟩ := ClosedSubgroup.mem_fromBlocksProd_iff.mp g.property
    obtain rfl : g = ⟨Matrix.UnitaryGroup.sum (g₁, g₂),
        ClosedSubgroup.sum_mem_fromBlocksProd h₁ h₂⟩ :=
      Subtype.ext (Subtype.ext (by simpa using hg))
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
    rw [ClosedSubgroup.matrixLieAlgebraFromBlocksProdEquiv_matrixAdjointRepresentation h₁ h₂ X,
      ClosedSubgroup.matrixLieAlgebraFromBlocksProdEquiv_matrixAdjointRepresentation h₁ h₂ Y]
    simp only [LinearMap.BilinForm.prod_apply, innerForm_matrixAdjointRepresentation]

/-- The underlying closed subgroup of `S₁.prod S₂` is `S₁.group.fromBlocksProd S₂.group`. -/
@[simp] theorem prod_group : (S₁.prod S₂).group = S₁.group.fromBlocksProd S₂.group := (rfl)

private theorem prod_innerForm (X Y : (S₁.group.fromBlocksProd S₂.group).matrixLieAlgebra) :
    (S₁.prod S₂).innerForm X Y =
      (S₁.innerForm.prod S₂.innerForm).compl₁₂
        (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).toLinearEquiv.toLinearMap
        (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).toLinearEquiv.toLinearMap X Y :=
  (rfl)

/-- The inner product of the product is the sum of the inner products of the diagonal blocks. -/
@[simp]
theorem prod_innerForm_apply (X Y : (S₁.group.fromBlocksProd S₂.group).matrixLieAlgebra) :
    (S₁.prod S₂).innerForm X Y =
      S₁.innerForm (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group X).1
          (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group Y).1 +
        S₂.innerForm (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group X).2
          (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group Y).2 := by
  rw [prod_innerForm, LinearMap.compl₁₂_apply, LinearMap.BilinForm.prod_apply]
  simp only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]

/-- The canonical Lie-algebra isomorphism
`(S₁.prod S₂).NormedLieAlgebra` `≃ₗ⁅ℝ⁆ S₁.NormedLieAlgebra × S₂.NormedLieAlgebra`. -/
def prodLieEquiv :
    (S₁.prod S₂).NormedLieAlgebra ≃ₗ⁅ℝ⁆
      S₁.NormedLieAlgebra × S₂.NormedLieAlgebra where
  toFun X :=
    (S₁.lieEquivMatrixLieAlgebra.symm
        (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group X.toMatrixLieAlgebra).1,
      S₂.lieEquivMatrixLieAlgebra.symm
        (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group X.toMatrixLieAlgebra).2)
  invFun p := (S₁.prod S₂).lieEquivMatrixLieAlgebra.symm
    ((S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).symm
      (p.1.toMatrixLieAlgebra, p.2.toMatrixLieAlgebra))
  map_add' x y := Prod.ext
    (NormedLieAlgebra.ext
      (congrArg Prod.fst <| map_add _ x.toMatrixLieAlgebra y.toMatrixLieAlgebra))
    (NormedLieAlgebra.ext
      (congrArg Prod.snd <| map_add _ x.toMatrixLieAlgebra y.toMatrixLieAlgebra))
  map_smul' r x := Prod.ext
    (NormedLieAlgebra.ext (congrArg Prod.fst <| map_smul _ r x.toMatrixLieAlgebra))
    (NormedLieAlgebra.ext (congrArg Prod.snd <| map_smul _ r x.toMatrixLieAlgebra))
  map_lie' {x y} := by
    have h := (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).map_lie
      x.toMatrixLieAlgebra y.toMatrixLieAlgebra
    exact Prod.ext (NormedLieAlgebra.ext (congrArg Prod.fst h))
      (NormedLieAlgebra.ext (congrArg Prod.snd h))
  left_inv X := NormedLieAlgebra.ext
    ((S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).symm_apply_apply _)
  right_inv p := by
    have h := (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).apply_symm_apply
      (p.1.toMatrixLieAlgebra, p.2.toMatrixLieAlgebra)
    exact Prod.ext (NormedLieAlgebra.ext (congrArg Prod.fst h))
      (NormedLieAlgebra.ext (congrArg Prod.snd h))

/-- The first component of `S₁.prodLieEquiv S₂ X` in `matrixLieAlgebra` is the first component
of `matrixLieAlgebraFromBlocksProdEquiv`. -/
@[simp] theorem prodLieEquiv_fst_toMatrixLieAlgebra (X : (S₁.prod S₂).NormedLieAlgebra) :
    (S₁.prodLieEquiv S₂ X).1.toMatrixLieAlgebra =
      (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group X.toMatrixLieAlgebra).1 := (rfl)

/-- The second component of `S₁.prodLieEquiv S₂ X` in `matrixLieAlgebra` is the second component
of `matrixLieAlgebraFromBlocksProdEquiv`. -/
@[simp] theorem prodLieEquiv_snd_toMatrixLieAlgebra (X : (S₁.prod S₂).NormedLieAlgebra) :
    (S₁.prodLieEquiv S₂ X).2.toMatrixLieAlgebra =
      (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group X.toMatrixLieAlgebra).2 := (rfl)

/-- The underlying `matrixLieAlgebra` element of `(S₁.prodLieEquiv S₂).symm p`. -/
@[simp] theorem prodLieEquiv_symm_toMatrixLieAlgebra
    (p : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ((S₁.prodLieEquiv S₂).symm p).toMatrixLieAlgebra =
      (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).symm
        (p.1.toMatrixLieAlgebra, p.2.toMatrixLieAlgebra) := (rfl)

/-- The underlying matrix of `(S₁.prodLieEquiv S₂ X).1` is the upper-left block of `X`. -/
theorem coe_prodLieEquiv_fst_apply (X : (S₁.prod S₂).NormedLieAlgebra) :
    ((S₁.prodLieEquiv S₂ X).1 : Matrix n n ℂ) =
      (X : Matrix (n ⊕ m) (n ⊕ m) ℂ).toBlocks₁₁ :=
  ClosedSubgroup.coe_matrixLieAlgebraFromBlocksProdEquiv_fst_apply X.toMatrixLieAlgebra

/-- The underlying matrix of `(S₁.prodLieEquiv S₂ X).2` is the lower-right block of `X`. -/
theorem coe_prodLieEquiv_snd_apply (X : (S₁.prod S₂).NormedLieAlgebra) :
    ((S₁.prodLieEquiv S₂ X).2 : Matrix m m ℂ) =
      (X : Matrix (n ⊕ m) (n ⊕ m) ℂ).toBlocks₂₂ :=
  ClosedSubgroup.coe_matrixLieAlgebraFromBlocksProdEquiv_snd_apply X.toMatrixLieAlgebra

/-- The underlying matrix of `(S₁.prodLieEquiv S₂).symm p` is `diag(p.1, p.2)`. -/
theorem coe_prodLieEquiv_symm_apply (p : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ((S₁.prodLieEquiv S₂).symm p : Matrix (n ⊕ m) (n ⊕ m) ℂ) =
      Matrix.fromBlocks (p.1 : Matrix n n ℂ) 0 0 (p.2 : Matrix m m ℂ) :=
  ClosedSubgroup.coe_matrixLieAlgebraFromBlocksProdEquiv_symm_apply
    (p.1.toMatrixLieAlgebra, p.2.toMatrixLieAlgebra)

/-- The inner product on `(S₁.prod S₂).NormedLieAlgebra` is the orthogonal sum of the inner
products on `S₁.NormedLieAlgebra` and `S₂.NormedLieAlgebra`. -/
theorem prod_real_inner_eq (X Y : (S₁.prod S₂).NormedLieAlgebra) :
    ⟪X, Y⟫ = ⟪(S₁.prodLieEquiv S₂ X).1, (S₁.prodLieEquiv S₂ Y).1⟫ +
      ⟪(S₁.prodLieEquiv S₂ X).2, (S₁.prodLieEquiv S₂ Y).2⟫ :=
  S₁.prod_innerForm_apply S₂ X.toMatrixLieAlgebra Y.toMatrixLieAlgebra

/-- The squared norm on `(S₁.prod S₂).NormedLieAlgebra` is the sum of the squared norms of the
two diagonal blocks. -/
theorem prod_norm_sq_eq (X : (S₁.prod S₂).NormedLieAlgebra) :
    ‖X‖ ^ 2 =
      ‖(S₁.prodLieEquiv S₂ X).1‖ ^ 2 + ‖(S₁.prodLieEquiv S₂ X).2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact S₁.prod_real_inner_eq S₂ X X

/-- The inner product of `(S₁.prodLieEquiv S₂).symm p` and `(S₁.prodLieEquiv S₂).symm q` is
the orthogonal sum of the component inner products. -/
theorem prod_real_inner_symm_apply
    (p q : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ⟪(S₁.prodLieEquiv S₂).symm p, (S₁.prodLieEquiv S₂).symm q⟫ =
      ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ := by simp [S₁.prod_real_inner_eq S₂]

/-- The squared norm of `(S₁.prodLieEquiv S₂).symm p` is the sum of the squared norms of
`p.1` and `p.2`. -/
@[simp] theorem prod_norm_sq_symm_apply (p : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ‖(S₁.prodLieEquiv S₂).symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp [S₁.prod_norm_sq_eq S₂]

end Prod

section BlockProd

variable {N₁ N₂ : ℕ} (S₁ : CompactMatrixStructureGroup (Fin N₁))
  (S₂ : CompactMatrixStructureGroup (Fin N₂))

/-- The block-diagonal product of structure groups on `Fin N₁` and `Fin N₂`, landing on
`Fin (N₁ + N₂)` via `finSumFinEquiv`. -/
-- The type of `innerForm` depends on `group`, so its value can only be stated once `group` reduces.
@[expose]
def blockProd : CompactMatrixStructureGroup (Fin (N₁ + N₂)) :=
  (S₁.prod S₂).reindex finSumFinEquiv

/-- The underlying closed subgroup of `S₁.blockProd S₂` is
`(Matrix.unitaryReindexContinuousMulEquiv ℂ finSumFinEquiv).closedSubgroupOrderIso` applied to
`S₁.group.fromBlocksProd S₂.group`. -/
@[simp] theorem blockProd_group :
    (S₁.blockProd S₂).group =
      (Matrix.unitaryReindexContinuousMulEquiv ℂ finSumFinEquiv).closedSubgroupOrderIso
        (S₁.group.fromBlocksProd S₂.group) := (rfl)

/-- The canonical Lie-algebra isomorphism between `(S₁.blockProd S₂).group.matrixLieAlgebra` and
`S₁.group.matrixLieAlgebra × S₂.group.matrixLieAlgebra`. -/
def blockProdLieEquiv :
    ((Matrix.unitaryReindexContinuousMulEquiv ℂ finSumFinEquiv).closedSubgroupOrderIso
      (S₁.group.fromBlocksProd S₂.group)).matrixLieAlgebra ≃ₗ⁅ℝ⁆
        S₁.group.matrixLieAlgebra × S₂.group.matrixLieAlgebra :=
  ((S₁.group.fromBlocksProd S₂.group).matrixLieAlgebraReindexEquiv finSumFinEquiv).symm.trans
    (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group)

/-- The first component of `blockProdLieEquiv` is the upper-left block of the inverse-reindexed
matrix. -/
@[simp] theorem coe_blockProdLieEquiv_fst_apply
    (X : ((Matrix.unitaryReindexContinuousMulEquiv ℂ finSumFinEquiv).closedSubgroupOrderIso
      (S₁.group.fromBlocksProd S₂.group)).matrixLieAlgebra) :
    ((S₁.blockProdLieEquiv S₂ X).1 : Matrix (Fin N₁) (Fin N₁) ℂ) =
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (X : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ)).toBlocks₁₁ := by
  simp [blockProdLieEquiv]

/-- The second component of `blockProdLieEquiv` is the lower-right block of the inverse-reindexed
matrix. -/
@[simp] theorem coe_blockProdLieEquiv_snd_apply
    (X : ((Matrix.unitaryReindexContinuousMulEquiv ℂ finSumFinEquiv).closedSubgroupOrderIso
      (S₁.group.fromBlocksProd S₂.group)).matrixLieAlgebra) :
    ((S₁.blockProdLieEquiv S₂ X).2 : Matrix (Fin N₂) (Fin N₂) ℂ) =
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (X : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ)).toBlocks₂₂ := by
  simp [blockProdLieEquiv]

/-- The inverse of `blockProdLieEquiv` is the reindexed block-diagonal matrix `diag(X₁, X₂)`. -/
@[simp] theorem coe_blockProdLieEquiv_symm_apply
    (p : S₁.group.matrixLieAlgebra × S₂.group.matrixLieAlgebra) :
    ((S₁.blockProdLieEquiv S₂).symm p : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (p.1 : Matrix (Fin N₁) (Fin N₁) ℂ) 0 0
          (p.2 : Matrix (Fin N₂) (Fin N₂) ℂ)) := by simp [blockProdLieEquiv]

/-- The inner product of `blockProd` is the orthogonal direct sum of the inner products on the
diagonal blocks. -/
@[simp] theorem blockProd_innerForm_apply
    (X Y : ((Matrix.unitaryReindexContinuousMulEquiv ℂ finSumFinEquiv).closedSubgroupOrderIso
      (S₁.group.fromBlocksProd S₂.group)).matrixLieAlgebra) :
    (S₁.blockProd S₂).innerForm X Y =
      S₁.innerForm (S₁.blockProdLieEquiv S₂ X).1 (S₁.blockProdLieEquiv S₂ Y).1 +
        S₂.innerForm (S₁.blockProdLieEquiv S₂ X).2 (S₁.blockProdLieEquiv S₂ Y).2 :=
  ((S₁.prod S₂).reindex_innerForm_apply finSumFinEquiv X Y).trans
    (S₁.prod_innerForm_apply S₂ _ _)

/-- The canonical Lie-algebra isomorphism
`(S₁.blockProd S₂).NormedLieAlgebra` `≃ₗ⁅ℝ⁆ S₁.NormedLieAlgebra × S₂.NormedLieAlgebra`. -/
def blockProdNormedLieEquiv :
    (S₁.blockProd S₂).NormedLieAlgebra ≃ₗ⁅ℝ⁆
      S₁.NormedLieAlgebra × S₂.NormedLieAlgebra :=
  ((S₁.prod S₂).reindexLieEquiv finSumFinEquiv).symm.trans (S₁.prodLieEquiv S₂)

/-- The first component of `S₁.blockProdNormedLieEquiv S₂ X` in `matrixLieAlgebra` is the first
component of `S₁.blockProdLieEquiv S₂ X.toMatrixLieAlgebra`. -/
@[simp] theorem blockProdNormedLieEquiv_fst_toMatrixLieAlgebra
    (X : (S₁.blockProd S₂).NormedLieAlgebra) :
    (S₁.blockProdNormedLieEquiv S₂ X).1.toMatrixLieAlgebra =
      (S₁.blockProdLieEquiv S₂ X.toMatrixLieAlgebra).1 := (rfl)

/-- The second component of `S₁.blockProdNormedLieEquiv S₂ X` in `matrixLieAlgebra` is the
second component of `S₁.blockProdLieEquiv S₂ X.toMatrixLieAlgebra`. -/
@[simp] theorem blockProdNormedLieEquiv_snd_toMatrixLieAlgebra
    (X : (S₁.blockProd S₂).NormedLieAlgebra) :
    (S₁.blockProdNormedLieEquiv S₂ X).2.toMatrixLieAlgebra =
      (S₁.blockProdLieEquiv S₂ X.toMatrixLieAlgebra).2 := (rfl)

/-- The underlying `matrixLieAlgebra` element of `(S₁.blockProdNormedLieEquiv S₂).symm p`. -/
@[simp] theorem blockProdNormedLieEquiv_symm_toMatrixLieAlgebra
    (p : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ((S₁.blockProdNormedLieEquiv S₂).symm p).toMatrixLieAlgebra =
      (S₁.blockProdLieEquiv S₂).symm (p.1.toMatrixLieAlgebra, p.2.toMatrixLieAlgebra) := (rfl)

/-- The underlying matrix of `(S₁.blockProdNormedLieEquiv S₂ X).1` is the upper-left block of
the inverse-reindexed matrix. -/
theorem coe_blockProdNormedLieEquiv_fst_apply
    (X : (S₁.blockProd S₂).NormedLieAlgebra) :
    ((S₁.blockProdNormedLieEquiv S₂ X).1 : Matrix (Fin N₁) (Fin N₁) ℂ) =
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (X : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ)).toBlocks₁₁ := by
  simpa only [blockProdNormedLieEquiv_fst_toMatrixLieAlgebra] using
    S₁.coe_blockProdLieEquiv_fst_apply S₂ X.toMatrixLieAlgebra

/-- The underlying matrix of `(S₁.blockProdNormedLieEquiv S₂ X).2` is the lower-right block of
the inverse-reindexed matrix. -/
theorem coe_blockProdNormedLieEquiv_snd_apply
    (X : (S₁.blockProd S₂).NormedLieAlgebra) :
    ((S₁.blockProdNormedLieEquiv S₂ X).2 : Matrix (Fin N₂) (Fin N₂) ℂ) =
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (X : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ)).toBlocks₂₂ := by
  simpa only [blockProdNormedLieEquiv_snd_toMatrixLieAlgebra] using
    S₁.coe_blockProdLieEquiv_snd_apply S₂ X.toMatrixLieAlgebra

/-- The underlying matrix of `(S₁.blockProdNormedLieEquiv S₂).symm p` is the reindexed
block-diagonal matrix `diag(p.1, p.2)`. -/
theorem coe_blockProdNormedLieEquiv_symm_apply
    (p : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ((S₁.blockProdNormedLieEquiv S₂).symm p :
        Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (p.1 : Matrix (Fin N₁) (Fin N₁) ℂ) 0 0
          (p.2 : Matrix (Fin N₂) (Fin N₂) ℂ)) := by
  simpa only [blockProdNormedLieEquiv_symm_toMatrixLieAlgebra] using
    S₁.coe_blockProdLieEquiv_symm_apply S₂ (p.1.toMatrixLieAlgebra, p.2.toMatrixLieAlgebra)

/-- The inner product on `(S₁.blockProd S₂).NormedLieAlgebra` is the orthogonal sum of the inner
products on `S₁.NormedLieAlgebra` and `S₂.NormedLieAlgebra`. -/
theorem blockProd_real_inner_eq (X Y : (S₁.blockProd S₂).NormedLieAlgebra) :
    ⟪X, Y⟫ =
      ⟪(S₁.blockProdNormedLieEquiv S₂ X).1, (S₁.blockProdNormedLieEquiv S₂ Y).1⟫ +
        ⟪(S₁.blockProdNormedLieEquiv S₂ X).2, (S₁.blockProdNormedLieEquiv S₂ Y).2⟫ :=
  ((((S₁.prod S₂).reindexLinearIsometryEquiv finSumFinEquiv).symm.inner_map_map X Y).symm).trans
    (S₁.prod_real_inner_eq S₂ _ _)

/-- The squared norm on `(S₁.blockProd S₂).NormedLieAlgebra` is the sum of the squared norms of
the two diagonal blocks. -/
theorem blockProd_norm_sq_eq (X : (S₁.blockProd S₂).NormedLieAlgebra) :
    ‖X‖ ^ 2 = ‖(S₁.blockProdNormedLieEquiv S₂ X).1‖ ^ 2 +
      ‖(S₁.blockProdNormedLieEquiv S₂ X).2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact S₁.blockProd_real_inner_eq S₂ X X

/-- The inner product of `(S₁.blockProdNormedLieEquiv S₂).symm p` and
`(S₁.blockProdNormedLieEquiv S₂).symm q` is the orthogonal sum of the component inner
products. -/
theorem blockProd_real_inner_symm_apply
    (p q : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ⟪(S₁.blockProdNormedLieEquiv S₂).symm p, (S₁.blockProdNormedLieEquiv S₂).symm q⟫ =
      ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ := by simp [S₁.blockProd_real_inner_eq S₂]

/-- The squared norm of `(S₁.blockProdNormedLieEquiv S₂).symm p` is the sum of the squared norms
of `p.1` and `p.2`. -/
@[simp] theorem blockProd_norm_sq_symm_apply
    (p : S₁.NormedLieAlgebra × S₂.NormedLieAlgebra) :
    ‖(S₁.blockProdNormedLieEquiv S₂).symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp [S₁.blockProd_norm_sq_eq S₂]

end BlockProd

section LieBracketNorm

/-! ### The structure constant

The structure constant `γ₀(𝔤, ⟨·,·⟩)` of a structure group is the norm
`S.innerForm.toQuadraticMap.lieBracketNorm` of the Lie bracket of `𝔤` for its inner product. -/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The structure constant does not increase under restriction to a closed subgroup. -/
theorem lieBracketNorm_restrict_le {H : ClosedSubgroup (Matrix.unitaryGroup n ℂ)}
    (hH : H ≤ S.group) :
    (S.restrict hH).innerForm.toQuadraticMap.lieBracketNorm ≤
      S.innerForm.toQuadraticMap.lieBracketNorm :=
  QuadraticMap.lieBracketNorm_comp_le S.posDef_innerForm
    (LieSubalgebra.inclusion (ClosedSubgroup.matrixLieAlgebra_mono hH))

/-- **The structure constant of a block-diagonal product** is the larger of the structure
constants of the factors: `γ₀(𝔤₁ ⊕ 𝔤₂) = max (γ₀(𝔤₁)) (γ₀(𝔤₂))`. -/
theorem lieBracketNorm_prod (S₁ : CompactMatrixStructureGroup n)
    (S₂ : CompactMatrixStructureGroup m) :
    (S₁.prod S₂).innerForm.toQuadraticMap.lieBracketNorm =
      max S₁.innerForm.toQuadraticMap.lieBracketNorm
        S₂.innerForm.toQuadraticMap.lieBracketNorm := by
  have h : (S₁.prod S₂).innerForm.toQuadraticMap =
      (S₁.innerForm.toQuadraticMap.prod S₂.innerForm.toQuadraticMap).comp
        (S₁.group.matrixLieAlgebraFromBlocksProdEquiv S₂.group).toLinearEquiv.toLinearMap := by
    ext X
    -- `prod_group` is `rfl`, so both sides unfold to `prod_innerForm_apply S₁ S₂ X X`.
    exact prod_innerForm_apply S₁ S₂ X X
  rw [h]
  exact (QuadraticMap.lieBracketNorm_comp_lieEquiv _).trans
    (QuadraticMap.lieBracketNorm_prod S₁.posDef_innerForm S₂.posDef_innerForm)

end LieBracketNorm

end CompactMatrixStructureGroup

end TauCeti
