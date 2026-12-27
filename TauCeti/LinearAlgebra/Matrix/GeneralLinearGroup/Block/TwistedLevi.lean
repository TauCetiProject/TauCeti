/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block

/-!
# The block Levi embedding twisted by a central cocharacter

Let `Ĝ = GL (Σ i, κ i) R`, with blocks in the order of `ι`, and let `M̂ = ∏ᵢ GL (κ i) R` be its
block Levi subgroup. They play the role of the dual groups of a general linear group `G` and of a
block Levi subgroup `M` of `G`. The sum `2ρ_G - 2ρ_M` of the positive roots of `G` outside `M` is a
character of `M`, hence a central cocharacter `2ρ̂_G - 2ρ̂_M` of `M̂`. On the block `i` it has the
exponent `blockTwoRho κ i`: the total size of the later blocks minus the total size of the earlier
blocks.

Let `r` be a unit of `R`, for instance a square root of the residue cardinality of a local field,
and let `W` be a topological monoid with a continuous degree `deg : W → ℤ`, for instance the Weil
group. This file constructs the continuous homomorphism
`(m, w) ↦ (diag (r ^ (deg w * blockTwoRho κ i) • mᵢ), w)` from `M̂ × W` to `Ĝ × W`. The central
twist does not change the determinant, because the exponents, weighted by the block sizes, sum to
zero.

For the Weil group, restriction of representations along such a map is, up to a shift, the dual
side of the constant term from `G` to `M` in the geometric Satake equivalence. The sign of `deg`
depends on a convention. If the fibres of the local Grassmannian describe the first of two bundles
relative to the second, then `deg w = |w|`, where geometric Frobenius has `|w| = 1`. In the switched
convention they describe the second bundle relative to the first, and then `deg w = -|w|`.

## Main definitions

* `TauCeti.blockTwoRho`: the exponent of `2ρ̂_G - 2ρ̂_M` on a block.
* `TauCeti.twistedLeviEmbedding`: the twisted block-diagonal embedding.

## Main results

* `TauCeti.blockTwoRho_fst_eq_neg_twoRhoOn`: the exponent of a block is the negative of the signed
  root-count weight `TauCeti.twoRhoOn` of each row of the block.
* `TauCeti.sum_card_mul_blockTwoRho`: the exponents, weighted by the block sizes, sum to zero.
* `TauCeti.det_blockCocharacter_blockTwoRho`: the central twist has determinant one.
* `TauCeti.coe_twistedLeviEmbedding_fst`: the twisted embedding multiplies the block `i` by
  `r ^ (deg w * blockTwoRho κ i)`.
* `TauCeti.det_twistedLeviEmbedding_fst`: the twisted embedding has the determinant of the
  block-diagonal embedding.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.7.1: the
  embedding of the dual group of a Levi subgroup, twisted by `(2ρ̂_G - 2ρ̂_M)(√q) ^ |w|`.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LT ι] [DecidableLT ι] (κ : ι → Type*) [∀ i, Fintype (κ i)]

/-- The exponent of the central cocharacter `2ρ̂_G - 2ρ̂_M` on the block `i`: the total size of the
blocks after `i` minus the total size of the blocks before `i`. For a general root pairing with a
base, `2ρ_G - 2ρ_M` is `TauCeti.twoParabolicWeylVector`. -/
def blockTwoRho (i : ι) : ℤ :=
  ∑ j, ((if i < j then (Fintype.card (κ j) : ℤ) else 0) -
    if j < i then (Fintype.card (κ j) : ℤ) else 0)

theorem blockTwoRho_def (i : ι) :
    blockTwoRho κ i = ∑ j, ((if i < j then (Fintype.card (κ j) : ℤ) else 0) -
      if j < i then (Fintype.card (κ j) : ℤ) else 0) :=
  (rfl)

/-- The exponent of a block is the negative of the signed root-count weight `twoRhoOn` of each of
its rows, for the ordering of the rows by their blocks. The sign appears because `twoRhoOn` counts
the earlier rows positively. -/
theorem blockTwoRho_fst_eq_neg_twoRhoOn (x : Σ i, κ i) :
    blockTwoRho κ x.1 = -twoRhoOn Sigma.fst (fun _ _ ↦ True) x := by
  simp only [blockTwoRho_def, twoRhoOn_def, true_and, Finset.card_filter, Nat.cast_sum,
    Fintype.sum_sigma, neg_sub, Finset.sum_sub_distrib]
  simp

/-- The exponents `blockTwoRho κ i`, summed over all rows, give zero. -/
@[simp]
theorem sum_blockTwoRho_fst : ∑ x : Σ i, κ i, blockTwoRho κ x.1 = 0 := by
  simp only [blockTwoRho_fst_eq_neg_twoRhoOn, Finset.sum_neg_distrib,
    sum_twoRhoOn_eq_zero Sigma.fst (fun _ _ : Σ i, κ i ↦ True) fun _ _ _ ↦ trivial, neg_zero]

/-- The exponents `blockTwoRho κ i`, weighted by the block sizes, sum to zero. -/
@[simp]
theorem sum_card_mul_blockTwoRho : ∑ i, (Fintype.card (κ i) : ℤ) * blockTwoRho κ i = 0 := by
  simpa [Fintype.sum_sigma] using sum_blockTwoRho_fst κ

variable [DecidableEq ι] [∀ i, DecidableEq (κ i)] {R : Type*} [CommRing R]

/-- The central twist by `k * blockTwoRho κ` has determinant one. -/
theorem det_blockCocharacter_blockTwoRho (r : Rˣ) (k : ℤ) :
    GeneralLinearGroup.det
      (blockCocharacter (Sigma.fst : (Σ i, κ i) → ι) r fun i ↦ k * blockTwoRho κ i) = 1 := by
  rw [det_blockCocharacter, ← Finset.mul_sum, sum_blockTwoRho_fst, mul_zero, zpow_zero]

variable [TopologicalSpace R] [IsTopologicalSemiring R]
  {W : Type*} [Monoid W] [TopologicalSpace W]

/-- The **twisted Levi embedding** `(m, w) ↦ (diag m * c ^ deg w, w)`, where `c` is the
block-central diagonal matrix with entry `r ^ blockTwoRho κ i` on the block `i`. -/
def twistedLeviEmbedding (r : Rˣ) (deg : W →ₜ* Multiplicative ℤ) :
    (∀ i, GL (κ i) R) × W →ₜ* GL (Σ i, κ i) R × W where
  toMonoidHom := ((blockDiagonal'GL R κ).noncommCoprod
    ((zpowersHom _ (blockCocharacter Sigma.fst r (blockTwoRho κ))).comp deg.toMonoidHom)
    fun m _ ↦ ((commute_blockCocharacter (blockDiagonal'GL_mem_leviSubgroup m) r
      (blockTwoRho κ)).symm.zpow_right _)).prod (MonoidHom.snd _ _)
  continuous_toFun :=
    ((continuous_blockDiagonal'GL.comp continuous_fst).mul
      ((continuous_of_discreteTopology (f := zpowersHom (GL (Σ i, κ i) R)
        (blockCocharacter Sigma.fst r (blockTwoRho κ)))).comp
          ((map_continuous deg).comp continuous_snd))).prodMk continuous_snd

variable (r : Rˣ) (deg : W →ₜ* Multiplicative ℤ)

@[simp]
theorem twistedLeviEmbedding_apply (x : (∀ i, GL (κ i) R) × W) :
    twistedLeviEmbedding κ r deg x = (blockDiagonal'GL R κ x.1 *
      blockCocharacter Sigma.fst r (fun i ↦ (deg x.2).toAdd * blockTwoRho κ i), x.2) := by
  have h : (fun i ↦ (deg x.2).toAdd * blockTwoRho κ i) = (deg x.2).toAdd • blockTwoRho κ :=
    funext fun _ ↦ (smul_eq_mul _ _).symm
  rw [h, blockCocharacter_zsmul]
  -- both sides are the values of `MonoidHom.noncommCoprod` and `zpowersHom` at `x`
  rfl

/-- The twisted Levi embedding multiplies the block `i` by `r ^ (deg w * blockTwoRho κ i)`. -/
theorem coe_twistedLeviEmbedding_fst (x : (∀ i, GL (κ i) R) × W) :
    ((twistedLeviEmbedding κ r deg x).1 : Matrix (Σ i, κ i) (Σ i, κ i) R) =
      blockDiagonal' fun i ↦ ((r ^ ((deg x.2).toAdd * blockTwoRho κ i) : Rˣ) : R) •
        (x.1 i : Matrix (κ i) (κ i) R) := by
  rw [twistedLeviEmbedding_apply, coe_blockDiagonal'GL_mul_blockCocharacter]

/-- The twisted Levi embedding has the determinant of the block-diagonal embedding. -/
theorem det_twistedLeviEmbedding_fst (x : (∀ i, GL (κ i) R) × W) :
    GeneralLinearGroup.det (twistedLeviEmbedding κ r deg x).1 =
      GeneralLinearGroup.det (blockDiagonal'GL R κ x.1) := by
  rw [twistedLeviEmbedding_apply, map_mul, det_blockCocharacter_blockTwoRho, mul_one]

end TauCeti
