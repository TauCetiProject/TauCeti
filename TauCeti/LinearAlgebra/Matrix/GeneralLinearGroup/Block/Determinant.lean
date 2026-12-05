/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Block determinant characters and restriction to scalar matrices

An additive character of a multiplicative group `G` is written `Additive G →+ E`.
For the Levi group `GL m K × GL n K`, `blockDetCharacters` sends a pair `(χ, ψ)` of additive
characters of `Kˣ` to `(g, h) ↦ χ (det g) + ψ (det h)`. On diagonal matrices its coefficients
are constant on each block. Restricting to the two scalar factors gives
`(Fintype.card m • χ, Fintype.card n • ψ)`.

Over a division ring of coefficients in which both block sizes are nonzero,
`blockDetCenterEquiv` identifies the image of the block determinant construction with pairs
of characters of `Kˣ`, by restriction to the two scalar factors. Its inverse divides each
parameter by the corresponding block size. In particular this applies to positive block sizes
and characteristic-zero coefficients. This explains how characters of the Levi centre
parametrize the block determinant directions in the diagonal torus.

These are algebraic statements about additive characters; no continuity or local analyticity
is imposed here. The formulas also apply to locally analytic characters once the analytic
pullback maps have been constructed.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of GL_n*,
  Publ. Math. IHÉS 142 (2025), Corollary 2.15, (2.21), and proof of Theorem 3.21, pp. 49–50,
  [DOI: 10.1007/s10240-025-00156-2](https://doi.org/10.1007/s10240-025-00156-2).
-/

public section

namespace TauCeti

open Matrix.GeneralLinearGroup

section Semiring

variable (K E : Type*) [Semiring K] [Semiring E] (m n : Type*)
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Restrict an additive character of a two-block Levi to its two scalar factors. -/
def blockScalarRestriction :
    (Additive (GL m K × GL n K) →+ E) →ₗ[E]
      ((Additive Kˣ →+ E) × (Additive Kˣ →+ E)) where
  toFun χ :=
    (χ.comp ((MonoidHom.inl _ _).comp (scalar m)).toAdditive,
      χ.comp ((MonoidHom.inr _ _).comp (scalar n)).toAdditive)
  map_add' χ ψ := by ext <;> rfl
  map_smul' c χ := by ext <;> rfl

/-- The first restricted character evaluates on a scalar matrix in the first block. -/
@[simp] theorem blockScalarRestriction_fst_apply
    (χ : Additive (GL m K × GL n K) →+ E) (x : Kˣ) :
    (blockScalarRestriction K E m n χ).1 (Additive.ofMul x) =
      χ (Additive.ofMul (scalar m x, 1)) :=
  (rfl)

/-- The second restricted character evaluates on a scalar matrix in the second block. -/
@[simp] theorem blockScalarRestriction_snd_apply
    (χ : Additive (GL m K × GL n K) →+ E) (x : Kˣ) :
    (blockScalarRestriction K E m n χ).2 (Additive.ofMul x) =
      χ (Additive.ofMul (1, scalar n x)) :=
  (rfl)

end Semiring

section CommRing

variable (K E : Type*) [CommRing K] [Semiring E] (m n : Type*)
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Pull back a pair of additive characters along the two block determinants. -/
def blockDetCharacters :
    ((Additive Kˣ →+ E) × (Additive Kˣ →+ E)) →ₗ[E]
      (Additive (GL m K × GL n K) →+ E) where
  toFun χ :=
    (χ.1.comp ((det : GL m K →* Kˣ).comp (MonoidHom.fst _ _)).toAdditive) +
    (χ.2.comp ((det : GL n K →* Kˣ).comp (MonoidHom.snd _ _)).toAdditive)
  map_add' χ ψ := by
    ext x
    exact add_add_add_comm _ _ _ _
  map_smul' c χ := by
    apply AddMonoidHom.ext
    intro x
    exact (smul_add c (χ.1 (Additive.ofMul (det x.toMul.1)))
      (χ.2 (Additive.ofMul (det x.toMul.2)))).symm

/-- The block determinant character evaluated on a pair of invertible matrices. -/
@[simp] theorem blockDetCharacters_apply (χ : (Additive Kˣ →+ E) × (Additive Kˣ →+ E))
    (g : GL m K) (h : GL n K) :
    blockDetCharacters K E m n χ (Additive.ofMul (g, h)) =
      χ.1 (Additive.ofMul (det g)) + χ.2 (Additive.ofMul (det h)) :=
  (rfl)

/-- Restriction of block determinant characters multiplies the parameters by the block sizes. -/
@[simp] theorem blockScalarRestriction_blockDetCharacters
    (χ : (Additive Kˣ →+ E) × (Additive Kˣ →+ E)) :
    blockScalarRestriction K E m n (blockDetCharacters K E m n χ) =
      (Fintype.card m • χ.1, Fintype.card n • χ.2) := by
  ext x <;> simp

/-- On the diagonal torus a block determinant character is the sum of its character on
all entries of the first block and its other character on all entries of the second block. -/
theorem blockDetCharacters_apply_diagGL
    (χ : (Additive Kˣ →+ E) × (Additive Kˣ →+ E))
    (x : m → Kˣ) (y : n → Kˣ) :
    blockDetCharacters K E m n χ (Additive.ofMul (diagGL x, diagGL y)) =
      (∑ i, χ.1 (Additive.ofMul (x i))) + ∑ i, χ.2 (Additive.ofMul (y i)) := by
  simp [ofMul_prod, map_sum]

/-- For nonempty blocks, the pair of determinant parameters is uniquely determined by
its Levi character. This needs no characteristic restriction on the coefficients. -/
theorem blockDetCharacters_injective [Nonempty m] [Nonempty n] :
    Function.Injective (blockDetCharacters K E m n) := by
  intro χ ψ h
  apply Prod.ext
  · apply AddMonoidHom.ext
    intro x
    obtain ⟨g, hg⟩ := (det_surjective (n := m) (R := K)) x.toMul
    have hx := congrArg (fun f => f (Additive.ofMul (g, 1))) h
    simpa [hg] using hx
  · apply AddMonoidHom.ext
    intro x
    obtain ⟨g, hg⟩ := (det_surjective (n := n) (R := K)) x.toMul
    have hx := congrArg (fun f => f (Additive.ofMul (1, g))) h
    simpa [hg] using hx

end CommRing

section DivisionRing

variable (K E : Type*) [CommRing K] [DivisionRing E] (m n : Type*)
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (ha : (Fintype.card m : E) ≠ 0) (hb : (Fintype.card n : E) ≠ 0)

include ha hb

/-- Restricting a block determinant character to the scalar factors is a linear equivalence.
The inverse divides the prescribed scalar characters by the respective block sizes. -/
noncomputable def blockDetCenterEquiv :
    LinearMap.range (blockDetCharacters K E m n) ≃ₗ[E]
      ((Additive Kˣ →+ E) × (Additive Kˣ →+ E)) where
  toFun f := blockScalarRestriction K E m n f
  invFun χ := ⟨blockDetCharacters K E m n
    ((Fintype.card m : E)⁻¹ • χ.1, (Fintype.card n : E)⁻¹ • χ.2),
    LinearMap.mem_range_self _ _⟩
  left_inv f := by
    obtain ⟨χ, hχ⟩ := f.property
    apply Subtype.ext
    simp only [← hχ, blockScalarRestriction_blockDetCharacters,
      ← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, one_smul]
  right_inv χ := by
    simp only [blockScalarRestriction_blockDetCharacters, ← Nat.cast_smul_eq_nsmul E,
      smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_smul]
  map_add' f g := map_add _ _ _
  map_smul' c f := map_smul _ _ _

/-- The equivalence is restriction to the two scalar factors. -/
@[simp] theorem blockDetCenterEquiv_apply
    (f : LinearMap.range (blockDetCharacters K E m n)) :
    blockDetCenterEquiv K E m n ha hb f = blockScalarRestriction K E m n f :=
  (rfl)

/-- The inverse equivalence is the determinant character with normalized parameters. -/
@[simp] theorem coe_blockDetCenterEquiv_symm_apply
    (χ : (Additive Kˣ →+ E) × (Additive Kˣ →+ E)) :
    ↑((blockDetCenterEquiv K E m n ha hb).symm χ) =
      blockDetCharacters K E m n ((Fintype.card m : E)⁻¹ • χ.1, (Fintype.card n : E)⁻¹ • χ.2) :=
  (rfl)

end DivisionRing

end TauCeti
