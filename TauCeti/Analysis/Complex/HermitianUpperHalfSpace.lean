/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor
public import TauCeti.LinearAlgebra.Matrix.Block.FractionalLinear
import Mathlib.Analysis.Complex.Basic

/-!
# The hermitian upper half space and the automorphy factors of `U(n, n)`

The **hermitian upper half space** of degree `n` is the set
`H_n = {z ∈ M_n(ℂ) | i (zᴴ - z) positive definite}` (`TauCeti.HermitianUpperHalfSpace n`), the
matrices whose imaginary part `(z - zᴴ) / 2i` is positive definite. In degree one it is the upper
half plane. It is the tube realization of the hermitian symmetric space of the quasi-split unitary
group `U(n, n) = Matrix.unitaryGroupOf (Matrix.J n ℂ)`, the invertible complex matrices `g` with
`gᴴ [[0, -1], [1, 0]] g = [[0, -1], [1, 0]]`, which acts on it by the fractional linear formula

`g · z = (A z + B) (C z + D)⁻¹`, for `g = [[A, B], [C, D]]`

(`Matrix.blockFractionalLinear`). The identity `J(g, z)ᴴ (A z + B) - (A z + B)ᴴ J(g, z) = z - zᴴ`
(`Matrix.conjTranspose_blockDenom_mul_blockNum_sub`) shows that the automorphy factor
`J(g, z) = C z + D` is invertible on `H_n` and that `i ((g · z)ᴴ - g · z)` is the congruence of
`i (zᴴ - z)` by `J(g, z)⁻¹`, so this is a group action (`TauCeti.HermitianUpperHalfSpace`'s
`MulAction` instance). In these coordinates the Siegel parabolic subgroup is block upper
triangular, and on it `J(g, z) = D` is constant (`Matrix.blockDenom_of_toBlocks₂₁_eq_zero`). This
is the unitary analogue of the Siegel upper half space `TauCeti.SiegelUpperHalfSpace`; the bounded
realization of `U(p, q)` is `TauCeti.IndefiniteUnitaryDomain`.

The two canonical `GL_n`-valued automorphy factors are `J(g, z) = C z + D` and
`J'(g, z) = conj C zᵀ + conj D` (`Matrix.blockConjDenom`); both satisfy the cocycle relation, and
are bundled as `TauCeti.AutomorphicBundles.AutomorphyFactor`s
(`TauCeti.HermitianUpperHalfSpace.automorphyFactor`,
`TauCeti.HermitianUpperHalfSpace.conjAutomorphyFactor`).

The base point is `z₀ = i·1` (`TauCeti.HermitianUpperHalfSpace.basePoint`). Its stabilizer consists
of the `g` with `D = A` and `C = -B`
(`TauCeti.HermitianUpperHalfSpace.mem_stabilizer_basePoint_iff`),
and `k ↦ (J(k, z₀), conj J'(k, z₀))` identifies it with `U(n) × U(n)`
(`TauCeti.HermitianUpperHalfSpace.stabilizerBasePointEquiv`): these are the compact coordinates of
the stabilizer. For integers `p` and `q`, the scalar automorphy factor
`J_{p,q}(g) = det J(g, z₀) ^ p * det J'(g, z₀) ^ q`
(`TauCeti.HermitianUpperHalfSpace.scalarAutomorphyFactor`) takes the value `1` at the identity and
transforms on the right under the stabilizer by the character `det k₁ ^ p * det k₂ ^ (-q)` of
`U(n) × U(n)` (`TauCeti.HermitianUpperHalfSpace.scalarAutomorphyFactor_mul_of_mem_stabilizer`),
of weight `(p, …, p; -q, …, -q)`. For `p = -m + a` and `q = -m + b` this is the function `J_χ`
that Eischen, Harris, Li and Skinner take as the generating vector of the scalar holomorphic model
of `U(n, n)`.

## Main definitions

* `TauCeti.HermitianUpperHalfSpace n`: the hermitian upper half space.
* `TauCeti.HermitianUpperHalfSpace.basePoint`: the base point `i·1`.
* `TauCeti.HermitianUpperHalfSpace.automorphyFactor` and
  `TauCeti.HermitianUpperHalfSpace.conjAutomorphyFactor`: the automorphy factors `J` and `J'`,
  which satisfy the cocycle relations `J(g h, z) = J(g, h · z) J(h, z)` and
  `J'(g h, z) = J'(g, h · z) J'(h, z)`.
* `TauCeti.HermitianUpperHalfSpace.stabilizerBasePointEquiv`: the stabilizer of the base point is
  `U(n) × U(n)`, through `k ↦ (J(k, z₀), conj J'(k, z₀))`.
* `TauCeti.HermitianUpperHalfSpace.scalarAutomorphyFactor p q`: the scalar automorphy factor
  `det J(g, z₀) ^ p * det J'(g, z₀) ^ q`.

## Main results

* `TauCeti.HermitianUpperHalfSpace.mem_iff_of_unique`: in degree one, `H_1` is the upper half plane.
* `TauCeti.HermitianUpperHalfSpace.isUnit_det_blockDenom`: `J(g, z)` is invertible on `H_n`.
* `TauCeti.HermitianUpperHalfSpace.blockFractionalLinear_mem`: `U(n, n)` preserves `H_n`.
* `TauCeti.HermitianUpperHalfSpace.mem_stabilizer_basePoint_iff`: the stabilizer of `i·1`.
* `TauCeti.HermitianUpperHalfSpace.scalarAutomorphyFactor_mul_of_mem_stabilizer`: the right
  transformation law of the scalar automorphy factor under the stabilizer.

## References

* G. Shimura, *Arithmeticity in the theory of automorphic forms*, Mathematical Surveys and
  Monographs 82, American Mathematical Society (2000), for the hermitian upper half space and
  the factors `μ(g, z) = C z + D` and `λ(g, z) = conj C zᵀ + conj D`.
* E. Eischen, M. Harris, J. Li, C. Skinner, *p-adic L-functions for unitary groups*, Forum Math.
  Pi 8 (2020), §4.4.2, for the canonical automorphy factors of `U(n, n)` at the base point and the
  scalar automorphy factor `J_χ`.
-/

public section

open Matrix Complex

open scoped ComplexOrder

namespace TauCeti

variable {n : Type*}

/-- The **hermitian upper half space** of degree `n`: the complex square matrices `z` such that
`i (zᴴ - z)` is positive definite, that is whose imaginary part `(z - zᴴ) / 2i` is positive
definite. -/
def HermitianUpperHalfSpace (n : Type*) : Set (Matrix n n ℂ) :=
  {z | (I • (zᴴ - z)).PosDef}

theorem mem_hermitianUpperHalfSpace_iff {z : Matrix n n ℂ} :
    z ∈ HermitianUpperHalfSpace n ↔ (I • (zᴴ - z)).PosDef :=
  Iff.rfl

namespace HermitianUpperHalfSpace

/-- **Degree one.** A `1 × 1` complex matrix lies in the hermitian upper half space exactly when its
entry lies in the upper half plane. -/
theorem mem_iff_of_unique [Unique n] {z : Matrix n n ℂ} :
    z ∈ HermitianUpperHalfSpace n ↔ 0 < (z default default).im := by
  have hz : I • (zᴴ - z) = diagonal fun _ ↦ ((2 * (z default default).im : ℝ) : ℂ) := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im, two_mul]
  rw [mem_hermitianUpperHalfSpace_iff, hz, posDef_diagonal_iff]
  simp only [Complex.zero_lt_real, forall_const]
  constructor <;> intro h <;> linarith

/-- The conjugate transpose of `i·1` is `-(i·1)`. -/
theorem conjTranspose_I_smul_one [DecidableEq n] : (I • (1 : Matrix n n ℂ))ᴴ = -(I • 1) := by
  rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul]

theorem I_smul_one_mem [DecidableEq n] : I • (1 : Matrix n n ℂ) ∈ HermitianUpperHalfSpace n := by
  have h : I • ((I • (1 : Matrix n n ℂ))ᴴ - I • 1) = (2 : ℂ) • 1 := by
    rw [conjTranspose_I_smul_one, ← neg_smul, ← sub_smul, smul_smul]
    congr 1
    linear_combination (-2 : ℂ) * Complex.I_sq
  rw [mem_hermitianUpperHalfSpace_iff, h]
  exact PosDef.one.smul two_pos

/-- The **base point** `i·1` of the hermitian upper half space. -/
def basePoint [DecidableEq n] : HermitianUpperHalfSpace n :=
  ⟨I • 1, I_smul_one_mem⟩

@[simp]
theorem coe_basePoint [DecidableEq n] :
    ((basePoint : HermitianUpperHalfSpace n) : Matrix n n ℂ) = I • 1 :=
  (rfl)

variable [Fintype n] {z : Matrix n n ℂ} {v : n → ℂ}

/-- A nonzero vector is not isotropic for `zᴴ - z` when `z` is in the hermitian upper half
space. -/
private theorem dotProduct_conjTranspose_sub_mulVec_ne_zero (hz : z ∈ HermitianUpperHalfSpace n)
    (hv : v ≠ 0) : star v ⬝ᵥ ((zᴴ - z) *ᵥ v) ≠ 0 := by
  intro h
  have hpos := hz.dotProduct_mulVec_pos hv
  rw [smul_mulVec, dotProduct_smul, h, smul_zero] at hpos
  exact lt_irrefl _ hpos

variable [DecidableEq n] {g : GL (n ⊕ n) ℂ}

/-- **The automorphy factor is invertible.** For `g ∈ U(n, n)` and `z` in the hermitian upper half
space, `J(g, z) = C z + D` is invertible. -/
theorem isUnit_det_blockDenom (hg : g ∈ unitaryGroupOf (J n ℂ))
    (hz : z ∈ HermitianUpperHalfSpace n) :
    IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) ℂ) z).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  apply dotProduct_conjTranspose_sub_mulVec_ne_zero hz hv0
  rw [← neg_sub, neg_mulVec, dotProduct_neg, dotProduct_sub_conjTranspose_mulVec_eq_zero hg hv,
    neg_zero]

/-- For `g ∈ U(n, n)` and `z` in the hermitian upper half space, `J(g, zᴴ)` is invertible. -/
theorem isUnit_det_blockDenom_conjTranspose (hg : g ∈ unitaryGroupOf (J n ℂ))
    (hz : z ∈ HermitianUpperHalfSpace n) :
    IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) ℂ) zᴴ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  apply dotProduct_conjTranspose_sub_mulVec_ne_zero hz hv0
  simpa using dotProduct_sub_conjTranspose_mulVec_eq_zero hg hv

/-- **`U(n, n)` preserves the hermitian upper half space.** -/
theorem blockFractionalLinear_mem (hg : g ∈ unitaryGroupOf (J n ℂ))
    (hz : z ∈ HermitianUpperHalfSpace n) :
    blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) ℂ) z ∈ HermitianUpperHalfSpace n := by
  have hQ := isUnit_det_blockDenom hg hz
  have hinj : Function.Injective (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) ℂ) z)⁻¹.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hQ))
  -- `i ((g · z)ᴴ - g · z) = J(g, z)⁻ᴴ (i (zᴴ - z)) J(g, z)⁻¹`
  rw [mem_hermitianUpperHalfSpace_iff, conjTranspose_blockFractionalLinear_sub hg hQ,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact hz.conjTranspose_mul_mul_same hinj

noncomputable instance : SMul (unitaryGroupOf (J n ℂ)) (HermitianUpperHalfSpace n) where
  smul g z := ⟨blockFractionalLinear ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z,
    blockFractionalLinear_mem g.property z.property⟩

@[simp]
theorem coe_smul (g : unitaryGroupOf (J n ℂ)) (z : HermitianUpperHalfSpace n) :
    ((g • z : HermitianUpperHalfSpace n) : Matrix n n ℂ) =
      blockFractionalLinear ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z :=
  (rfl)

/-- The fractional linear action `g · z = (A z + B) (C z + D)⁻¹` of `U(n, n)` on the hermitian
upper half space. -/
noncomputable instance : MulAction (unitaryGroupOf (J n ℂ)) (HermitianUpperHalfSpace n) where
  one_smul z := Subtype.ext (by simp)
  mul_smul g h z := Subtype.ext <| by
    simpa using blockFractionalLinear_mul_of_isUnit (isUnit_det_blockDenom h.property z.property)

/-- The **automorphy factor** `J(g, z) = C z + D` of `U(n, n)` on the hermitian upper half space,
bundled with its cocycle relation `J(g h, z) = J(g, h · z) J(h, z)`. -/
noncomputable def automorphyFactor :
    AutomorphicBundles.AutomorphyFactor (unitaryGroupOf (J n ℂ)) (HermitianUpperHalfSpace n)
      (Matrix n n ℂ) where
  toFun g z := blockDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z
  map_one' z := by simp
  map_mul' g h z := by
    simpa using blockDenom_mul_of_isUnit (isUnit_det_blockDenom h.property z.property)

@[simp]
theorem automorphyFactor_apply (g : unitaryGroupOf (J n ℂ)) (z : HermitianUpperHalfSpace n) :
    automorphyFactor g z = blockDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z :=
  (rfl)

/-- The **conjugate automorphy factor** `J'(g, z) = conj C zᵀ + conj D` of `U(n, n)` on the
hermitian upper half space, bundled with its cocycle relation
`J'(g h, z) = J'(g, h · z) J'(h, z)`. -/
noncomputable def conjAutomorphyFactor :
    AutomorphicBundles.AutomorphyFactor (unitaryGroupOf (J n ℂ)) (HermitianUpperHalfSpace n)
      (Matrix n n ℂ) where
  toFun g z := blockConjDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z
  map_one' z := by simp
  map_mul' g h z := by
    have hh := isUnit_det_blockDenom_conjTranspose h.property z.property
    rw [blockConjDenom_eq_map_star_blockDenom, blockConjDenom_eq_map_star_blockDenom,
      blockConjDenom_eq_map_star_blockDenom, coe_smul,
      ← blockFractionalLinear_conjTranspose h.property
        (isUnit_det_blockDenom h.property z.property) hh,
      Subgroup.coe_mul, Units.val_mul,
      blockDenom_mul_of_isUnit (g := ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ)) hh]
    simp

@[simp]
theorem conjAutomorphyFactor_apply (g : unitaryGroupOf (J n ℂ)) (z : HermitianUpperHalfSpace n) :
    conjAutomorphyFactor g z = blockConjDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z :=
  (rfl)

/-! ### The stabilizer of the base point -/

/-- An element `g ∈ U(n, n)` fixes `z` exactly when `A z + B = z J(g, z)`. -/
theorem smul_eq_self_iff {g : unitaryGroupOf (J n ℂ)} {z : HermitianUpperHalfSpace n} :
    g • z = z ↔ blockNum ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z =
      z * blockDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) z := by
  have hQ := isUnit_det_blockDenom g.property z.property
  rw [Subtype.ext_iff, coe_smul]
  constructor
  · intro h
    exact (blockFractionalLinear_mul_blockDenom hQ).symm.trans (by rw [h])
  · intro h
    rw [blockFractionalLinear_def, h, mul_nonsing_inv_cancel_right _ _ hQ]

/-- **The stabilizer of the base point.** An element `g = [[A, B], [C, D]]` of `U(n, n)` fixes
`i·1` exactly when `D = A` and `C = -B`. -/
theorem mem_stabilizer_basePoint_iff {g : unitaryGroupOf (J n ℂ)} :
    g ∈ MulAction.stabilizer (unitaryGroupOf (J n ℂ)) (basePoint : HermitianUpperHalfSpace n) ↔
      ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₂₂ =
          ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₁₁ ∧
        ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₂₁ =
          -((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₁₂ := by
  rw [MulAction.mem_stabilizer_iff, smul_eq_self_iff, coe_basePoint]
  constructor
  · intro h₁
    have h₂ := blockNum_conjTranspose_eq_mul g.property
      (isUnit_det_blockDenom g.property I_smul_one_mem) h₁
    simp only [blockNum_def, blockDenom_def, conjTranspose_I_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, smul_add, smul_neg, smul_smul,
      Complex.I_mul_I, neg_smul, one_smul, neg_neg] at h₁ h₂
    constructor
    · have h : (2 * I) • (((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₂₂ -
          ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₁₁) = 0 := by
        linear_combination (norm := module) h₂ - h₁
      exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left (by simp))
    · have h : (2 : ℂ) • (((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₂₁ +
          ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₁₂) = 0 := by
        linear_combination (norm := module) h₁ + h₂
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h).resolve_left two_ne_zero)
  · rintro ⟨hD, hC⟩
    simp only [blockNum_def, blockDenom_def, hD, hC, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul, Complex.I_mul_I]
    module

variable {k : unitaryGroupOf (J n ℂ)}

/-- For `k` in the stabilizer of `i·1`, the automorphy factor `J(k, i·1)` is unitary. -/
theorem blockDenom_basePoint_mem_unitaryGroup
    (hk : k ∈ MulAction.stabilizer (unitaryGroupOf (J n ℂ))
      (basePoint : HermitianUpperHalfSpace n)) :
    blockDenom ((k : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1) ∈ unitaryGroup n ℂ := by
  have hfix := smul_eq_self_iff.1 hk
  rw [coe_basePoint] at hfix
  refine blockDenom_mem_unitaryGroup_of_blockNum_eq_mul k.property hfix (c := 2 * I) (by simp) ?_
  rw [conjTranspose_I_smul_one]
  module

/-- For `k` in the stabilizer of `i·1`, the automorphy factor `J(k, (i·1)ᴴ)` is unitary. -/
theorem blockDenom_conjTranspose_basePoint_mem_unitaryGroup
    (hk : k ∈ MulAction.stabilizer (unitaryGroupOf (J n ℂ))
      (basePoint : HermitianUpperHalfSpace n)) :
    blockDenom ((k : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1)ᴴ ∈ unitaryGroup n ℂ := by
  have hfix := smul_eq_self_iff.1 hk
  rw [coe_basePoint] at hfix
  refine blockDenom_mem_unitaryGroup_of_blockNum_eq_mul k.property
    (blockNum_conjTranspose_eq_mul k.property
      (isUnit_det_blockDenom k.property I_smul_one_mem) hfix) (c := -2 * I) (by simp) ?_
  rw [conjTranspose_conjTranspose, conjTranspose_I_smul_one]
  module

/-- The block matrix `[[A, B], [-B, A]]` with `A = (u₁ + u₂) / 2` and `B = i (u₁ - u₂) / 2`: the
element of the stabilizer of `i·1` with compact coordinates `(u₁, u₂)`. -/
private noncomputable def compactBlocks (u₁ u₂ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks ((2 : ℂ)⁻¹ • (u₁ + u₂)) (((2 : ℂ)⁻¹ * I) • (u₁ - u₂))
    (-(((2 : ℂ)⁻¹ * I) • (u₁ - u₂))) ((2 : ℂ)⁻¹ • (u₁ + u₂))

private theorem star_compactBlocks_mul_J_mul {u₁ u₂ : Matrix n n ℂ} (hu₁ : u₁ ∈ unitaryGroup n ℂ)
    (hu₂ : u₂ ∈ unitaryGroup n ℂ) :
    star (compactBlocks u₁ u₂) * J n ℂ * compactBlocks u₁ u₂ = J n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hu₁ hu₂
  rw [star_mul_J_mul_eq_J_iff, compactBlocks]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, conjTranspose_neg, conjTranspose_smul, conjTranspose_add,
    conjTranspose_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hu₁, hu₂, star_mul', star_inv₀,
    star_ofNat, Complex.star_def, Complex.conj_I]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> grind [Complex.I_sq]

/-- An element `[[A, B], [-B, A]]` of the stabilizer of `i·1` is recovered from its compact
coordinates `J(M, i·1) = A - i B` and `J(M, (i·1)ᴴ) = A + i B`. -/
private theorem compactBlocks_blockDenom {M : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hD : M.toBlocks₂₂ = M.toBlocks₁₁) (hC : M.toBlocks₂₁ = -M.toBlocks₁₂) :
    compactBlocks (blockDenom M (I • 1)) (blockDenom M (I • 1)ᴴ) = M := by
  conv_rhs => rw [← fromBlocks_toBlocks M, hD, hC]
  simp only [compactBlocks, blockDenom_def, hD, hC, conjTranspose_I_smul_one, Matrix.mul_neg,
    Matrix.mul_smul, Matrix.mul_one]
  congr 1 <;> match_scalars <;> grind [Complex.I_sq]

private theorem blockDenom_compactBlocks (u₁ u₂ : Matrix n n ℂ) :
    blockDenom (compactBlocks u₁ u₂) (I • 1) = u₁ ∧
      blockDenom (compactBlocks u₁ u₂) (I • 1)ᴴ = u₂ := by
  simp only [compactBlocks, blockDenom_fromBlocks, conjTranspose_I_smul_one, Matrix.mul_neg,
    Matrix.mul_smul, Matrix.mul_one]
  constructor <;> match_scalars <;> grind [Complex.I_sq]

/-- **The compact coordinates of the stabilizer of `i·1`.** The map
`k ↦ (J(k, i·1), J(k, (i·1)ᴴ))` is an isomorphism from the stabilizer of the base point onto
`U(n) × U(n)`. Its second coordinate is the entrywise conjugate of the conjugate automorphy factor
`J'(k, i·1)`
(`TauCeti.HermitianUpperHalfSpace.map_star_blockConjDenom_eq_stabilizerBasePointEquiv_snd`). -/
noncomputable def stabilizerBasePointEquiv :
    MulAction.stabilizer (unitaryGroupOf (J n ℂ)) (basePoint : HermitianUpperHalfSpace n) ≃*
      unitaryGroup n ℂ × unitaryGroup n ℂ where
  toFun k :=
    (⟨blockDenom (((k : unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (I • 1), blockDenom_basePoint_mem_unitaryGroup k.property⟩,
      ⟨blockDenom (((k : unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (I • 1)ᴴ, blockDenom_conjTranspose_basePoint_mem_unitaryGroup k.property⟩)
  invFun u :=
    ⟨unitaryGroupOf.ofMatrix ((isUnit_iff_isUnit_det _).2 (isUnit_det_J n ℂ))
        (compactBlocks u.1 u.2)
        (star_compactBlocks_mul_J_mul u.1.property u.2.property), by
      rw [mem_stabilizer_basePoint_iff]
      simp [compactBlocks]⟩
  left_inv k := by
    obtain ⟨hD, hC⟩ := mem_stabilizer_basePoint_iff.1 k.property
    refine Subtype.ext <| Subtype.ext <| Units.ext ?_
    dsimp only
    rw [unitaryGroupOf.val_ofMatrix]
    exact compactBlocks_blockDenom hD hC
  right_inv u := by
    obtain ⟨h₁, h₂⟩ := blockDenom_compactBlocks (u.1 : Matrix n n ℂ) u.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only
      rw [unitaryGroupOf.val_ofMatrix]
      exact h₁
    · dsimp only
      rw [unitaryGroupOf.val_ofMatrix]
      exact h₂
  map_mul' k l := by
    have hlU := (l : unitaryGroupOf (J n ℂ)).property
    have hl := MulAction.mem_stabilizer_iff.1 l.property
    have hl₀ : blockFractionalLinear
        (((l : unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1) =
          I • 1 := by
      rw [← coe_basePoint, ← coe_smul, hl]
    have hl' := isUnit_det_blockDenom_conjTranspose hlU I_smul_one_mem
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [Subgroup.coe_mul, Units.val_mul, Prod.fst_mul, Submonoid.coe_mul]
      rw [blockDenom_mul_of_isUnit (isUnit_det_blockDenom hlU I_smul_one_mem), hl₀]
    · simp only [Subgroup.coe_mul, Units.val_mul, Prod.snd_mul, Submonoid.coe_mul]
      rw [blockDenom_mul_of_isUnit hl',
        blockFractionalLinear_conjTranspose hlU (isUnit_det_blockDenom hlU I_smul_one_mem) hl', hl₀]

@[simp]
theorem coe_stabilizerBasePointEquiv_fst
    (k : MulAction.stabilizer (unitaryGroupOf (J n ℂ)) (basePoint : HermitianUpperHalfSpace n)) :
    ((stabilizerBasePointEquiv k).1 : Matrix n n ℂ) =
      blockDenom (((k : unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (I • 1) :=
  (rfl)

@[simp]
theorem coe_stabilizerBasePointEquiv_snd
    (k : MulAction.stabilizer (unitaryGroupOf (J n ℂ)) (basePoint : HermitianUpperHalfSpace n)) :
    ((stabilizerBasePointEquiv k).2 : Matrix n n ℂ) =
      blockDenom (((k : unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (I • 1)ᴴ :=
  (rfl)

/-- The element of the stabilizer of `i·1` with compact coordinates `(u₁, u₂)` is
`[[A, B], [-B, A]]` with `A = (u₁ + u₂) / 2` and `B = i (u₁ - u₂) / 2`. -/
@[simp]
theorem coe_stabilizerBasePointEquiv_symm_apply (u : unitaryGroup n ℂ × unitaryGroup n ℂ) :
    ((((stabilizerBasePointEquiv.symm u :
        MulAction.stabilizer (unitaryGroupOf (J n ℂ)) (basePoint : HermitianUpperHalfSpace n)) :
          unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      fromBlocks ((2 : ℂ)⁻¹ • ((u.1 : Matrix n n ℂ) + (u.2 : Matrix n n ℂ)))
        (((2 : ℂ)⁻¹ * I) • ((u.1 : Matrix n n ℂ) - (u.2 : Matrix n n ℂ)))
        (-(((2 : ℂ)⁻¹ * I) • ((u.1 : Matrix n n ℂ) - (u.2 : Matrix n n ℂ))))
        ((2 : ℂ)⁻¹ • ((u.1 : Matrix n n ℂ) + (u.2 : Matrix n n ℂ))) :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The second compact coordinate of `k` is the entrywise conjugate of `J'(k, i·1)`. -/
theorem map_star_blockConjDenom_eq_stabilizerBasePointEquiv_snd
    (k : MulAction.stabilizer (unitaryGroupOf (J n ℂ)) (basePoint : HermitianUpperHalfSpace n)) :
    (blockConjDenom (((k : unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (I • 1)).map star =
      ((stabilizerBasePointEquiv k).2 : Matrix n n ℂ) := by
  rw [map_star_blockConjDenom, coe_stabilizerBasePointEquiv_snd]

/-! ### The scalar automorphy factor -/

/-- The **scalar automorphy factor** `J_{p,q}(g) = det J(g, i·1) ^ p * det J'(g, i·1) ^ q` of
`U(n, n)`, for integers `p` and `q`. On the stabilizer `U(n) × U(n)` of `i·1` it transforms on the
right by the character `(k₁, k₂) ↦ det k₁ ^ p * det k₂ ^ (-q)`
(`TauCeti.HermitianUpperHalfSpace.scalarAutomorphyFactor_mul_of_mem_stabilizer`). -/
noncomputable def scalarAutomorphyFactor (p q : ℤ) (g : unitaryGroupOf (J n ℂ)) : ℂ :=
  (blockDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1)).det ^ p *
    (blockConjDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1)).det ^ q

theorem scalarAutomorphyFactor_def (p q : ℤ) (g : unitaryGroupOf (J n ℂ)) :
    scalarAutomorphyFactor p q g =
      (blockDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1)).det ^ p *
        (blockConjDenom ((g : GL (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1)).det ^ q :=
  (rfl)

@[simp]
theorem scalarAutomorphyFactor_one (p q : ℤ) :
    scalarAutomorphyFactor p q (1 : unitaryGroupOf (J n ℂ)) = 1 := by
  simp [scalarAutomorphyFactor_def]

theorem scalarAutomorphyFactor_ne_zero (p q : ℤ) (g : unitaryGroupOf (J n ℂ)) :
    scalarAutomorphyFactor p q g ≠ 0 := by
  rw [scalarAutomorphyFactor_def, det_blockConjDenom]
  refine mul_ne_zero (zpow_ne_zero _ (isUnit_det_blockDenom g.property I_smul_one_mem).ne_zero)
    (zpow_ne_zero _ ?_)
  rw [star_ne_zero]
  exact (isUnit_det_blockDenom_conjTranspose g.property I_smul_one_mem).ne_zero

/-- **The right transformation law of the scalar automorphy factor.** For `k` in the stabilizer of
`i·1`, with compact coordinates `(k₁, k₂) ∈ U(n) × U(n)`,
`J_{p,q}(g k) = J_{p,q}(g) * det k₁ ^ p * det k₂ ^ (-q)`. -/
theorem scalarAutomorphyFactor_mul_of_mem_stabilizer (p q : ℤ) (g : unitaryGroupOf (J n ℂ))
    (k : MulAction.stabilizer (unitaryGroupOf (J n ℂ)) (basePoint : HermitianUpperHalfSpace n)) :
    scalarAutomorphyFactor p q (g * (k : unitaryGroupOf (J n ℂ))) =
      scalarAutomorphyFactor p q g * ((stabilizerBasePointEquiv k).1 : Matrix n n ℂ).det ^ p *
        ((stabilizerBasePointEquiv k).2 : Matrix n n ℂ).det ^ (-q) := by
  have hk := MulAction.mem_stabilizer_iff.1 k.property
  have h₁ := automorphyFactor.map_mul g k basePoint
  have h₂ := conjAutomorphyFactor.map_mul g k basePoint
  rw [hk] at h₁ h₂
  simp only [automorphyFactor_apply, conjAutomorphyFactor_apply, coe_basePoint] at h₁ h₂
  -- `det J'(k, i·1) = star (det k₂) = (det k₂)⁻¹`, since `k₂` is unitary
  have hk₂ : (blockConjDenom (((k : unitaryGroupOf (J n ℂ)) : GL (n ⊕ n) ℂ) :
      Matrix (n ⊕ n) (n ⊕ n) ℂ) (I • 1)).det =
        ((stabilizerBasePointEquiv k).2 : Matrix n n ℂ).det⁻¹ := by
    rw [det_blockConjDenom, ← coe_stabilizerBasePointEquiv_snd]
    exact eq_inv_of_mul_eq_one_left
      (Unitary.star_mul_self_of_mem (det_of_mem_unitary (stabilizerBasePointEquiv k).2.property))
  rw [scalarAutomorphyFactor_def, scalarAutomorphyFactor_def, h₁, h₂, det_mul, det_mul, hk₂,
    coe_stabilizerBasePointEquiv_fst, mul_zpow, mul_zpow, _root_.inv_zpow']
  ring

end HermitianUpperHalfSpace

end TauCeti
