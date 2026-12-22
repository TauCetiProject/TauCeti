/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# The Cartan datum of a root datum with a base

Let `P` be a finite root datum on lattices `X` and `Y`, with a base `b`, and let `d` be a
symmetrizer of `P` (`RootPairing.IsSymmetrizer`): positive integers `dᵢ`, one for each root, with
`dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`. The simple roots and simple coroots of `b`, with the integers `dᵢ`
of the simple roots, form a Cartan datum on the same lattices, indexed by the simple roots.

The symmetrizer is part of the data, because the parameters `q^(dᵢ)` of a quantized enveloping
algebra depend on it. There always is one: the root lengths of Mathlib's canonical form
`RootPairing.posRootForm`, by `RootPairing.RootPositiveForm.isSymmetrizer`.

The datum is of finite type. This is the converse of
`TauCeti.CartanDatum.IsFiniteType.toRootPairing`, which attaches a root datum with a base to a
Cartan datum of finite type. The roots need not span `X`, so the root datum of a reductive group
with a positive-dimensional centre is covered.

## Main definitions

* `RootPairing.Base.toCartanDatum`: the Cartan datum of a finite root datum with a base and a
  symmetrizer.

## Main results

* `RootPairing.Base.cartan_toCartanDatum`: its Cartan matrix is the transpose of the Cartan matrix
  of the base, since `RootPairing.Base.cartanMatrix` has entries `⟨αᵢ, αⱼ^∨⟩`.
* `RootPairing.Base.isFiniteType_transpose_cartanMatrix`,
  `RootPairing.Base.isFiniteType_toCartanDatum`: the matrix and the datum are of finite type.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1 and §2.2.
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base)

private theorem cartanMatrix_eq_toLinearMap (i j : b.support) :
    b.cartanMatrix i j = P.toLinearMap (P.root i) (P.coroot j) := by
  simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j

variable [Finite ι]

/-- The transpose `⟨αⱼ, αᵢ^∨⟩` of the Cartan matrix of a base of a finite root datum is of finite
type, also when the roots do not span. Symmetrized by the root lengths of the canonical form, it is
twice the Gram matrix of the simple roots, and the canonical form is positive definite on the span
of the roots. -/
theorem isFiniteType_transpose_cartanMatrix : IsFiniteType b.cartanMatrix.transpose := by
  classical
  have := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  -- The integral matrix `2 B(αⱼ, αᵢ)`, whose cast to `ℚ` is the symmetrized matrix.
  let G : Matrix b.support b.support ℤ :=
    .of fun i j ↦ 2 * B.posForm (P.rootSpanMem ℤ j) (P.rootSpanMem ℤ i)
  have hG' (i j : b.support) :
      G i j = 2 * B.posForm (P.rootSpanMem ℤ j) (P.rootSpanMem ℤ i) := rfl
  have hG (i j : b.support) : B.rootLength i * b.cartanMatrix j i = G i j := by
    have h := B.two_mul_apply_root_root j i
    simp only [← B.algebraMap_rootLength, Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [hG', cartanMatrix_eq_toLinearMap, mul_comm]
    refine h.symm.trans ?_
    rw [← B.algebraMap_posForm (x := P.rootSpanMem ℤ j) (y := P.rootSpanMem ℤ i)]
    rfl
  refine isFiniteType_of (fun i ↦ b.cartanMatrix_apply_same i)
    (fun i j hij ↦ b.cartanMatrix_le_zero_of_ne j i hij.symm)
    (d := fun i ↦ (B.rootLength i : ℚ)) (fun i ↦ by exact_mod_cast B.rootLength_pos i) ?_
  suffices hpos : G.PosDef by
    convert Matrix.posDef_map_intCast_iff (K := ℚ).2 hpos using 1
    ext i j
    rw [Matrix.of_apply, Matrix.map_apply, ← hG, Int.cast_mul, Matrix.transpose_apply]
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, hG', hG',
      ← B.isSymm_posForm.eq, RingHom.id_apply]
  · -- The quadratic form of `G` at `x` is `2 B(v, v)` with `v = ∑ xᵢ αᵢ`.
    let v : P.rootSpan ℤ := ∑ i, x i • P.rootSpanMem ℤ i
    have hv0 : v ≠ 0 := fun h ↦ hx <| funext <|
      Fintype.linearIndependent_iff.1 b.linearIndepOn_root x
        (by simpa [v] using congrArg Subtype.val h)
    have hvv : star x ⬝ᵥ G.mulVec x = 2 * B.posForm v v := by
      simp only [v, dotProduct, Matrix.mulVec, hG', map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, star_trivial,
        Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvv]
    exact mul_pos two_pos (P.posRootForm_posForm_pos_of_ne_zero ℤ hv0)

variable {d : ι → ℕ} (hd : P.IsSymmetrizer d)

/-- **The Cartan datum of a finite root datum with a base**, on the same lattices: its simple
roots and coroots are those of the base, and its symmetrizer is the restriction of a given
symmetrizer of the root datum to the simple roots. -/
def toCartanDatum : CartanDatum b.support X Y where
  pairing := P.toLinearMap
  root i := P.root i
  coroot i := P.coroot i
  linearIndependent_root := b.linearIndepOn_root
  linearIndependent_coroot := b.linearIndepOn_coroot
  pairing_root_coroot_self i := P.root_coroot_two i
  pairing_root_coroot_nonpos {i j} hij := by
    rw [← b.cartanMatrix_eq_toLinearMap]
    exact b.cartanMatrix_le_zero_of_ne j i hij.symm
  symmetrizer i := d i
  symmetrizer_pos i := hd.pos i
  symmetrizer_mul_pairing i j := by
    rw [← b.cartanMatrix_eq_toLinearMap, ← b.cartanMatrix_eq_toLinearMap]
    exact hd.mul_pairingIn i j

@[simp]
theorem toCartanDatum_pairing : (b.toCartanDatum hd).pairing = P.toLinearMap := (rfl)

@[simp]
theorem toCartanDatum_root (i : b.support) : (b.toCartanDatum hd).root i = P.root i := (rfl)

@[simp]
theorem toCartanDatum_coroot (i : b.support) : (b.toCartanDatum hd).coroot i = P.coroot i := (rfl)

@[simp]
theorem toCartanDatum_symmetrizer (i : b.support) :
    (b.toCartanDatum hd).symmetrizer i = d i := (rfl)

/-- The Cartan matrix of the datum of a base is the transpose of the Cartan matrix of the base:
the first is `⟨αⱼ, αᵢ^∨⟩` and the second is `⟨αᵢ, αⱼ^∨⟩`. -/
@[simp]
theorem cartan_toCartanDatum : (b.toCartanDatum hd).cartan = b.cartanMatrix.transpose := by
  ext i j
  rw [Matrix.transpose_apply, cartanMatrix_eq_toLinearMap, CartanDatum.cartan_apply,
    toCartanDatum_pairing, toCartanDatum_root, toCartanDatum_coroot]

/-- **The Cartan datum of a finite root datum with a base is of finite type.** -/
theorem isFiniteType_toCartanDatum [DecidableEq b.support] :
    (b.toCartanDatum hd).IsFiniteType := by
  rw [CartanDatum.isFiniteType_iff_isFiniteType_cartan, cartan_toCartanDatum]
  exact b.isFiniteType_transpose_cartanMatrix

end RootPairing.Base
