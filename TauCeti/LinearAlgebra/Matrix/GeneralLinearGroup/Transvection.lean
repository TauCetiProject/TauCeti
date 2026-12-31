/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.transvection` and its product law are the subject of this file.
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
-- `Matrix.GeneralLinearGroup.diagonal` occurs in the conjugation statement below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
-- `TauCeti.permutationGL` occurs in the permutation-conjugation statement below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
-- `MonoidHom.noncommCoprod` packages products of commuting one-parameter subgroups.
public import Mathlib.GroupTheory.NoncommCoprod
-- `Matrix.GeneralLinearGroup.transvection` occurs in the bridge statement below.
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
-- Non-public: the diagonal-matrix-unit product law is used only in a proof below.
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic

/-!
# Transvections in the general linear group

Mathlib's `Matrix.transvection i j c = 1 + c Eᵢⱼ` is the elementary matrix adding `c` times the
`j`-th coordinate to the `i`-th one. For `i ≠ j` it is invertible, and Mathlib packages it as
`Matrix.SpecialLinearGroup.transvection`, together with its zero, addition and inverse laws. This
file packages the invertible matrix `1 + c Eᵢⱼ` in `GL n A` as `TauCeti.transvectionUnit`, over a
possibly noncommutative ring `A`, where its inverse is `1 - c Eᵢⱼ`, and packages the resulting
one-parameter subgroup as `TauCeti.transvectionHom`. Over a commutative ring the transvection is
Mathlib's one viewed along `Matrix.SpecialLinearGroup.toGL`
(`TauCeti.toGL_transvection_eq_transvectionUnit`), and it is also Mathlib's
`Matrix.GeneralLinearGroup.transvection` (`TauCeti.transvectionUnit_eq_transvection`).

Writing `xᵢⱼ(c)` for the transvection, the relations are

* `xᵢⱼ(c) xₖₗ(d) = xₖₗ(d) xᵢⱼ(c)` whenever `j ≠ k` and `l ≠ i`;
* `⁅xᵢⱼ(c), xⱼₗ(d)⁆ = xᵢₗ(cd)` whenever `i`, `j` and `l` are distinct.

They are the **Chevalley commutator relations** of the general linear group. Reading the pair
`(i, j)` as the root `εᵢ - εⱼ` of the diagonal torus, the first covers every pair of roots whose
sum is neither a root nor zero, and the second every pair whose sum is a root:
`(εᵢ - εⱼ) + (εⱼ - εₗ)` is `εᵢ - εₗ`. In type `A` the structure constants are `±1`; the chosen
orientation in the second relation gives `1`, which is why its right-hand side is `xᵢₗ(cd)`.

The one remaining case, `xᵢⱼ(c)` against `xⱼᵢ(d)`, is deliberately absent: there the sum of the two
roots is zero, and no commutator formula in terms of a single root subgroup holds.

The opposite root subgroups nevertheless build the standard Weyl representative
`nᵢⱼ = xᵢⱼ(1) xⱼᵢ(-1) xᵢⱼ(1)`, the signed Weyl word. Over every ring it is the signed permutation
matrix `!![0, 1; -1, 0]` in the coordinates `i`, `j` and the identity elsewhere, its square is
`-1` on the plane of `i` and `j`, and the product `nᵢⱼ nₖᵢ` is the permutation matrix of a
three-cycle. The file also records its inverse and its conjugation action on the other
transvections; this is the normalizer half of the data pinning the elementary matrices against
the torus.

Over any ring, `TauCeti.diagGL_mul_transvectionUnit_mul_inv` says that conjugating a transvection
by an invertible diagonal matrix multiplies its parameter on both sides: `t xᵢⱼ(c) t⁻¹` is
`xᵢⱼ(tᵢ c tⱼ⁻¹)`. When `A` is commutative this rescales the parameter by `tᵢ tⱼ⁻¹`, the value at
`t` of the root `εᵢ - εⱼ`. Together with the two relations above these are the equations that pin
the elementary matrices against the diagonal torus.

## Main definitions

* `TauCeti.transvectionUnit`: a transvection `1 + c Eᵢⱼ` at a pair of distinct indices, as an
  element of `GL n A` over a ring `A`; over a commutative ring it is
  `Matrix.SpecialLinearGroup.transvection` along `Matrix.SpecialLinearGroup.toGL`.
* `TauCeti.transvectionHom`: the resulting homomorphism from the additive group of `A`.
* `TauCeti.commutingTransvectionPairHom`: the product of two commuting transvection
  homomorphisms, with a shared parameter.
* `TauCeti.transvectionWeylElement`: the standard Weyl representative exchanging two indices.

## Main results

* `TauCeti.toGL_transvection_eq_transvectionUnit`: over a commutative ring,
  `TauCeti.transvectionUnit` is Mathlib's special-linear transvection viewed in `GL n A`.
* `TauCeti.transvectionUnit_mem_of_adjacent`: a subgroup containing the adjacent transvections
  in both orientations contains every transvection.
* `TauCeti.commute_transvectionUnit`: transvections at index pairs that do not chain commute.
* `TauCeti.commutatorElement_transvectionUnit` and
  `TauCeti.commutatorElement_transvectionUnit_reverse`: the commutators of two chaining
  transvections in either orientation.
* `Equiv.reindexGL_transvectionUnit`: relabelling the indices sends a transvection to the
  transvection at the relabelled pair of indices.
* `TauCeti.det_transvectionUnit` and `TauCeti.transvectionUnit_injective`: a transvection has
  determinant `1`, and distinct parameters give distinct transvections.
* `TauCeti.transvectionUnit_pow`: the `m`-th power of `xᵢⱼ(c)` is `xᵢⱼ(mc)`.
* `TauCeti.diagGL_mul_transvectionUnit_mul_inv`: conjugation by an invertible diagonal matrix.
* `TauCeti.transvectionUnit_mul_diagGL` and `TauCeti.transvectionUnit_zpow_mul_diagGL_zpow`: moving
  a transvection past an invertible diagonal matrix, in general and for powers of one unit.
* `TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL`: conjugation by a
  permutation matrix relabels the two indices.
* `TauCeti.diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul`: conjugation by the inverse of a
  monomial matrix.
* `TauCeti.diagGL_mulSingle_mul_permutationGL_swap_mul_transvectionUnit_mul` and
  `TauCeti.diagGL_mulSingle_mul_permutationGL_swap_mul_transvectionUnit_mul_eq_inv_mul_mul`:
  conjugation by the involution `diag(c, c⁻¹) (a b)`, as the opposite transvection and, for an
  invertible parameter, as a product with the involution itself.
* `TauCeti.map_transvectionUnit` and `TauCeti.map_transvectionWeylElement`: transvections and their
  Weyl representatives are natural in the base ring.
* `TauCeti.coe_transvectionWeylElement` and `TauCeti.coe_transvectionWeylElement_fin_two`: the
  signed Weyl word is `1 - Eᵢᵢ - Eⱼⱼ + Eᵢⱼ - Eⱼᵢ`, which in size two is `!![0, 1; -1, 0]`.
* `TauCeti.transvectionWeylElement_mul_self` and
  `TauCeti.transvectionWeylElement_fin_two_mul_self`: its square is the diagonal matrix with
  `-1` in positions `i` and `j`, which in size two is `-1`.
* `TauCeti.transvectionWeylElement_eq_diagGL_mul_permutationGL`: it is the permutation matrix of
  the transposition of `i` and `j` with its `j`-th row negated.
* `TauCeti.coe_transvectionWeylElement_mul_mul_inv_apply`: conjugation by it relabels the
  entries of a matrix by the transposition of `i` and `j` and negates its `j`-th row and column.
* `TauCeti.permutationGL_swap_mul_swap_same_eq_transvectionWeylElement_mul`: the permutation
  matrix of the three-cycle `(i j) (i k)` is `nᵢⱼ nₖᵢ`.
* `TauCeti.transvectionWeylElement_inv`: the representative for the opposite root is the inverse.
* `TauCeti.transvectionWeylElement_mul_transvectionUnit` and
  `TauCeti.transvectionUnit_mul_transvectionWeylElement`: the product of a Weyl representative and
  a transvection with invertible parameter, as a product of transvections and a diagonal matrix.
* `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_self` and
  `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_symm`: the reflection exchanges
  its two root subgroups and negates their parameters.
* `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_left` and
  `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_right`: conjugation by `nᵢⱼ`
  moves an occurrence of `j` to `i` with unchanged parameter. Applying these at the opposite root
  describes the reverse index movement by conjugation with `nᵢⱼ⁻¹`.
* `TauCeti.commute_transvectionUnit_transvectionWeylElement` and
  `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_of_ne`: a transvection whose two
  indices avoid `i` and `j` commutes with `nᵢⱼ`, so conjugation by `nᵢⱼ` fixes it.
* `TauCeti.transvectionWeylElement_mul_diagGL_mul_inv`: conjugation by `nᵢⱼ` exchanges the
  two corresponding diagonal coordinates.

## References

* R. W. Carter, *Simple Groups of Lie Type* (1972), §11.3, where these relations are the type `A`
  case of the Chevalley commutator formula.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3.
-/

public section

open Matrix

open scoped commutatorElement

namespace TauCeti

universe u v

variable {n : Type*} [DecidableEq n] {A : Type u} {i j k l : n}

/-! ## Transvections as invertible matrices -/

section Ring

variable [Fintype n] [Ring A]

/-- A transvection `1 + c Eᵢⱼ` at a pair of distinct indices, as an element of `GL n A` over a
possibly noncommutative ring; its inverse is `1 - c Eᵢⱼ`. It is the value at `c` of the root
subgroup homomorphism `TauCeti.transvectionHom` attached to the root `εᵢ - εⱼ` of the diagonal
torus. -/
def transvectionUnit (hij : i ≠ j) (c : A) : GL n A where
  val := 1 + single i j c
  inv := 1 + single i j (-c)
  val_inv := by simp [add_mul, mul_add, hij.symm, add_assoc, ← single_add]
  inv_val := by simp [add_mul, mul_add, hij.symm, add_assoc, ← single_add]

/-- The matrix underlying `TauCeti.transvectionUnit` is `1 + c Eᵢⱼ`. This is the `simp` normal
form over a noncommutative ring; it has low priority so that over a commutative ring the
higher-priority `TauCeti.coe_transvectionUnit` fires first and rewrites to Mathlib's
`Matrix.transvection`, the form its transvection lemmas expect. -/
@[simp low]
theorem coe_transvectionUnit_eq_one_add_single (hij : i ≠ j) (c : A) :
    (transvectionUnit hij c : Matrix n n A) = 1 + single i j c :=
  (rfl)


/-- Multiplying a matrix in `GL n A` on the right by the transvection `x_{ab}(c)` adds `g i a * c`
to column `b` and leaves all other columns unchanged. -/
theorem coe_mul_transvectionUnit_apply (g : GL n A) {a b : n} (hab : a ≠ b) (c : A) (i j : n) :
    ((g * transvectionUnit hab c : GL n A) : Matrix n n A) i j =
      g i j + if j = b then g i a * c else 0 := by
  rw [Units.val_mul, coe_transvectionUnit_eq_one_add_single, Matrix.mul_one_add_single_apply]
/-- A transvection acts on column vectors by the elementary row operation adding `c` times the
`j`-th coordinate to the `i`-th one. -/
theorem transvectionUnit_mulVec (hij : i ≠ j) (c : A) (v : n → A) :
    (transvectionUnit hij c : Matrix n n A) *ᵥ v = Function.update v i (v i + c * v j) := by
  rw [coe_transvectionUnit_eq_one_add_single, add_mulVec, one_mulVec, single_mulVec]
  ext k
  rcases eq_or_ne k i with rfl | hk <;> simp [*]

/-- A transvection acts on row vectors by the elementary column operation adding the `i`-th
coordinate times `c` to the `j`-th one. -/
theorem vecMul_transvectionUnit (hij : i ≠ j) (c : A) (v : n → A) :
    v ᵥ* (transvectionUnit hij c : Matrix n n A) = Function.update v j (v j + v i * c) := by
  rw [coe_transvectionUnit_eq_one_add_single, vecMul_add, vecMul_one]
  ext k
  rcases eq_or_ne k j with rfl | hk
  · simp [vecMul, dotProduct, single_apply]
  · simp [vecMul, dotProduct, hk, hk.symm]

/-- The transvection of parameter zero is the identity. -/
@[simp]
theorem transvectionUnit_zero (hij : i ≠ j) : transvectionUnit hij (0 : A) = 1 :=
  Units.ext (by simp [coe_transvectionUnit_eq_one_add_single])

/-- The parameter of a transvection is additive: the root subgroup is one-parameter. -/
@[simp]
theorem transvectionUnit_add (hij : i ≠ j) (c d : A) :
    transvectionUnit hij (c + d) = transvectionUnit hij c * transvectionUnit hij d :=
  Units.ext (by
    simp [coe_transvectionUnit_eq_one_add_single, add_mul, mul_add, hij.symm, single_add,
      add_assoc])

/-- The inverse of a transvection negates its parameter. -/
@[simp]
theorem transvectionUnit_inv (hij : i ≠ j) (c : A) :
    (transvectionUnit hij c)⁻¹ = transvectionUnit hij (-c) :=
  Units.ext (rfl)

/-- The transvections at a fixed pair of distinct indices form a one-parameter subgroup of
`GL n A`, isomorphic to the additive group of `A`. This is the root subgroup of `εᵢ - εⱼ`. -/
def transvectionHom (hij : i ≠ j) : Multiplicative A →* GL n A where
  toFun c := transvectionUnit hij c.toAdd
  map_one' := transvectionUnit_zero hij
  map_mul' c d := transvectionUnit_add hij c.toAdd d.toAdd

/-- The value of the root subgroup homomorphism is the transvection of the parameter. -/
@[simp]
theorem transvectionHom_apply (hij : i ≠ j) (c : Multiplicative A) :
    transvectionHom hij c = transvectionUnit hij (Multiplicative.toAdd c) :=
  (rfl)

/-- The `m`-th power of a transvection is the transvection with `m` times the parameter. -/
@[simp]
theorem transvectionUnit_pow (hij : i ≠ j) (c : A) (m : ℕ) :
    transvectionUnit hij c ^ m = transvectionUnit hij ((m : A) * c) := by
  simpa [nsmul_eq_mul] using (map_pow (transvectionHom hij) (Multiplicative.ofAdd c) m).symm

/-- Transvections with equal index pairs are equal. -/
theorem transvectionUnit_congr {i' j' : n} (hij : i ≠ j) (hij' : i' ≠ j') (hi : i = i')
    (hj : j = j') (c : A) : transvectionUnit hij c = transvectionUnit hij' c := by
  subst hi hj
  rfl

/-- The `(i, j)` entry of the transvection `1 + c Eᵢⱼ` is `c`. -/
@[simp]
theorem coe_transvectionUnit_apply_same (hij : i ≠ j) (c : A) :
    (transvectionUnit hij c : Matrix n n A) i j = c := by
  rw [coe_transvectionUnit_eq_one_add_single, Matrix.one_add_single_apply_same hij]

/-- The entries of a transvection away from the diagonal. -/
theorem coe_transvectionUnit_apply_of_ne (hij : i ≠ j) (hkl : k ≠ l) (c : A) :
    (transvectionUnit hij c : Matrix n n A) k l = if i = k ∧ j = l then c else 0 := by
  rw [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, one_apply_ne hkl, zero_add,
    single_apply]

/-- Distinct parameters give distinct transvections: the parameter is the `(i, j)` entry. So the
root subgroup is a copy of the additive group of `A` inside `GL n A`, not a quotient of it. -/
theorem transvectionUnit_injective (hij : i ≠ j) :
    Function.Injective fun c : A => transvectionUnit hij c := by
  intro c d h
  simpa [coe_transvectionUnit_apply_same] using
    congrArg (fun u : GL n A => (u : Matrix n n A) i j) h

/-- The bundled root subgroup homomorphism is injective. -/
theorem transvectionHom_injective (hij : i ≠ j) :
    Function.Injective (transvectionHom (A := A) hij) := by
  intro c d h
  apply Multiplicative.toAdd.injective
  apply transvectionUnit_injective hij
  simpa only [transvectionHom_apply] using h

/-- Transvections at index pairs that do not chain commute in `GL n A`. -/
theorem commute_transvectionUnit (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i)
    (c d : A) : Commute (transvectionUnit hij c) (transvectionUnit hkl d) :=
  Units.ext (by
    simp [coe_transvectionUnit_eq_one_add_single, add_mul, mul_add, hjk, hli]
    abel)

/-- Two pointwise commuting transvection homomorphisms, evaluated at a shared parameter after a
chosen endomorphism in the second component. This packages the standard construction of a
one-parameter subgroup as a product of two commuting elementary one-parameter subgroups. -/
def commutingTransvectionPairHom (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i)
    (second : Multiplicative A →* Multiplicative A) : Multiplicative A →* GL n A :=
  ((transvectionHom hij).noncommCoprod (transvectionHom hkl)
      (fun c d ↦ by simpa only [transvectionHom_apply] using
        commute_transvectionUnit hij hkl hjk hli c.toAdd d.toAdd)).comp
    ((MonoidHom.id _).prod second)

/-- The commuting-pair homomorphism evaluates to the product of its two transvections. -/
@[simp]
theorem commutingTransvectionPairHom_apply (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hli : l ≠ i) (second : Multiplicative A →* Multiplicative A) (c : Multiplicative A) :
    commutingTransvectionPairHom hij hkl hjk hli second c =
      transvectionUnit hij c.toAdd * transvectionUnit hkl (second c).toAdd := by
  simp [commutingTransvectionPairHom]

/-- The product of two chaining transvections in `GL n A`, in the two orders. -/
theorem transvectionUnit_mul_transvectionUnit_eq_mul_mul
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (c d : A) :
    transvectionUnit hij c * transvectionUnit hjl d =
      transvectionUnit hjl d * transvectionUnit hij c * transvectionUnit hil (c * d) :=
  Units.ext (by
    simp [coe_transvectionUnit_eq_one_add_single, add_mul, mul_add, hij.symm, hil.symm]
    abel)

/-- **The Chevalley commutator relation of type `A`.** The commutator of the root subgroup elements
`xᵢⱼ(c)` and `xⱼₗ(d)`, for distinct `i`, `j` and `l`, is `xᵢₗ(cd)`: the root `εᵢ - εₗ` is the sum
of `εᵢ - εⱼ` and `εⱼ - εₗ`, and the structure constant is `1`. -/
theorem commutatorElement_transvectionUnit (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (c d : A) :
    ⁅transvectionUnit hij c, transvectionUnit hjl d⁆ = transvectionUnit hil (c * d) := by
  ext : 1
  simp only [commutatorElement_def, Units.val_mul, transvectionUnit_inv,
    coe_transvectionUnit_eq_one_add_single, ← single_neg]
  simp [add_mul, mul_add, hij.symm, hjl.symm, hil.symm]
  abel

/-- The reverse-orientation form of the type-`A` Chevalley commutator relation:
`[xᵢⱼ(c), xₖᵢ(d)] = xₖⱼ(-(dc))`. -/
theorem commutatorElement_transvectionUnit_reverse
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (c d : A) :
    ⁅transvectionUnit hij c, transvectionUnit hki d⁆ = transvectionUnit hkj (-(d * c)) := by
  calc
    ⁅transvectionUnit hij c, transvectionUnit hki d⁆ =
        ⁅transvectionUnit hki d, transvectionUnit hij c⁆⁻¹ :=
      (commutatorElement_inv _ _).symm
    _ = (transvectionUnit hkj (d * c))⁻¹ := by
      rw [commutatorElement_transvectionUnit hki hij hkj]
    _ = transvectionUnit hkj (-(d * c)) := transvectionUnit_inv hkj (d * c)

/-- The commutator of opposite transvections `xᵢₖ(c)` and `xₖᵢ(d)` with `d * c = 0` is the
matrix `1 + (c * d) Eᵢᵢ`, which differs from the identity only in the diagonal entry `(i, i)`. -/
theorem coe_commutatorElement_transvectionUnit_of_mul_eq_zero (hik : i ≠ k) {c d : A}
    (hdc : d * c = 0) :
    (⁅transvectionUnit hik c, transvectionUnit hik.symm d⁆ : GL n A) =
      (1 : Matrix n n A) + single i i (c * d) := by
  simp only [commutatorElement_def, Units.val_mul, transvectionUnit_inv,
    coe_transvectionUnit_eq_one_add_single]
  simp [add_mul, mul_add, hik, hik.symm, single_mul_single_same, hdc, mul_assoc, ← single_neg]
  abel

/-! ## Weyl elements -/

/-- The standard representative in `GL n A` of the Weyl-group transposition exchanging `i` and
`j`, written as the three-factor word `xᵢⱼ(1) xⱼᵢ(-1) xᵢⱼ(1)`. -/
def transvectionWeylElement (hij : i ≠ j) : GL n A :=
  transvectionUnit hij 1 * transvectionUnit hij.symm (-1) * transvectionUnit hij 1

/-- The transvection Weyl element is its standard three-factor word. -/
theorem transvectionWeylElement_def (hij : i ≠ j) :
    transvectionWeylElement (A := A) hij =
      transvectionUnit hij 1 * transvectionUnit hij.symm (-1) * transvectionUnit hij 1 := (rfl)

/-- A transvection whose two indices both avoid `i` and `j` commutes with the Weyl representative
exchanging `i` and `j`: it commutes with each of the three transvections of the defining word. -/
theorem commute_transvectionUnit_transvectionWeylElement (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (hik : i ≠ k) (hlj : l ≠ j) (c : A) :
    Commute (transvectionUnit hkl c) (transvectionWeylElement (A := A) hij) := by
  rw [transvectionWeylElement_def]
  have hpos : Commute (transvectionUnit hkl c) (transvectionUnit hij (1 : A)) :=
    commute_transvectionUnit hkl hij hli hjk c 1
  have hneg : Commute (transvectionUnit hkl c) (transvectionUnit hij.symm (-1 : A)) :=
    commute_transvectionUnit hkl hij.symm hlj hik c (-1)
  exact (hpos.mul_right hneg).mul_right hpos

/-- **The signed Weyl word as a matrix.** The Weyl representative `xᵢⱼ(1) xⱼᵢ(-1) xᵢⱼ(1)` is
`1 - Eᵢᵢ - Eⱼⱼ + Eᵢⱼ - Eⱼᵢ`: in the coordinates `i`, `j` it is `!![0, 1; -1, 0]`, and it is the
identity on the other coordinates. -/
theorem coe_transvectionWeylElement (hij : i ≠ j) :
    ((transvectionWeylElement (A := A) hij : GL n A) : Matrix n n A) =
      1 - single i i 1 - single j j 1 + single i j 1 - single j i 1 := by
  simp only [transvectionWeylElement_def, Units.val_mul, coe_transvectionUnit_eq_one_add_single]
  simp [add_mul, mul_add, hij.symm, ← single_neg]
  abel

/-- The entries of the Weyl representative exchanging `i` and `j`: its `i`-th row is the `j`-th
row of the identity, its `j`-th row is minus the `i`-th row of the identity, and every other row
is that of the identity. -/
theorem coe_transvectionWeylElement_apply (hij : i ≠ j) (a b : n) :
    ((transvectionWeylElement (A := A) hij : GL n A) : Matrix n n A) a b =
      if a = i then (1 : Matrix n n A) j b
      else if a = j then -(1 : Matrix n n A) i b
      else (1 : Matrix n n A) a b := by
  rw [coe_transvectionWeylElement]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> subst_vars <;> simp_all [Matrix.one_apply, eq_comm]

private theorem coe_transvectionWeylElement_mul_apply (hij : i ≠ j) (M : Matrix n n A)
    (a b : n) :
    (((transvectionWeylElement (A := A) hij : GL n A) : Matrix n n A) * M) a b =
      if a = i then M j b else if a = j then -M i b else M a b := by
  rw [Matrix.mul_apply]
  simp_rw [coe_transvectionWeylElement_apply hij a]
  by_cases hai : a = i
  · subst a
    simp [Matrix.one_apply]
  · by_cases haj : a = j
    · subst a
      simp [Matrix.one_apply, hij.symm]
    · simp [Matrix.one_apply, hai, haj]

/-- The product of the Weyl representatives for the opposite roots `εᵢ-εⱼ` and `εⱼ-εᵢ` is the
identity. -/
@[simp]
theorem transvectionWeylElement_mul_symm (hij : i ≠ j) :
    transvectionWeylElement (A := A) hij * transvectionWeylElement hij.symm = 1 := by
  apply Units.ext
  ext a b
  rw [Units.val_mul]
  rw [coe_transvectionWeylElement_mul_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp_all [coe_transvectionWeylElement_apply, Matrix.one_apply]

/-- The inverse of the Weyl representative for `εᵢ-εⱼ` is the representative for the
opposite root `εⱼ-εᵢ`. -/
@[simp]
theorem transvectionWeylElement_inv (hij : i ≠ j) :
    (transvectionWeylElement (A := A) hij)⁻¹ = transvectionWeylElement hij.symm :=
  inv_eq_of_mul_eq_one_right (transvectionWeylElement_mul_symm hij)

/-- **The square of the signed Weyl word** is the diagonal matrix with `-1` in positions `i` and
`j` and `1` elsewhere: on the plane of the coordinates `i` and `j` it is `-1`. -/
theorem transvectionWeylElement_mul_self (hij : i ≠ j) :
    transvectionWeylElement (A := A) hij * transvectionWeylElement hij =
      GeneralLinearGroup.diagonal (Pi.mulSingle i (-1) * Pi.mulSingle j (-1)) := by
  ext a b
  rw [Units.val_mul, coe_transvectionWeylElement_mul_apply,
      GeneralLinearGroup.coe_diagonal_apply_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> subst_vars <;>
    simp_all [coe_transvectionWeylElement_apply, Matrix.one_apply, eq_comm]

/-- The signed Weyl word is a signed permutation matrix: it is the permutation matrix of the
transposition of `i` and `j`, with its `j`-th row negated. -/
theorem transvectionWeylElement_eq_diagGL_mul_permutationGL (hij : i ≠ j) :
    transvectionWeylElement (A := A) hij =
      GeneralLinearGroup.diagonal (Pi.mulSingle j (-1)) * permutationGL (Equiv.swap i j) := by
  ext a b
  rw [coe_transvectionWeylElement_apply, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
      permutationGL_coe,
    Matrix.diagonal_mul]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> subst_vars <;>
    simp_all [Matrix.one_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.swap_apply_def, eq_comm]

/-- **Conjugation by the signed Weyl word**: `nᵢⱼ g nᵢⱼ⁻¹` relabels both indices of `g` by the
transposition of `i` and `j`, and negates its `j`-th row and its `j`-th column. -/
theorem coe_transvectionWeylElement_mul_mul_inv_apply (hij : i ≠ j) (g : GL n A) (a b : n) :
    ((transvectionWeylElement hij * g * (transvectionWeylElement hij)⁻¹ : GL n A) :
        Matrix n n A) a b =
      (if a = j then -1 else 1) * (g : Matrix n n A) (Equiv.swap i j a) (Equiv.swap i j b) *
        (if b = j then -1 else 1) := by
  have h : transvectionWeylElement (A := A) hij * g * (transvectionWeylElement hij)⁻¹ =
      GeneralLinearGroup.diagonal (Pi.mulSingle j (-1)) *
        ((permutationGL (Equiv.swap i j))⁻¹ * g * permutationGL (Equiv.swap i j)) *
          (GeneralLinearGroup.diagonal (Pi.mulSingle j (-1)))⁻¹ := by
    rw [transvectionWeylElement_eq_diagGL_mul_permutationGL, _root_.mul_inv_rev,
      permutationGL_swap_inv]
    group
  rw [h, diagGL_mul_mul_inv_apply, coe_permutationGL_inv_mul_mul_permutationGL_apply]
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb]

/-- The permutation matrix of the three-cycle `(i j) (i k)` is the product of the two signed Weyl
words `nᵢⱼ nₖᵢ`: their signs cancel. -/
theorem permutationGL_swap_mul_swap_same_eq_transvectionWeylElement_mul (hij : i ≠ j)
    (hik : i ≠ k) :
    permutationGL (k := A) (Equiv.swap i j * Equiv.swap i k) =
      transvectionWeylElement hij * transvectionWeylElement hik.symm := by
  ext a b
  rw [Units.val_mul, coe_transvectionWeylElement_mul_apply, permutationGL_coe]
  simp only [coe_transvectionWeylElement_apply, Matrix.one_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    _root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_def]
  split_ifs <;> grind

/-- In size two the signed Weyl word `x₀₁(1) x₁₀(-1) x₀₁(1)` is the matrix `!![0, 1; -1, 0]`. -/
theorem coe_transvectionWeylElement_fin_two :
    ((transvectionWeylElement (A := A) (zero_ne_one : (0 : Fin 2) ≠ 1) : GL (Fin 2) A) :
      Matrix (Fin 2) (Fin 2) A) = !![0, 1; -1, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [coe_transvectionWeylElement_apply]

/-- In size two the square of the signed Weyl word is `-1`. -/
theorem transvectionWeylElement_fin_two_mul_self :
    transvectionWeylElement (A := A) (zero_ne_one : (0 : Fin 2) ≠ 1) *
      transvectionWeylElement zero_ne_one = -1 := by
  rw [transvectionWeylElement_mul_self]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-! ## Conjugation by invertible diagonal matrices -/

/-- Conjugating the root subgroup element `xᵢⱼ(c)` by the diagonal matrix with entries `t` gives
`xᵢⱼ(tᵢ c tⱼ⁻¹)`, over any ring. When `A` is commutative this rescales the parameter by `tᵢ tⱼ⁻¹`,
the value at `t` of the root `εᵢ - εⱼ`. This is the equation pinning the root subgroup against the
diagonal torus. -/
theorem diagGL_mul_transvectionUnit_mul_inv (hij : i ≠ j) (t : n → Aˣ) (c : A) :
    GeneralLinearGroup.diagonal t * transvectionUnit hij c * (GeneralLinearGroup.diagonal t)⁻¹ =
      transvectionUnit hij ((t i : A) * c * ((t j)⁻¹ : Aˣ)) := by
  have hval : ((((GeneralLinearGroup.diagonal t)⁻¹ : GL n A)) : Matrix n n A) =
      diagonal fun a => (((t a)⁻¹ : Aˣ) : A) := by
    rw [← map_inv GeneralLinearGroup.diagonal t, GeneralLinearGroup.coe_diagonal_apply]
    simp
  have hd : diagonal (fun a => (t a : A)) * diagonal (fun a => (((t a)⁻¹ : Aˣ) : A)) = 1 := by
    rw [diagonal_mul_diagonal]
    exact diagonal_eq_one.2 (funext fun a => (t a).mul_inv)
  refine Units.ext ?_
  -- `t (1 + c Eᵢⱼ) t⁻¹ = t t⁻¹ + tᵢ c tⱼ⁻¹ Eᵢⱼ`
  simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single,
      GeneralLinearGroup.coe_diagonal_apply, hval,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hd, diagonal_mul_single_mul_diagonal]

/-- Moving a transvection past `GeneralLinearGroup.diagonal t` rescales its entry by
`(t i)⁻¹ * c * t j`. -/
theorem transvectionUnit_mul_diagGL (hij : i ≠ j) (t : n → Aˣ) (c : A) :
    transvectionUnit hij c * GeneralLinearGroup.diagonal t =
      GeneralLinearGroup.diagonal t * transvectionUnit hij ((((t i)⁻¹ : Aˣ) : A) * c *
          (t j : A)) := by
  have h := diagGL_mul_transvectionUnit_mul_inv hij t ((((t i)⁻¹ : Aˣ) : A) * c * (t j : A))
  have harg : (t i : A) * ((((t i)⁻¹ : Aˣ) : A) * c * (t j : A)) * ((t j)⁻¹ : Aˣ) = c := by
    simp [mul_assoc]
  rw [harg] at h
  exact eq_mul_inv_iff_mul_eq.mp h.symm

end Ring

variable [CommRing A]

section Unit

variable [Fintype n]

/-- Over a commutative ring, the matrix underlying `TauCeti.transvectionUnit` is Mathlib's
transvection. -/
@[simp]
theorem coe_transvectionUnit (hij : i ≠ j) (c : A) :
    (transvectionUnit hij c : Matrix n n A) = transvection i j c :=
  (rfl)

/-- Viewing a special-linear transvection in the general linear group gives
`TauCeti.transvectionUnit`. -/
theorem toGL_transvection_eq_transvectionUnit (hij : i ≠ j) (c : A) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) =
      transvectionUnit hij c :=
  Units.ext (rfl)

/-- Over a commutative ring, `TauCeti.transvectionUnit` is Mathlib's
`Matrix.GeneralLinearGroup.transvection`. -/
theorem transvectionUnit_eq_transvection (hij : i ≠ j) (c : A) :
    transvectionUnit hij c = Matrix.GeneralLinearGroup.transvection i j hij c :=
  Units.ext (rfl)

/-- Moving the transvection `xᵢⱼ(π^k c)` past the diagonal matrix with entries `π^(aₗ)` changes the
exponent `k` to `k + aⱼ - aᵢ`. -/
theorem transvectionUnit_zpow_mul_diagGL_zpow (hij : i ≠ j) (π : Aˣ) (a : n → ℤ) (k : ℤ) (c : A) :
    transvectionUnit hij (((π ^ k : Aˣ) : A) * c) *
        GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) =
      GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
        transvectionUnit hij (((π ^ (k + a j - a i) : Aˣ) : A) * c) := by
  rw [transvectionUnit_mul_diagGL, _root_.zpow_sub, _root_.zpow_add]
  congr 2
  push_cast
  ring

/-- A transvection has determinant one, so the root subgroup lands in `SLₙ`. -/
@[simp]
theorem det_transvectionUnit (hij : i ≠ j) (c : A) :
    Matrix.GeneralLinearGroup.det (transvectionUnit hij c) = 1 := by
  rw [← toGL_transvection_eq_transvectionUnit]
  exact SpecialLinearGroup.coeToGL_det _

private theorem transpose_coe_transvectionWeylElement_symm (hij : i ≠ j) :
    (((transvectionWeylElement (A := A) hij.symm : GL n A) : Matrix n n A).transpose) =
      ((transvectionWeylElement hij : GL n A) : Matrix n n A) := by
  ext a b
  rw [Matrix.transpose_apply, coe_transvectionWeylElement_apply,
    coe_transvectionWeylElement_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp_all [Matrix.one_apply, eq_comm]

/-- Conjugation by the Weyl representative for `εᵢ-εⱼ` sends its own root subgroup to
the opposite root subgroup and negates the parameter. -/
@[simp]
theorem transvectionWeylElement_mul_transvectionUnit_mul_inv_self (hij : i ≠ j) (c : A) :
    transvectionWeylElement hij * transvectionUnit hij c *
        transvectionWeylElement hij.symm =
      transvectionUnit hij.symm (-c) := by
  rw [← transvectionWeylElement_inv hij]
  ext a b
  rw [coe_transvectionWeylElement_mul_mul_inv_apply, coe_transvectionUnit, coe_transvectionUnit]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp_all [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, eq_comm,
        Equiv.swap_apply_def]

/-- Conjugation by the Weyl representative for `εᵢ-εⱼ` sends the opposite root subgroup
back to its root subgroup and negates the parameter. -/
@[simp]
theorem transvectionWeylElement_mul_transvectionUnit_mul_inv_symm (hij : i ≠ j) (c : A) :
    transvectionWeylElement hij * transvectionUnit hij.symm c *
        transvectionWeylElement hij.symm =
      transvectionUnit hij (-c) := by
  have hT : (((transvectionWeylElement (A := A) hij : GL n A) : Matrix n n A)).transpose =
      ((transvectionWeylElement hij.symm : GL n A) : Matrix n n A) :=
    transpose_coe_transvectionWeylElement_symm (A := A) hij.symm
  have h := congrArg Matrix.transpose (congrArg Units.val
    (transvectionWeylElement_mul_transvectionUnit_mul_inv_self (A := A) hij c))
  apply Units.ext
  simpa only [Units.val_mul, coe_transvectionUnit, Matrix.transpose_mul, mul_assoc,
    Matrix.transpose_transvection, transpose_coe_transvectionWeylElement_symm (A := A) hij,
    hT] using h

/-- Conjugation by the Weyl representative exchanging `i` and `j` replaces the left index `j`
of `xⱼₖ(c)` by `i`. -/
@[simp]
theorem transvectionWeylElement_mul_transvectionUnit_mul_inv_left
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c : A) :
    transvectionWeylElement hij * transvectionUnit hjk c *
        transvectionWeylElement hij.symm =
      transvectionUnit hik c := by
  rw [← transvectionWeylElement_inv hij]
  rw [transvectionWeylElement_def]
  set x := transvectionUnit hij (1 : A)
  set y := transvectionUnit hij.symm (-1 : A)
  set z := transvectionUnit hjk c
  set t := transvectionUnit hik c
  have hxz : MulAut.conj x z = t * z := by
    rw [conj_eq_commutatorElement_mul, commutatorElement_transvectionUnit hij hjk hik]
    simp only [one_mul, z, t]
  have hyt : MulAut.conj y t = z⁻¹ * t := by
    rw [conj_eq_commutatorElement_mul, commutatorElement_transvectionUnit hij.symm hik hjk]
    simp only [neg_one_mul, transvectionUnit_inv, z, t]
  have hyz : Commute y z :=
    commute_transvectionUnit hij.symm hjk hij hjk.symm (-1) c
  have hxt : Commute x t :=
    commute_transvectionUnit hij hik hij.symm hik.symm 1 c
  have htz : Commute t z :=
    commute_transvectionUnit hik hjk hjk.symm hik.symm c c
  calc
    (x * y * x) * z * (x * y * x)⁻¹ =
        x * (y * (x * z * x⁻¹) * y⁻¹) * x⁻¹ := by group
    _ = x * (y * (t * z) * y⁻¹) * x⁻¹ := by
      rw [← MulAut.conj_apply x z, hxz]
    _ = x * ((y * t * y⁻¹) * (y * z * y⁻¹)) * x⁻¹ := by group
    _ = x * ((z⁻¹ * t) * z) * x⁻¹ := by
      rw [← MulAut.conj_apply y t, hyt, hyz.mul_inv_cancel]
    _ = x * t * x⁻¹ := by rw [htz.symm.inv_mul_cancel]
    _ = t := hxt.mul_inv_cancel

/-- Conjugation by the Weyl representative exchanging `i` and `j` replaces the right index `j`
of `xₖⱼ(c)` by `i`. -/
@[simp]
theorem transvectionWeylElement_mul_transvectionUnit_mul_inv_right
    (hij : i ≠ j) (hkj : k ≠ j) (hki : k ≠ i) (c : A) :
    transvectionWeylElement hij * transvectionUnit hkj c *
        transvectionWeylElement hij.symm =
      transvectionUnit hki c := by
  rw [← transvectionWeylElement_inv hij]
  rw [transvectionWeylElement_def]
  set x := transvectionUnit hij (1 : A)
  set y := transvectionUnit hij.symm (-1 : A)
  set z := transvectionUnit hkj c
  set t := transvectionUnit hki c
  have hxz : Commute x z :=
    commute_transvectionUnit hij hkj hkj.symm hij.symm 1 c
  have hyz : MulAut.conj y z = t * z := by
    rw [conj_eq_commutatorElement_mul,
      commutatorElement_transvectionUnit_reverse hij.symm hkj hki]
    simp only [mul_neg, mul_one, neg_neg, z, t]
  have hxt : MulAut.conj x t = z⁻¹ * t := by
    rw [conj_eq_commutatorElement_mul,
      commutatorElement_transvectionUnit_reverse hij hki hkj]
    simp only [mul_one, transvectionUnit_inv, z, t]
  have htz : Commute t z :=
    commute_transvectionUnit hki hkj hki.symm hkj.symm c c
  calc
    (x * y * x) * z * (x * y * x)⁻¹ =
        x * (y * (x * z * x⁻¹) * y⁻¹) * x⁻¹ := by group
    _ = x * (y * z * y⁻¹) * x⁻¹ := by rw [hxz.mul_inv_cancel]
    _ = x * (t * z) * x⁻¹ := by rw [← MulAut.conj_apply y z, hyz]
    _ = (x * t * x⁻¹) * (x * z * x⁻¹) := by group
    _ = (z⁻¹ * t) * z := by rw [← MulAut.conj_apply x t, hxt, hxz.mul_inv_cancel]
    _ = t := htz.symm.inv_mul_cancel

/-- Conjugation by the Weyl representative exchanging `i` and `j` fixes a transvection whose two
indices both avoid `i` and `j`: the reflection in `εᵢ - εⱼ` fixes the root `εₖ - εₗ`. -/
@[simp]
theorem transvectionWeylElement_mul_transvectionUnit_mul_inv_of_ne
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) (hik : i ≠ k) (hlj : l ≠ j) (c : A) :
    transvectionWeylElement hij * transvectionUnit hkl c *
        transvectionWeylElement hij.symm =
      transvectionUnit hkl c := by
  have hcomm := commute_transvectionUnit_transvectionWeylElement hij hkl hjk hli hik hlj c
  rw [← transvectionWeylElement_inv hij]
  exact hcomm.symm.mul_inv_cancel

/-- If a subgroup of `GL (Fin (m + 1), A)` contains every adjacent transvection in both
orientations, then it contains every elementary transvection. -/
theorem transvectionUnit_mem_of_adjacent {m : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) A))
    (hadjacent : ∀ {i j : Fin (m + 1)} (hij : i ≠ j) (c : A),
      i.val + 1 = j.val ∨ j.val + 1 = i.val → transvectionUnit hij c ∈ H)
    {i j : Fin (m + 1)} (hij : i ≠ j) (c : A) : transvectionUnit hij c ∈ H := by
  exact Subgroup.mem_of_adjacent_of_commutator H
    (fun hij c => transvectionUnit hij c)
    (fun hij hjk hik a => by
      simpa using commutatorElement_transvectionUnit hij hjk hik a 1)
    hadjacent hij c

end Unit

/-! ## Naturality in the base ring -/

section Map

variable [Fintype n] {B : Type v} [CommRing B]

/-- A transvection is natural in the base ring: applying a ring homomorphism entrywise to
`xᵢⱼ(c)` gives `xᵢⱼ(f c)`. -/
@[simp]
theorem map_transvectionUnit (f : A →+* B) (hij : i ≠ j) (c : A) :
    Matrix.GeneralLinearGroup.map f (transvectionUnit hij c) = transvectionUnit hij (f c) := by
  ext a b
  exact congrArg (fun s : Matrix.SpecialLinearGroup n B => (s : Matrix n n B) a b)
    (SpecialLinearGroup.map_transvection f hij c)

/-- A transvection Weyl representative is natural in the base ring. -/
@[simp]
theorem map_transvectionWeylElement (f : A →+* B) (hij : i ≠ j) :
    Matrix.GeneralLinearGroup.map f (transvectionWeylElement hij) =
      transvectionWeylElement hij := by
  simp [transvectionWeylElement]

end Map

/-! ## Conjugation by the diagonal torus -/

section Torus

variable {N : ℕ} {i j : Fin N}

/-- Conjugating an invertible diagonal matrix by the Weyl representative for `εᵢ - εⱼ`
exchanges its `i`-th and `j`-th diagonal entries. -/
@[simp]
theorem transvectionWeylElement_mul_diagGL_mul_inv (hij : i ≠ j) (t : Fin N → Aˣ) :
    transvectionWeylElement hij * GeneralLinearGroup.diagonal t * transvectionWeylElement hij.symm =
      GeneralLinearGroup.diagonal (t ∘ Equiv.swap i j) := by
  rw [← transvectionWeylElement_inv hij]
  ext a b
  rw [coe_transvectionWeylElement_mul_mul_inv_apply, GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      subst_vars <;> simp_all [Matrix.diagonal_apply, Equiv.swap_apply_def, eq_comm]

/-- The matrix factorisation
`s * x_{ab}(u) = x_{ab}(u⁻¹) * diag(-u⁻¹, u) * x_{ba}(u⁻¹)` for the transposition `s = swap a b`,
distinct indices `a ≠ b`, and a unit `u : Aˣ` of any ring `A`.
Adapted from grh-lean (`src/Lib/LocalGL/Iwahori/QuadraticRelation.lean`,
`New.swap_mul_transvectionGL`, Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem permutationGL_swap_mul_transvectionUnit {A : Type*} [Ring A] {m : Type*} [DecidableEq m]
    [Fintype m] {a b : m} (h : a ≠ b) (u : Aˣ) :
    permutationGL (Equiv.swap a b) * transvectionUnit h (u : A) =
      transvectionUnit h ((u⁻¹ : Aˣ) : A) *
        GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) *
        transvectionUnit h.symm ((u⁻¹ : Aˣ) : A) := by
  ext i j
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
      subst_vars <;>
      (first
        | exact absurd rfl h
        | simp_all [Units.val_mul, permutationGL_coe, PEquiv.toMatrix_mul_apply,
            coe_transvectionUnit_eq_one_add_single,
                GeneralLinearGroup.coe_diagonal_apply, mul_add, add_mul,
            Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply, apply_ite Units.val,
            Pi.mulSingle_apply, Equiv.swap_apply_def, eq_comm])

/-- The rank-one identity `[0, -1; 1, u] = [1, -u⁻¹; 0, 1] [u⁻¹, 0; 0, u] [1, 0; u⁻¹, 1]`, in the
rows and columns `a, b`. -/
theorem transvectionWeylElement_mul_transvectionUnit {A : Type*} [Ring A] {m : Type*}
    [DecidableEq m] [Fintype m] {a b : m} (h : a ≠ b) (u : Aˣ) :
    transvectionWeylElement h.symm * transvectionUnit h (u : A) =
      transvectionUnit h (-(u⁻¹ : Aˣ) : A) *
        GeneralLinearGroup.diagonal (Pi.mulSingle a u⁻¹ * Pi.mulSingle b u) *
        transvectionUnit h.symm ((u⁻¹ : Aˣ) : A) := by
  have hd : GeneralLinearGroup.diagonal (Pi.mulSingle a (-1)) *
        transvectionUnit h ((u⁻¹ : Aˣ) : A) =
      transvectionUnit h (-(u⁻¹ : Aˣ) : A) * GeneralLinearGroup.diagonal (Pi.mulSingle a (-1)) := by
    rw [transvectionUnit_mul_diagGL]
    simp [h.symm]
  have hc : (Pi.mulSingle a u⁻¹ * Pi.mulSingle b u : m → Aˣ) =
      Pi.mulSingle a (-1) * (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) := by
    rw [← mul_assoc, ← Pi.mulSingle_mul, neg_mul_neg, one_mul]
  rw [transvectionWeylElement_eq_diagGL_mul_permutationGL, Equiv.swap_comm, mul_assoc,
    permutationGL_swap_mul_transvectionUnit, hc, map_mul, ← mul_assoc, ← mul_assoc, hd]
  simp only [map_mul, mul_assoc]

/-- The rank-one identity `[-u, 1; -1, 0] = [1, 0; u⁻¹, 1] [-u, 0; 0, -u⁻¹] [1, -u⁻¹; 0, 1]`, in the
rows and columns `a, b`. -/
theorem transvectionUnit_mul_transvectionWeylElement {A : Type*} [Ring A] {m : Type*}
    [DecidableEq m] [Fintype m] {a b : m} (h : a ≠ b) (u : Aˣ) :
    transvectionUnit h (u : A) * transvectionWeylElement h =
      transvectionUnit h.symm ((u⁻¹ : Aˣ) : A) *
        GeneralLinearGroup.diagonal (Pi.mulSingle a (-u) * Pi.mulSingle b (-u⁻¹)) *
        transvectionUnit h (-(u⁻¹ : Aˣ) : A) := by
  have hd : (Pi.mulSingle a (-u) * Pi.mulSingle b (-u⁻¹) : m → Aˣ) =
      (Pi.mulSingle a (-u)⁻¹ * Pi.mulSingle b (-u))⁻¹ := by
    rw [_root_.mul_inv_rev, ← Pi.mulSingle_inv, ← Pi.mulSingle_inv, inv_inv, inv_neg,
      (Pi.mulSingle_commute h _ _).eq]
  have := congrArg (·⁻¹) (transvectionWeylElement_mul_transvectionUnit h (-u))
  simpa [_root_.mul_inv_rev, hd, ← map_inv, mul_assoc] using this

end Torus

end TauCeti

namespace Equiv

open TauCeti

variable {n m : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] {A : Type*} [Ring A]
  {i j : n}

/-- Relabelling the indices sends an elementary matrix to the elementary matrix with the same
parameter at the relabelled pair of indices. -/
theorem reindexGL_transvectionUnit (e : n ≃ m) (hij : i ≠ j) (a : A) :
    e.reindexGL A (transvectionUnit hij a) = transvectionUnit (e.injective.ne hij) a := by
  ext : 1
  simp [coe_transvectionUnit_eq_one_add_single, submatrix_add, submatrix_single_equiv,
    submatrix_one_equiv]

end Equiv

namespace TauCeti

section Permutation

variable {n : Type*} [DecidableEq n]

/-- Conjugating the transvection `xᵢⱼ(c)` by the permutation matrix of `σ` gives the transvection
`x_{σ⁻¹ i, σ⁻¹ j}(c)`. -/
@[simp]
theorem permutationGL_inv_mul_transvectionUnit_mul_permutationGL {A : Type*} [Ring A] [Fintype n]
    (σ : Equiv.Perm n) {i j : n} (hij : i ≠ j) (c : A) :
    (permutationGL (k := A) σ)⁻¹ * transvectionUnit hij c * permutationGL (k := A) σ =
      transvectionUnit (σ.symm.injective.ne hij) c := by
  simpa only [← map_inv, inv_inv, Equiv.Perm.inv_def, Equiv.symm_symm] using
    (permutationGL_mul_mul_inv (k := A) σ⁻¹ (transvectionUnit hij c)).trans
      (σ.symm.reindexGL_transvectionUnit hij c)

/-- Conjugation by the inverse of the monomial matrix with diagonal part `d` and permutation part
`σ` sends the transvection `xᵢⱼ(c)` to `x_{σ⁻¹ i, σ⁻¹ j}(dᵢ⁻¹ c dⱼ)`. -/
theorem diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul {A : Type*} [Ring A] [Fintype n]
    (d : n → Aˣ) (σ : Equiv.Perm n) {i j : n} (hij : i ≠ j) (c : A) :
    (GeneralLinearGroup.diagonal d * permutationGL σ)⁻¹ * transvectionUnit hij c *
        (GeneralLinearGroup.diagonal d * permutationGL σ) =
      transvectionUnit (σ.symm.injective.ne hij) (((d i)⁻¹ : Aˣ) * c * d j) := by
  have hd : (GeneralLinearGroup.diagonal d)⁻¹ * transvectionUnit hij c *
      GeneralLinearGroup.diagonal d = transvectionUnit hij (((d i)⁻¹ : Aˣ) * c * d j) := by
    rw [mul_assoc, transvectionUnit_mul_diagGL, inv_mul_cancel_left]
  rw [← permutationGL_inv_mul_transvectionUnit_mul_permutationGL σ hij, ← hd]
  group

/-- Conjugating the transvection at `(a, b)` by the transposition of `a` and `b` gives the
transvection at `(b, a)`. -/
@[simp]
theorem permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap {A : Type*} [Ring A]
    [Fintype n] {a b : n} (hab : a ≠ b) (c : A) :
    permutationGL (k := A) (Equiv.swap a b) * transvectionUnit hab c *
        permutationGL (k := A) (Equiv.swap a b) = transvectionUnit hab.symm c := by
  simpa only [permutationGL_swap_inv, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right] using
    permutationGL_inv_mul_transvectionUnit_mul_permutationGL (A := A) (Equiv.swap a b) hab c

/-- The monomial matrix `diag(c, c⁻¹) (a b)`, with `c` at the index `a` and `c⁻¹` at `b`, is an
involution. -/
theorem inv_diagGL_mulSingle_mul_permutationGL_swap {A : Type*} [Ring A] [Fintype n] (a b : n)
    (c : Aˣ) :
    (GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
        permutationGL (k := A) (Equiv.swap a b))⁻¹ =
      GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
        permutationGL (Equiv.swap a b) := by
  obtain rfl | hab := eq_or_ne a b
  · rw [← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one, map_one, one_mul,
      permutationGL_swap_inv]
  rw [_root_.mul_inv_rev, permutationGL_swap_inv, ← map_inv, permutationGL_mul_diagGL]
  congr 2
  ext i : 1
  by_cases hia : i = a
  · simp [hia, hab, hab.symm]
  by_cases hib : i = b
  · simp [hib, hab, hab.symm]
  · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne]

/-- Conjugation by the involution `m = diag(c, c⁻¹) (a b)`, with `c` at the index `a` and `c⁻¹` at
`b`, sends the transvection `x_{ab}(y)` to the opposite one `x_{ba}(c⁻¹ y c⁻¹)`. -/
theorem diagGL_mulSingle_mul_permutationGL_swap_mul_transvectionUnit_mul {A : Type*} [Ring A]
    [Fintype n] {a b : n} (hab : a ≠ b) (c : Aˣ) (y : A) :
    GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
        permutationGL (Equiv.swap a b) * transvectionUnit hab y *
        (GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
          permutationGL (Equiv.swap a b)) =
      transvectionUnit hab.symm ((c⁻¹ : Aˣ) * y * (c⁻¹ : Aˣ)) := by
  nth_rw 1 [← inv_diagGL_mulSingle_mul_permutationGL_swap]
  rw [diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul]
  simp [hab, hab.symm]

/-- **The rank one relation for a monomial involution.** Let `m = diag(c, c⁻¹) (a b)`, with `c` at
the index `a` and `c⁻¹` at `b`, and let `y` be a unit. Then
`m x_{ab}(y) m = (x_{ab}(y) d)⁻¹ m x_{ab}(c y⁻¹ c)`, where `d` is the diagonal matrix with the
entries `-y c⁻¹` at `a` and `y⁻¹ c` at `b`. -/
theorem diagGL_mulSingle_mul_permutationGL_swap_mul_transvectionUnit_mul_eq_inv_mul_mul
    {A : Type*} [Ring A] [Fintype n] {a b : n} (hab : a ≠ b) (c y : Aˣ) :
    GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
        permutationGL (Equiv.swap a b) * transvectionUnit hab (y : A) *
        (GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
          permutationGL (Equiv.swap a b)) =
      (transvectionUnit hab (y : A) * GeneralLinearGroup.diagonal
          (Pi.mulSingle a (-(y * c⁻¹)) * Pi.mulSingle b (y⁻¹ * c)))⁻¹ *
        (GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
          permutationGL (Equiv.swap a b)) *
        transvectionUnit hab ((c * y⁻¹ * c : Aˣ) : A) := by
  have hdiag : GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
      transvectionUnit hab (((c * y⁻¹ * c)⁻¹ : Aˣ) : A) = transvectionUnit hab (y : A) *
        GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) := by
    rw [← mul_inv_eq_iff_eq_mul, diagGL_mul_transvectionUnit_mul_inv]
    simp [hab, hab.symm, mul_assoc]
  have hD : (Pi.mulSingle a c * Pi.mulSingle b c⁻¹ * (Pi.mulSingle a (-(c * y⁻¹ * c)⁻¹) *
      Pi.mulSingle b (c * y⁻¹ * c)) : n → Aˣ) =
        Pi.mulSingle a (-(y * c⁻¹)) * Pi.mulSingle b (y⁻¹ * c) := by
    ext i : 1
    by_cases hia : i = a
    · subst hia
      simp [hab, mul_assoc]
    by_cases hib : i = b
    · subst hib
      simp [hab.symm, mul_assoc]
    · simp [hia, hib]
  have hrel : GeneralLinearGroup.diagonal (Pi.mulSingle a c * Pi.mulSingle b c⁻¹) *
        permutationGL (Equiv.swap a b) * transvectionUnit hab ((c * y⁻¹ * c : Aˣ) : A) =
      transvectionUnit hab (y : A) * GeneralLinearGroup.diagonal
        (Pi.mulSingle a (-(y * c⁻¹)) * Pi.mulSingle b (y⁻¹ * c)) *
          transvectionUnit hab.symm (((c * y⁻¹ * c)⁻¹ : Aˣ) : A) := by
    rw [mul_assoc, permutationGL_swap_mul_transvectionUnit hab, ← mul_assoc, ← mul_assoc, hdiag,
      mul_assoc (transvectionUnit _ _), ← map_mul, hD]
  rw [diagGL_mulSingle_mul_permutationGL_swap_mul_transvectionUnit_mul, mul_assoc _⁻¹, hrel,
    inv_mul_cancel_left]
  simp [mul_assoc]

/-- Moving the transposition `permutationGL (Equiv.swap a b)` past `x_{ab}(c)` turns it into
`x_{ba}(c)`. -/
theorem permutationGL_swap_mul_transvectionUnit_eq_transvectionUnit_mul_permutationGL_swap
    {A : Type*} [Ring A] [Fintype n] {a b : n} (hab : a ≠ b) (c : A) :
    permutationGL (k := A) (Equiv.swap a b) * transvectionUnit hab c =
      transvectionUnit hab.symm c * permutationGL (k := A) (Equiv.swap a b) := by
  rw [← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hab c,
    mul_assoc, permutationGL_swap_mul_self, mul_one]

/-- Moving the transvection `xᵢⱼ(c)` past the permutation matrix of `σ` relabels its indices to
`(σ⁻¹ i, σ⁻¹ j)`. -/
theorem transvectionUnit_mul_permutationGL {A : Type*} [Ring A] [Fintype n]
    (σ : Equiv.Perm n) {i j : n} (hij : i ≠ j) (c : A) :
    transvectionUnit hij c * permutationGL (k := A) σ =
      permutationGL (k := A) σ * transvectionUnit (σ.symm.injective.ne hij) c := by
  rw [← permutationGL_inv_mul_transvectionUnit_mul_permutationGL σ hij c,
    ← mul_assoc, mul_inv_cancel_left]

/-- Moving the transvection `xᵢⱼ(c)` past the inverse permutation matrix `permutationGL σ⁻¹`
relabels its indices to `(σ i, σ j)`. -/
theorem transvectionUnit_mul_permutationGL_inv {A : Type*} [Ring A] [Fintype n]
    (σ : Equiv.Perm n) {i j : n} (hij : i ≠ j) (c : A) :
    transvectionUnit hij c * permutationGL (k := A) σ⁻¹ =
      permutationGL (k := A) σ⁻¹ * transvectionUnit (σ.injective.ne hij) c := by
  simpa only [Equiv.Perm.inv_def, Equiv.symm_symm] using
    transvectionUnit_mul_permutationGL (A := A) σ⁻¹ hij c

end Permutation

end TauCeti

namespace RingHom

open TauCeti

variable {A B n : Type*} [Ring A] [Ring B] [Fintype n] [DecidableEq n]

/-- Applying a ring homomorphism entrywise to a transvection applies it to the coefficient.
This holds for noncommutative rings as well. -/
@[simp]
theorem unitsMap_mapMatrix_transvectionUnit (f : A →+* B) {i j : n} (hij : i ≠ j) (a : A) :
    Units.map (f.mapMatrix (m := n) : Matrix n n A →* Matrix n n B)
      (transvectionUnit hij a) = transvectionUnit hij (f a) := by
  ext r s
  simp [Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp_all

end RingHom
