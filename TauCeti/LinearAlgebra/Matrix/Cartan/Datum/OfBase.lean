/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.FiniteType.OfBase

/-!
# The Cartan datum of a root datum with a base

Let `P` be a root datum on lattices `X` and `Y`, with a base `b`, and let `d` be a
symmetrizer of `P` (`RootPairing.IsSymmetrizer`): positive integers `dᵢ`, one for each root, with
`dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`. The simple roots and simple coroots of `b`, with the integers `dᵢ`
of the simple roots, form a Cartan datum on the same lattices, indexed by the simple roots.

The symmetrizer is part of the data, because the parameters `q^(dᵢ)` of a quantized enveloping
algebra depend on it. A finite root datum always has one: the root lengths of Mathlib's
canonical form `RootPairing.posRootForm`, by `RootPairing.RootPositiveForm.isSymmetrizer`.

If `P` is finite, the datum is of finite type. This is the converse of
`TauCeti.CartanDatum.IsFiniteType.toRootPairing`, which attaches a root datum with a base to a
Cartan datum of finite type. The roots need not span `X`, so the root datum of a reductive group
with a positive-dimensional centre is covered.

## Main definitions

* `RootPairing.Base.toCartanDatum`: the Cartan datum of a root datum with a base and a
  symmetrizer.

## Main results

* `RootPairing.Base.cartan_toCartanDatum`: its Cartan matrix is the transpose of the Cartan matrix
  of the base, since `RootPairing.Base.cartanMatrix` has entries `⟨αᵢ, αⱼ^∨⟩`.
* `RootPairing.Base.isFiniteType_toCartanDatum`: the datum of a finite root datum is of finite type.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1 and §2.2.
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base)
  {d : ι → ℕ} (hd : P.IsSymmetrizer d)

/-- **The Cartan datum of a root datum with a base**, on the same lattices: its simple roots and
coroots are those of the base, and its symmetrizer is the restriction of a given symmetrizer of the
root datum to the simple roots. -/
def toCartanDatum : CartanDatum b.support X Y where
  pairing := P.toLinearMap
  root i := P.root i
  coroot i := P.coroot i
  linearIndependent_root := b.linearIndepOn_root.linearIndependent
  linearIndependent_coroot := b.linearIndepOn_coroot.linearIndependent
  pairing_root_coroot_self i := P.root_coroot_two i
  pairing_root_coroot_nonpos {i j} hij := by
    rw [root_coroot_eq_pairing]
    exact b.pairing_le_zero_of_ne (Subtype.coe_ne_coe.2 hij.symm) j.property i.property
  symmetrizer i := d i
  symmetrizer_pos i := hd.pos i
  symmetrizer_mul_pairing i j := by
    simpa only [root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ, Algebra.algebraMap_self,
      RingHom.id_apply] using hd.mul_pairingIn i j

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
  rw [Matrix.transpose_apply, cartanMatrix_eq_pairing, CartanDatum.cartan_apply,
    toCartanDatum_pairing, toCartanDatum_root, toCartanDatum_coroot, root_coroot_eq_pairing]

/-- **The Cartan datum of a finite root datum with a base is of finite type.** -/
theorem isFiniteType_toCartanDatum [Finite ι] [DecidableEq b.support] :
    (b.toCartanDatum hd).IsFiniteType := by
  rw [CartanDatum.isFiniteType_iff_isFiniteType_cartan, cartan_toCartanDatum]
  exact b.isFiniteType_cartanMatrix.transpose

end RootPairing.Base
