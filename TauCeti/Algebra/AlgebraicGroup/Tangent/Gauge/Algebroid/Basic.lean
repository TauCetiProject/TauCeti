/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# The isomonodromy algebroid of a connection

Let `G = Spec H` be an affine group over `R`, let `D` be an `R`-derivation of a commutative
`R`-algebra `B` and let `D + A` be a connection on the trivial `G`-torsor over `B`, with
`A ∈ Lie(G)(B)`. An `R`-derivation `∂` of `B` that commutes with `D` deforms the connection in the
direction `∂A`. The deformation is **isomonodromic**, that is, infinitesimally trivial up to gauge,
when there is a tangent vector `X ∈ Lie(G)(B)` with

`∂A = ∇_ad X = X′ + [A, X]`,

which says that the operators `∂ + X` and `D + A` commute. This file studies the pairs `(X, ∂)`.

They are the elements of the semidirect sum `Lie(G)(B) ⋊ Der_R(B)` that commute with `(A, D)`, so
they form a Lie subalgebra, `Derivation.isomonodromyAlgebroid D A`. Its bracket is

`⁅(X, ∂), (Y, ∂')⁆ = (⁅X, Y⁆ + ∂Y - ∂'X, ⁅∂, ∂'⁆)`.

The algebroid is a module over the constants `B^D = ker D`. Its elements differentiate the constants
through `∂`, and with the anchor `(X, ∂) ↦ ∂|_{B^D}` it is a Lie–Rinehart algebra over `B^D`. The
kernel of the projection `(X, ∂) ↦ ∂` to `Der_R(B)` consists of the horizontal sections of `∇_ad`,
the infinitesimal automorphisms of the connection. The kernel of the anchor also contains the pairs
in which `∂` is nonzero but kills the constants of `D`, for instance `(A, D)` if `D ≠ 0`.

If `B` consists of functions on `S × X`, with `D` a derivative along `X`, then `B^D` consists of the
functions on `S` and the algebroid is that of the infinitesimal isomonodromic deformations of the
family `D + A` of connections on `X` parametrized by `S`.

## Signs

The element `X` is a horizontal lift of `∂`. The infinitesimal gauge transformation `1 + ε x` moves
`A` by `-∇_ad x`, so the one that carries `A` to `A + ε ∂A` has the label `x = -X`. In terms of the
gauge labels `x = -X` and `y = -Y` the bracket has the label

`-⁅x, y⁆ + ∂y - ∂'x`

(`Derivation.neg_lie_left_mk_neg_mk_neg`): on constant labels it is minus the bracket of `Lie(G)`.

## Main definitions

* `Derivation.isomonodromyAlgebroid D A`: the Lie algebra of pairs `(X, ∂)` that commute with
  `(A, D)`, with its structure of a Lie–Rinehart algebra over `D.kerSubalgebra`.

## Main results

* `Derivation.mem_isomonodromyAlgebroid_iff`: `(X, ∂)` belongs to the algebroid exactly when `∂`
  commutes with `D` and `∂A = ∇_ad X`.
* `Derivation.mk_zero_mem_isomonodromyAlgebroid_iff`: the kernel of the projection to `Der_R(B)`.
* `Derivation.lie_semiDirectSum_tangentLieHom`, `Derivation.neg_lie_left_mk_neg_mk_neg`: the
  bracket, in terms of the labels `X`, `Y` and in terms of gauge labels.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.3, Lemmas
  4.3.1 and 4.3.2.
-/

public section

open TauCeti LieAlgebra

namespace Derivation

variable {R H B : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing B] [Algebra R B]
  (D : Derivation R B B) (A : Derivation R H (Bialgebra.CounitAlgebra R H B))

/-- **The isomonodromy algebroid** of the connection `D + A`: the pairs `(X, ∂)` of a tangent vector
`X ∈ Lie(G)(B)` and a derivation `∂` of `B` that commute with `(A, D)` in the semidirect sum
`Lie(G)(B) ⋊ Der_R(B)`. See `Derivation.mem_isomonodromyAlgebroid_iff` for the explicit
conditions. -/
def isomonodromyAlgebroid :
    LieSubalgebra R (Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆
      Derivation R B B) where
  carrier := {z | ⁅z, (⟨A, D⟩ : _ ⋊⁅tangentLieHom R H B⁆ _)⁆ = 0}
  add_mem' {z w} hz hw := by rw [Set.mem_ofPred_eq] at *; rw [add_lie, hz, hw, add_zero]
  zero_mem' := zero_lie _
  smul_mem' r z hz := by rw [Set.mem_ofPred_eq] at *; rw [smul_lie, hz, smul_zero]
  lie_mem' {z w} hz hw :=
    (lie_lie z w _).trans <| by
      rw [Set.mem_ofPred_eq.mp hz, Set.mem_ofPred_eq.mp hw, lie_zero, lie_zero, sub_zero]

variable {D A}

/-- The isomonodromy algebroid of `D + A` is the centralizer of `(A, D)` in the semidirect sum. -/
theorem mem_isomonodromyAlgebroid_iff_lie_eq_zero
    {z : Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆ Derivation R B B} :
    z ∈ isomonodromyAlgebroid D A ↔ ⁅z, (⟨A, D⟩ : _ ⋊⁅tangentLieHom R H B⁆ _)⁆ = 0 :=
  Iff.rfl

/-- A pair `(X, ∂)` belongs to the isomonodromy algebroid of `D + A` exactly when `∂` commutes with
`D` and `∂A = ∇_ad X`. -/
theorem mem_isomonodromyAlgebroid_iff
    {z : Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆ Derivation R B B} :
    z ∈ isomonodromyAlgebroid D A ↔
      ⁅z.right, D⁆ = 0 ∧ z.right.tangentDeriv A = D.adConnection A z.left := by
  rw [mem_isomonodromyAlgebroid_iff_lie_eq_zero, SemiDirectSum.lie_eq_mk,
    SemiDirectSum.zero_eq_mk, SemiDirectSum.mk.injEq, and_comm, adConnection_apply,
    ← lie_skew, ← sub_eq_zero (b := _ + _)]
  simp only [tangentLieHom_apply, tangentLieDerivation_apply]
  refine and_congr_right fun _ ↦ Eq.congr_left ?_
  rw [← lie_skew A]
  abel

/-- **The kernel of the projection `(X, ∂) ↦ ∂`** to the derivations of `B`: `(X, 0)` belongs to the
algebroid exactly when `X` is a horizontal section of the adjoint connection, an infinitesimal
automorphism of `D + A`. -/
theorem mk_zero_mem_isomonodromyAlgebroid_iff
    {x : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    (⟨x, 0⟩ : _ ⋊⁅tangentLieHom R H B⁆ _) ∈ isomonodromyAlgebroid D A ↔
      x ∈ LinearMap.ker (D.adConnection A) := by
  simp [mem_isomonodromyAlgebroid_iff, eq_comm]

/-- **The bracket of pairs**: `⁅(X, ∂), (Y, ∂')⁆ = (⁅X, Y⁆ + ∂Y - ∂'X, ⁅∂, ∂'⁆)`. -/
theorem lie_semiDirectSum_tangentLieHom
    (z w : Derivation R H (Bialgebra.CounitAlgebra R H B) ⋊⁅tangentLieHom R H B⁆
      Derivation R B B) :
    ⁅z, w⁆ = ⟨⁅z.left, w.left⁆ + z.right.tangentDeriv w.left - w.right.tangentDeriv z.left,
      ⁅z.right, w.right⁆⟩ := by
  simp

/-- **The bracket in terms of gauge labels.** The gauge transformation `1 + ε x` that carries `A` to
`A + ε ∂A` has the label `x = -X`. With `x = -X` and `y = -Y`, the bracket of the pairs `(X, ∂)` and
`(Y, ∂')` has the gauge label `-⁅x, y⁆ + ∂y - ∂'x`. -/
theorem neg_lie_left_mk_neg_mk_neg (x y : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (d d' : Derivation R B B) :
    -⁅(⟨-x, d⟩ : _ ⋊⁅tangentLieHom R H B⁆ _), (⟨-y, d'⟩ : _ ⋊⁅tangentLieHom R H B⁆ _)⁆.left =
      -⁅x, y⁆ + d.tangentDeriv y - d'.tangentDeriv x := by
  simp only [lie_semiDirectSum_tangentLieHom, lie_neg, neg_lie, map_neg, neg_neg]
  abel

/-! ### The Lie–Rinehart structure over the constants -/

section LieRinehart

/-- The derivation `∂` of a pair in the isomonodromy algebroid preserves the constants of `D`. -/
theorem right_apply_mem_kerSubalgebra (z : isomonodromyAlgebroid D A) {c : B}
    (hc : c ∈ D.kerSubalgebra) : z.val.right c ∈ D.kerSubalgebra := by
  have h := DFunLike.congr_fun (mem_isomonodromyAlgebroid_iff.mp z.prop).1 c
  rw [mem_kerSubalgebra] at hc ⊢
  rwa [commutator_apply, hc, map_zero, zero_sub, zero_apply, neg_eq_zero] at h

/-- A constant `c` of `D` acts on a pair `(X, ∂)` of the isomonodromy algebroid by
`(c • X, c • ∂)`. -/
noncomputable instance : SMul D.kerSubalgebra (isomonodromyAlgebroid D A) where
  smul c z := ⟨⟨c.val • z.val.left, c.val • z.val.right⟩, by
    obtain ⟨hz, hA⟩ := mem_isomonodromyAlgebroid_iff.mp z.prop
    have hc : D c.val = 0 := mem_kerSubalgebra.mp c.prop
    refine mem_isomonodromyAlgebroid_iff.mpr ⟨?_, ?_⟩
    · ext b
      have h := DFunLike.congr_fun hz b
      rw [commutator_apply, zero_apply, sub_eq_zero] at h
      simp [commutator_apply, hc, h]
    · rw [smul_tangentDeriv, hA, adConnection_smul, hc, zero_smul, zero_add]⟩

@[simp]
theorem kerSubalgebra_smul_left (c : D.kerSubalgebra) (z : isomonodromyAlgebroid D A) :
    (c • z).val.left = c.val • z.val.left :=
  (rfl)

@[simp]
theorem kerSubalgebra_smul_right (c : D.kerSubalgebra) (z : isomonodromyAlgebroid D A) :
    (c • z).val.right = c.val • z.val.right :=
  (rfl)

/-- The isomonodromy algebroid is a module over the constants of `D`. -/
noncomputable instance : Module D.kerSubalgebra (isomonodromyAlgebroid D A) :=
  Function.Injective.module D.kerSubalgebra
    ((SemiDirectSum.toProdl (tangentLieHom R H B)).toLinearMap ∘ₗ
      (isomonodromyAlgebroid D A).toSubmodule.subtype).toAddMonoidHom
    ((SemiDirectSum.toProdl _).injective.comp Subtype.val_injective) fun _ _ ↦ rfl

/-- A pair `(X, ∂)` of the isomonodromy algebroid acts on the constants of `D` by `∂`. -/
instance : Bracket (isomonodromyAlgebroid D A) D.kerSubalgebra where
  bracket z c := ⟨z.val.right c, right_apply_mem_kerSubalgebra z c.prop⟩

@[simp]
theorem coe_lie_kerSubalgebra (z : isomonodromyAlgebroid D A) (c : D.kerSubalgebra) :
    (⁅z, c⁆ : D.kerSubalgebra).val = z.val.right c :=
  (rfl)

/-- The constants of `D` are a module over the isomonodromy algebroid, as a Lie ring. -/
instance : LieRingModule (isomonodromyAlgebroid D A) D.kerSubalgebra where
  add_lie z w c := Subtype.ext <| by simp
  lie_add z c c' := Subtype.ext <| by simp
  leibniz_lie z w c := Subtype.ext <| by simp [commutator_apply]

instance : LieRinehartRing D.kerSubalgebra (isomonodromyAlgebroid D A) where
  lie_smul_eq_mul' c z a := Subtype.ext <| by simp
  leibniz_mul_right' z a b := Subtype.ext <| by
    simp [mul_comm]
  leibniz_smul_right' z w a := by
    refine Subtype.ext (SemiDirectSum.ext ?_ ?_)
    · simp only [LieSubalgebra.coe_bracket, AddMemClass.coe_add, kerSubalgebra_smul_left,
        kerSubalgebra_smul_right, lie_semiDirectSum_tangentLieHom, SemiDirectSum.add_eq_mk,
        coe_lie_kerSubalgebra, lie_smul, tangentDeriv_smul, smul_tangentDeriv, smul_sub, smul_add]
      abel
    · simp [LieRinehartRing.leibniz_smul_right]

/-- **The isomonodromy algebroid is a Lie–Rinehart algebra** over the constants of `D`. -/
instance : LieRinehartAlgebra R D.kerSubalgebra (isomonodromyAlgebroid D A) where
  smul_assoc r c z := Subtype.ext (SemiDirectSum.ext (smul_assoc r c.val z.val.left)
    (smul_assoc r c.val z.val.right))
  smul_lie r z c := Subtype.ext <| by simp
  lie_smul r z c := Subtype.ext <| by simp

end LieRinehart

end Derivation
