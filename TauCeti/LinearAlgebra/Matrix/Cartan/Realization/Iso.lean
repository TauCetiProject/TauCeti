/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Hom

/-!
# Isomorphisms of Cartan realizations

An isomorphism between realizations of two matrices consists of a bijection between the sets of
nodes and a linear equivalence between the ambient spaces, matching the simple coroots and the
simple roots. It is the linear form of an isomorphism of based root data. The two matrices then
agree up to the numbering of the nodes.

`TauCeti.CartanRealization.Hom` compares realizations of one matrix and fixes every node. Here the
nodes may be permuted, so a symmetry of the Dynkin diagram can give a nontrivial automorphism of a
realization.

## Main definitions

* `TauCeti.CartanRealization.Iso`: isomorphisms of realizations, with
  `TauCeti.CartanRealization.Iso.refl`, `TauCeti.CartanRealization.Iso.symm` and
  `TauCeti.CartanRealization.Iso.trans`.
* `TauCeti.CartanRealization.Iso.ofHom`: a bijective morphism as an isomorphism.

## Main results

* `TauCeti.CartanRealization.Iso.matrix_apply`: isomorphic realizations have the same matrix up to
  the numbering of the nodes.
* `TauCeti.CartanRealization.Iso.submatrix_eq` and
  `TauCeti.CartanRealization.Iso.isFiniteCartan_iff`: over a field of characteristic zero, two
  integral matrices with isomorphic realizations agree up to the numbering of the nodes, and one is
  of finite type if and only if the other one is.
* `TauCeti.CartanRealization.Iso.ext_toLinearEquiv`: an isomorphism is determined by its linear
  equivalence.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.1.
-/

public section

namespace TauCeti.CartanRealization

variable {I J J' J'' K H H' H'' H''' : Type*} [Field K]
  [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H'] [AddCommGroup H''] [Module K H'']
  [AddCommGroup H'''] [Module K H''']

/-- An isomorphism of realizations of two matrices: a bijection of the nodes and a linear
equivalence of the ambient spaces that match the simple coroots and the simple roots. -/
@[ext]
structure Iso {A : Matrix I I K} {B : Matrix J J K} (R : CartanRealization A H)
    (S : CartanRealization B H') where
  /-- The bijection between the nodes. -/
  indexEquiv : I ≃ J
  /-- The linear equivalence between the ambient spaces. -/
  toLinearEquiv : H ≃ₗ[K] H'
  /-- Simple coroots go to simple coroots. -/
  map_coroot (i : I) : toLinearEquiv (R.coroot i) = S.coroot (indexEquiv i)
  /-- Simple roots pull back to simple roots. -/
  root_map (i : I) (h : H) : S.root (indexEquiv i) (toLinearEquiv h) = R.root i h

namespace Iso

variable {A : Matrix I I K} {B : Matrix J J K} {C : Matrix J' J' K}
  {R : CartanRealization A H} {S : CartanRealization B H'} {T : CartanRealization C H''}

attribute [simp] map_coroot root_map

/-- The identity isomorphism of a realization. -/
def refl (R : CartanRealization A H) : Iso R R where
  indexEquiv := .refl I
  toLinearEquiv := .refl K H
  map_coroot _ := rfl
  root_map _ _ := rfl

@[simp]
theorem refl_indexEquiv (R : CartanRealization A H) :
    (refl R).indexEquiv = .refl I := (rfl)

@[simp]
theorem refl_toLinearEquiv (R : CartanRealization A H) :
    (refl R).toLinearEquiv = .refl K H := (rfl)

/-- The inverse of an isomorphism of realizations. -/
def symm (e : Iso R S) : Iso S R where
  indexEquiv := e.indexEquiv.symm
  toLinearEquiv := e.toLinearEquiv.symm
  map_coroot j := by simp [LinearEquiv.symm_apply_eq]
  root_map j h := by simp [← e.root_map]

@[simp]
theorem symm_indexEquiv (e : Iso R S) :
    e.symm.indexEquiv = e.indexEquiv.symm := (rfl)

@[simp]
theorem symm_toLinearEquiv (e : Iso R S) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := (rfl)

/-- The inverse of an isomorphism of realizations sends simple coroots to simple coroots. -/
@[simp]
theorem symm_map_coroot (e : Iso R S) (j : J) :
    e.toLinearEquiv.symm (S.coroot j) = R.coroot (e.indexEquiv.symm j) :=
  e.symm.map_coroot j

/-- Simple roots pull back to simple roots along the inverse of an isomorphism of realizations. -/
@[simp]
theorem symm_root_map (e : Iso R S) (j : J) (h : H') :
    R.root (e.indexEquiv.symm j) (e.toLinearEquiv.symm h) = S.root j h :=
  e.symm.root_map j h

@[simp]
theorem refl_symm (R : CartanRealization A H) : (refl R).symm = refl R := by ext <;> simp

/-- The composition of two isomorphisms of realizations. -/
def trans (e : Iso R S) (g : Iso S T) : Iso R T where
  indexEquiv := e.indexEquiv.trans g.indexEquiv
  toLinearEquiv := e.toLinearEquiv.trans g.toLinearEquiv
  map_coroot i := by simp
  root_map i h := by simp

@[simp]
theorem trans_indexEquiv (e : Iso R S) (g : Iso S T) :
    (e.trans g).indexEquiv = e.indexEquiv.trans g.indexEquiv := (rfl)

@[simp]
theorem trans_toLinearEquiv (e : Iso R S) (g : Iso S T) :
    (e.trans g).toLinearEquiv = e.toLinearEquiv.trans g.toLinearEquiv := (rfl)

@[simp]
theorem trans_symm (e : Iso R S) (g : Iso S T) :
    (e.trans g).symm = g.symm.trans e.symm := by ext <;> simp

@[simp]
theorem symm_symm (e : Iso R S) : e.symm.symm = e := by ext <;> simp

@[simp]
theorem refl_trans (e : Iso R S) : (refl R).trans e = e := by ext <;> simp

@[simp]
theorem trans_refl (e : Iso R S) : e.trans (refl S) = e := by ext <;> simp

@[simp]
theorem self_trans_symm (e : Iso R S) : e.trans e.symm = refl R := by ext <;> simp

@[simp]
theorem symm_trans_self (e : Iso R S) : e.symm.trans e = refl S := by ext <;> simp

/-- Composition of isomorphisms of realizations is associative. -/
theorem trans_assoc {D : Matrix J'' J'' K} {U : CartanRealization D H'''} (e : Iso R S)
    (g : Iso S T) (k : Iso T U) : (e.trans g).trans k = e.trans (g.trans k) := by ext <;> simp

/-- A bijective morphism of realizations of one matrix, as an isomorphism fixing every node. -/
noncomputable def ofHom {S : CartanRealization A H'} (f : Hom R S)
    (hf : Function.Bijective f.toLinearMap) : Iso R S where
  indexEquiv := .refl I
  toLinearEquiv := .ofBijective f.toLinearMap hf
  map_coroot i := by simp
  root_map i h := by simp

@[simp]
theorem ofHom_indexEquiv {S : CartanRealization A H'} (f : Hom R S)
    (hf : Function.Bijective f.toLinearMap) :
    (ofHom f hf).indexEquiv = .refl I := (rfl)

@[simp]
theorem ofHom_toLinearEquiv {S : CartanRealization A H'} (f : Hom R S)
    (hf : Function.Bijective f.toLinearMap) :
    (ofHom f hf).toLinearEquiv = .ofBijective f.toLinearMap hf := (rfl)

/-- An isomorphism of realizations is determined by its linear equivalence. -/
theorem ext_toLinearEquiv {e g : Iso R S} (h : e.toLinearEquiv = g.toLinearEquiv) : e = g := by
  -- The simple roots are distinct, so they determine the bijection of the nodes.
  refine Iso.ext (Equiv.ext fun i ↦ S.root_linearIndependent.injective <| LinearMap.ext fun x ↦ ?_)
    h
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  rw [e.root_map, h, g.root_map]

-- This is not a `simp` lemma, because the head symbol of its left-hand side is the variable `B`.
/-- Isomorphic realizations have the same matrix, up to the numbering of the nodes. -/
theorem matrix_apply (e : Iso R S) (i j : I) : B (e.indexEquiv i) (e.indexEquiv j) = A i j := by
  rw [← S.root_coroot, ← e.map_coroot, e.root_map, R.root_coroot]

section Integral

variable [CharZero K] {A : Matrix I I ℤ} {B : Matrix J J ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {S : CartanRealization (B.map (Int.cast : ℤ → K)) H'}

/-- Isomorphic realizations of integral matrices over a field of characteristic zero have the same
integral matrix, up to the numbering of the nodes. -/
theorem submatrix_eq (e : Iso R S) : B.submatrix e.indexEquiv e.indexEquiv = A := by
  ext i j
  exact Int.cast_injective (α := K) (by simpa using e.matrix_apply i j)

/-- Of two integral matrices with isomorphic realizations over a field of characteristic zero, one
is a Cartan matrix of finite type if and only if the other one is. -/
theorem isFiniteCartan_iff [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : Iso R S) : A.IsFiniteCartan ↔ B.IsFiniteCartan := by
  rw [← e.submatrix_eq, Matrix.IsFiniteCartan.submatrix_equiv_iff]

end Integral

end Iso

end TauCeti.CartanRealization
