/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import TauCeti.LinearAlgebra.CoordTensor.Basic

/-!
# Padding coordinate tensors with sites of dimension one

A coordinate tensor whose parties are the points of a finite set `S` of sites is a tensor with its
legs grouped at the sites of `S`. For `S ⊆ S'`, `TauCeti.CoordTensor.pad h T` is the same tensor
read on the larger set `S'`: the sites of `S' \ S` get dimension `1`, and the coordinates are
those of `T`. Functions of tensors with legs placed at sites, such as the prices of
`TauCeti.IsFlexiblePrice`, are families of functions on the tensors on the finite sets of sites
that are unchanged by padding.

## Main definitions

* `TauCeti.CoordTensor.pad`: padding a tensor on `S` to a tensor on `S' ⊇ S`.
* `TauCeti.CoordTensor.padEquiv`: the index tuples of the padded tensor are those of the
  original one.

## Main results

* `TauCeti.CoordTensor.coeff_pad`: the coordinates of `pad h T` are those of `T`, read through
  `padEquiv`.
* `TauCeti.CoordTensor.coeff_pad_eq_zero_iff`: padding does not change whether a tensor is zero.
* `TauCeti.CoordTensor.pad_one`, `TauCeti.CoordTensor.pad_mul`: padding preserves the unit tensor
  and Kronecker products.
* `TauCeti.CoordTensor.pad_refl`, `TauCeti.CoordTensor.pad_pad`: padding to the same set does
  nothing, and padding twice is padding once.
-/

public section

namespace TauCeti.CoordTensor

variable {F X : Type*} [DecidableEq X]

/-- Padding a tensor on the finite set `S` of sites to the larger set `S'`: the sites of
`S' \ S` get dimension `1`, and the coordinates are those of `T`. -/
def pad {S S' : Finset X} (h : S ⊆ S') (T : CoordTensor F S) : CoordTensor F S' where
  dim s := if hs : (s : X) ∈ S then T.dim ⟨s, hs⟩ else 1
  coeff x := T.coeff fun s => Fin.cast (by simp [s.property]) (x ⟨s, h s.property⟩)

variable {S S' : Finset X} (h : S ⊆ S') (T : CoordTensor F S)

/-- At a site of `S`, the padded tensor has the dimension of `T`. -/
@[simp]
theorem dim_pad_of_mem {s : S'} (hs : (s : X) ∈ S) : (pad h T).dim s = T.dim ⟨s, hs⟩ := by
  simp [pad, hs]

/-- At a site outside `S`, the padded tensor has dimension `1`. -/
@[simp]
theorem dim_pad_of_notMem {s : S'} (hs : (s : X) ∉ S) : (pad h T).dim s = 1 := by
  simp [pad, hs]

/-- The index tuples of `pad h T` are those of `T`: the index at a site of `S` is read through
`Fin.cast`, and the index at a site outside `S` lies in `Fin 1`. -/
def padEquiv : (∀ s, Fin ((pad h T).dim s)) ≃ ∀ s, Fin (T.dim s) where
  toFun x s := Fin.cast (by simp [pad, s.property]) (x ⟨s, h s.property⟩)
  invFun y s :=
    if hs : (s : X) ∈ S then Fin.cast (by simp [pad, hs]) (y ⟨s, hs⟩)
    else ⟨0, by simp [pad, hs]⟩
  left_inv x := by
    funext s
    by_cases hs : (s : X) ∈ S
    · simp [hs]
    · refine Fin.ext ?_
      have := (x s).isLt
      simp only [pad, hs, dite_false, Nat.lt_one_iff] at this
      simp [hs, this]
  right_inv y := by
    funext s
    simp [s.property]

/-- `padEquiv` reads the index of a site of `S` through `Fin.cast`. -/
@[simp]
theorem padEquiv_apply (x : ∀ s, Fin ((pad h T).dim s)) (s : S) :
    padEquiv h T x s = Fin.cast (dim_pad_of_mem h T s.property) (x ⟨s, h s.property⟩) :=
  (rfl)

/-- At a site of `S`, the inverse of `padEquiv` reads the index of `T` through `Fin.cast`. -/
@[simp]
theorem padEquiv_symm_apply_of_mem (y : ∀ s, Fin (T.dim s)) {s : S'} (hs : (s : X) ∈ S) :
    (padEquiv h T).symm y s = Fin.cast (dim_pad_of_mem h T hs).symm (y ⟨s, hs⟩) := by
  simp [padEquiv, hs]

/-- At a site outside `S`, the inverse of `padEquiv` has the only index `0`. -/
@[simp]
theorem padEquiv_symm_apply_of_notMem (y : ∀ s, Fin (T.dim s)) {s : S'} (hs : (s : X) ∉ S) :
    (padEquiv h T).symm y s = Fin.cast (dim_pad_of_notMem h T hs).symm 0 := by
  simp [padEquiv, hs, Fin.ext_iff]

/-- The coordinates of the padded tensor are those of `T`, read through `padEquiv`. -/
@[simp]
theorem coeff_pad (x : ∀ s, Fin ((pad h T).dim s)) :
    (pad h T).coeff x = T.coeff (padEquiv h T x) :=
  (rfl)

/-- Padding does not change whether a tensor is zero. -/
@[simp]
theorem coeff_pad_eq_zero_iff [Zero F] : (pad h T).coeff = 0 ↔ T.coeff = 0 := by
  simp only [funext_iff, Pi.zero_apply, coeff_pad]
  exact ⟨fun hx y => by simpa using hx ((padEquiv h T).symm y), fun hy x => hy _⟩

/-- Padding the unit tensor gives the unit tensor. -/
@[simp]
theorem pad_one [One F] : pad h (1 : CoordTensor F S) = 1 := by
  refine CoordTensor.ext (funext fun s => ?_) fun x => by simp
  by_cases hs : (s : X) ∈ S <;> simp [hs]

/-- Padding is multiplicative for the Kronecker product. -/
@[simp]
theorem pad_mul [Mul F] (T U : CoordTensor F S) : pad h (T * U) = pad h T * pad h U := by
  refine CoordTensor.ext (funext fun s => ?_) fun x => ?_
  · by_cases hs : (s : X) ∈ S <;> simp [hs]
  · simp only [coeff_pad, coeff_mul]
    congr 2 <;> funext s <;> ext <;> simp

/-- Padding to the same set does nothing. -/
@[simp]
theorem pad_refl : pad (Finset.Subset.refl S) T = T := by
  refine CoordTensor.ext (funext fun s => ?_) fun x => ?_
  · simp [pad, s.property]
  · rw [coeff_pad]
    exact congrArg T.coeff (funext fun s => Fin.ext (by simp [padEquiv]))

/-- Padding twice is padding once. -/
@[simp]
theorem pad_pad {S'' : Finset X} (h' : S' ⊆ S'') :
    pad h' (pad h T) = pad (h.trans h') T := by
  refine CoordTensor.ext (funext fun s => ?_) fun x => ?_
  · by_cases hs : (s : X) ∈ S
    · simp [pad, hs, h hs]
    · by_cases hs' : (s : X) ∈ S' <;> simp [pad, hs, hs']
  · rw [coeff_pad, coeff_pad, coeff_pad]
    exact congrArg T.coeff (funext fun s => Fin.ext (by simp [padEquiv]))

end TauCeti.CoordTensor
