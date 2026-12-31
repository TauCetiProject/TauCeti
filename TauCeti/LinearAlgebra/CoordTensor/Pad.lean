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
* `TauCeti.CoordTensor.padSubtypeEquiv`: on the sites satisfying a predicate, the index tuples of
  the padded tensor are those of the original one on the sites satisfying a matching predicate.
* `TauCeti.CoordTensor.padEquiv`: the index tuples of the padded tensor are those of the
  original one.

## Main results

* `TauCeti.CoordTensor.coeff_pad`: the coordinates of `pad h T` are those of `T`, read through
  `padEquiv`.
* `TauCeti.CoordTensor.coeff_pad_eq_zero_iff`: padding does not change whether a tensor is zero.
* `TauCeti.CoordTensor.pad_mk_comp_padEquiv_symm`: every family of coordinates in the format of a
  padded tensor is the padding of a tensor.
* `TauCeti.CoordTensor.pad_one`, `TauCeti.CoordTensor.pad_mul`,
  `TauCeti.CoordTensor.pad_npowRec`: padding preserves the unit tensor, Kronecker products and
  Kronecker powers.
* `TauCeti.CoordTensor.restrictLE.pad`: padding preserves restriction.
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

/-- For predicates `P` on `S` and `P'` on `S'` that agree on `S`, the index tuples of `pad h T` on
the sites satisfying `P'` are those of `T` on the sites satisfying `P`: the index at a site of `S`
is read through `Fin.cast`, and the index at a site outside `S` lies in `Fin 1`. -/
def padSubtypeEquiv (P : S → Prop) (P' : S' → Prop) (hP : ∀ s, P s ↔ P' ⟨s, h s.property⟩) :
    (∀ s : Subtype P', Fin ((pad h T).dim s)) ≃ ∀ s : Subtype P, Fin (T.dim s) where
  toFun x s := Fin.cast (by simp [pad, s.val.property])
    (x ⟨⟨s.val, h s.val.property⟩, (hP s.val).1 s.property⟩)
  invFun y s :=
    if hs : (s.val : X) ∈ S then Fin.cast (by simp [pad, hs]) (y ⟨⟨s.val, hs⟩, (hP _).2 s.property⟩)
    else ⟨0, by simp [pad, hs]⟩
  left_inv x := by
    funext s
    by_cases hs : (s.val : X) ∈ S
    · simp [hs]
    · refine Fin.ext ?_
      have := (x s).isLt
      simp only [pad, hs, dite_false, Nat.lt_one_iff] at this
      simp [hs, this]
  right_inv y := by
    funext s
    simp [s.val.property]

variable {P : S → Prop} {P' : S' → Prop} (hP : ∀ s, P s ↔ P' ⟨s, h s.property⟩)

/-- `padSubtypeEquiv` reads the index of a site of `S` through `Fin.cast`. -/
@[simp]
theorem padSubtypeEquiv_apply (x : ∀ s : Subtype P', Fin ((pad h T).dim s)) (s : Subtype P) :
    padSubtypeEquiv h T P P' hP x s = Fin.cast (dim_pad_of_mem h T s.val.property)
      (x ⟨⟨s.val, h s.val.property⟩, (hP s.val).1 s.property⟩) :=
  (rfl)

/-- At a site of `S`, the inverse of `padSubtypeEquiv` reads the index of `T` through
`Fin.cast`. -/
@[simp]
theorem padSubtypeEquiv_symm_apply_of_mem (y : ∀ s : Subtype P, Fin (T.dim s)) {s : Subtype P'}
    (hs : (s.val : X) ∈ S) :
    (padSubtypeEquiv h T P P' hP).symm y s =
      Fin.cast (dim_pad_of_mem h T hs).symm (y ⟨⟨s.val, hs⟩, (hP _).2 s.property⟩) := by
  simp [padSubtypeEquiv, hs]

/-- At a site outside `S`, the inverse of `padSubtypeEquiv` has the only index `0`. -/
@[simp]
theorem padSubtypeEquiv_symm_apply_of_notMem (y : ∀ s : Subtype P, Fin (T.dim s))
    {s : Subtype P'} (hs : (s.val : X) ∉ S) :
    (padSubtypeEquiv h T P P' hP).symm y s = Fin.cast (dim_pad_of_notMem h T hs).symm 0 := by
  simp [padSubtypeEquiv, hs, Fin.ext_iff]

/-- The index tuples of `pad h T` are those of `T`: `padSubtypeEquiv` for the predicates that hold
at all sites. -/
def padEquiv : (∀ s, Fin ((pad h T).dim s)) ≃ ∀ s, Fin (T.dim s) where
  toFun x s :=
    padSubtypeEquiv h T (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) (fun s => x s)
      ⟨s, trivial⟩
  invFun y s :=
    (padSubtypeEquiv h T (fun _ => True) (fun _ => True) fun _ => Iff.rfl).symm (fun s => y s)
      ⟨s, trivial⟩
  left_inv x := funext fun s => congrFun
    ((padSubtypeEquiv h T (fun _ => True) (fun _ => True) fun _ => Iff.rfl).symm_apply_apply
      fun s => x s) ⟨s, trivial⟩
  right_inv y := funext fun s => congrFun
    ((padSubtypeEquiv h T (fun _ => True) (fun _ => True) fun _ => Iff.rfl).apply_symm_apply
      fun s => y s) ⟨s, trivial⟩

/-- `padEquiv` reads the index of a site of `S` through `Fin.cast`. -/
@[simp]
theorem padEquiv_apply (x : ∀ s, Fin ((pad h T).dim s)) (s : S) :
    padEquiv h T x s = Fin.cast (dim_pad_of_mem h T s.property) (x ⟨s, h s.property⟩) := by
  simp [padEquiv]

/-- At a site of `S`, the inverse of `padEquiv` reads the index of `T` through `Fin.cast`. -/
@[simp]
theorem padEquiv_symm_apply_of_mem (y : ∀ s, Fin (T.dim s)) {s : S'} (hs : (s : X) ∈ S) :
    (padEquiv h T).symm y s = Fin.cast (dim_pad_of_mem h T hs).symm (y ⟨s, hs⟩) := by
  simp [padEquiv, hs]

/-- At a site outside `S`, the inverse of `padEquiv` has the only index `0`. -/
@[simp]
theorem padEquiv_symm_apply_of_notMem (y : ∀ s, Fin (T.dim s)) {s : S'} (hs : (s : X) ∉ S) :
    (padEquiv h T).symm y s = Fin.cast (dim_pad_of_notMem h T hs).symm 0 := by
  simp [padEquiv, hs]

/-- The coordinates of the padded tensor are those of `T`, read through `padEquiv`. -/
@[simp]
theorem coeff_pad (x : ∀ s, Fin ((pad h T).dim s)) :
    (pad h T).coeff x = T.coeff (padEquiv h T x) :=
  -- By the definition of `pad`, the left side is `T.coeff` at the tuple given by `padEquiv_apply`.
  congrArg T.coeff (funext fun s => (padEquiv_apply h T x s).symm)

/-- Padding does not change whether a tensor is zero. -/
@[simp]
theorem coeff_pad_eq_zero_iff [Zero F] : (pad h T).coeff = 0 ↔ T.coeff = 0 := by
  simp only [funext_iff, Pi.zero_apply, coeff_pad]
  exact ⟨fun hx y => by simpa using hx ((padEquiv h T).symm y), fun hy x => hy _⟩

/-- **Every tensor in the format of a padded tensor is itself padded.** A family `f` of
coordinates in the format of `pad h T`, read on the index tuples of `T` through `padEquiv`, is a
tensor on `S` whose padding is `f`. -/
theorem pad_mk_comp_padEquiv_symm (f : (∀ s, Fin ((pad h T).dim s)) → F) :
    pad h ⟨T.dim, f ∘ (padEquiv h T).symm⟩ = ⟨(pad h T).dim, f⟩ := by
  -- By the definition of `pad`, the format of a padded tensor depends only on that of the tensor.
  have hdim : (pad h ⟨T.dim, f ∘ (padEquiv h T).symm⟩).dim = (pad h T).dim := rfl
  refine CoordTensor.ext hdim fun x => ?_
  rw [coeff_pad]
  refine congrArg f ((Equiv.symm_apply_eq _).2 (funext fun s => ?_))
  rw [padEquiv_apply, padEquiv_apply, Fin.cast_cast]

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

/-- Padding is compatible with Kronecker powers. -/
@[simp]
theorem pad_npowRec [One F] [Mul F] (T : CoordTensor F S) (k : ℕ) :
    pad h (npowRec k T) = npowRec k (pad h T) := by
  induction k with
  | zero => rw [npowRec.eq_1, npowRec.eq_1, pad_one]
  | succ k ih => rw [npowRec.eq_2, npowRec.eq_2, pad_mul, ih]

/-- The index tuples of the Kronecker power `npowRec k (pad h T)` are those of `npowRec k T`:
padding only adds sites of dimension `1`, and taking powers commutes with it
(`TauCeti.CoordTensor.pad_npowRec`). -/
def npowRecPadEquiv [One F] [Mul F] (k : ℕ) :
    (∀ s, Fin ((npowRec k (pad h T)).dim s)) ≃ ∀ s, Fin ((npowRec k T).dim s) :=
  (Equiv.piCongrRight fun s =>
      finCongr (congrFun (congrArg CoordTensor.dim (pad_npowRec h T k)) s).symm).trans
    (padEquiv h (npowRec k T))

/-- `npowRecPadEquiv` reads the index of a site of `S` through `Fin.cast`. -/
@[simp]
theorem npowRecPadEquiv_apply [One F] [Mul F] (k : ℕ)
    (x : ∀ s, Fin ((npowRec k (pad h T)).dim s)) (s : S) :
    npowRecPadEquiv h T k x s =
      Fin.cast (by rw [← pad_npowRec, dim_pad_of_mem h _ s.property]) (x ⟨s, h s.property⟩) := by
  simp [npowRecPadEquiv]

/-- The inverse of `TauCeti.CoordTensor.npowRecPadEquiv` is the inverse of `padEquiv`, read
through the identification of the formats of `npowRec k (pad h T)` and `pad h (npowRec k T)`. -/
@[simp]
theorem npowRecPadEquiv_symm_apply [One F] [Mul F] (k : ℕ)
    (y : ∀ s, Fin ((npowRec k T).dim s)) (s : S') :
    (npowRecPadEquiv h T k).symm y s =
      Fin.cast (congrFun (congrArg CoordTensor.dim (pad_npowRec h T k)) s)
        ((padEquiv h (npowRec k T)).symm y s) := by
  simp [npowRecPadEquiv]

/-- The coordinates of the Kronecker power of a padded tensor are those of the power of the
tensor, read through `TauCeti.CoordTensor.npowRecPadEquiv`. -/
@[simp]
theorem coeff_npowRec_pad [One F] [Mul F] (k : ℕ)
    (x : ∀ s, Fin ((npowRec k (pad h T)).dim s)) :
    (npowRec k (pad h T)).coeff x = (npowRec k T).coeff (npowRecPadEquiv h T k x) := by
  rw [coeff_eq_of_eq (pad_npowRec h T k).symm x, coeff_pad]
  exact congrArg _ (funext fun s => by rw [padEquiv_apply, npowRecPadEquiv_apply, Fin.cast_cast])

/-- **Every tensor in the format of a Kronecker power of a padded tensor is itself padded.** A
family `f` of coordinates in the format of `npowRec k (pad h T)`, read on the index tuples of
`npowRec k T` through `npowRecPadEquiv`, is a tensor on `S` whose padding is `f`. -/
theorem pad_mk_comp_npowRecPadEquiv_symm [One F] [Mul F] (k : ℕ)
    (f : (∀ s, Fin ((npowRec k (pad h T)).dim s)) → F) :
    pad h ⟨(npowRec k T).dim, f ∘ (npowRecPadEquiv h T k).symm⟩ =
      ⟨(npowRec k (pad h T)).dim, f⟩ := by
  -- Read `f` in the format of `pad h (npowRec k T)`.
  have hdim := congrArg CoordTensor.dim (pad_npowRec h T k)
  have hf : f ∘ (npowRecPadEquiv h T k).symm =
      (fun x => f fun s => Fin.cast (congrFun hdim s) (x s)) ∘ (padEquiv h (npowRec k T)).symm :=
    funext fun y => congrArg f (funext fun s => npowRecPadEquiv_symm_apply h T k y s)
  rw [hf, pad_mk_comp_padEquiv_symm]
  exact CoordTensor.ext hdim fun _ => rfl

/-- Padding to the same set does nothing. -/
@[simp]
theorem pad_refl : pad (Finset.Subset.refl S) T = T := by
  refine CoordTensor.ext (funext fun s => ?_) fun x => ?_
  · simp [pad, s.property]
  · rw [coeff_pad]
    exact congrArg T.coeff (funext fun s => Fin.ext (by simp))

/-- Padding twice is padding once. -/
@[simp]
theorem pad_pad {S'' : Finset X} (h' : S' ⊆ S'') :
    pad h' (pad h T) = pad (h.trans h') T := by
  refine CoordTensor.ext (funext fun s => ?_) fun x => ?_
  · by_cases hs : (s : X) ∈ S
    · simp [pad, hs, h hs]
    · by_cases hs' : (s : X) ∈ S' <;> simp [pad, hs, hs']
  · rw [coeff_pad, coeff_pad, coeff_pad]
    exact congrArg T.coeff (funext fun s => Fin.ext (by simp))

/-- **Padding preserves restriction.** If `U` is a restriction of `T` on `S`, then `pad h U` is a
restriction of `pad h T` on `S' ⊇ S`: the matrices are those of the restriction at the sites of
`S`, and the `1 × 1` identity at the sites of `S' \ S`. -/
theorem restrictLE.pad [CommSemiring F] {U : CoordTensor F S} (hUT : U.restrictLE T) :
    (pad h U).restrictLE (pad h T) := by
  obtain ⟨A, hA⟩ := restrictLE_iff.1 hUT
  let B : ∀ s : S', Matrix (Fin ((CoordTensor.pad h U).dim s))
      (Fin ((CoordTensor.pad h T).dim s)) F := fun s i j =>
    if hs : (s : X) ∈ S then
      A ⟨s, hs⟩ (Fin.cast (dim_pad_of_mem h U hs) i) (Fin.cast (dim_pad_of_mem h T hs) j)
    else 1
  refine restrictLE_iff.2 ⟨B, funext fun x => ?_⟩
  rw [coeff_pad, hA, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Fintype.sum_equiv (padEquiv h T).symm _ _ fun y => ?_
  rw [coeff_pad, Equiv.apply_symm_apply, Matrix.kroneckerPi_apply, Matrix.kroneckerPi_apply]
  congr 1
  -- The product over `S'` is the product over `S`: the factors at the sites of `S' \ S` are `1`.
  refine Fintype.prod_of_injective (fun s : S => (⟨s, h s.property⟩ : S'))
    (fun s t hst => Subtype.ext (congrArg Subtype.val hst :)) _ _ (fun s hs => ?_) fun s => ?_
  · have hs' : (s : X) ∉ S := fun hS => hs ⟨⟨s, hS⟩, rfl⟩
    simp [B, hs']
  · simp [B, padEquiv_symm_apply_of_mem h T y (s := ⟨s, h s.property⟩) s.property]

end TauCeti.CoordTensor
