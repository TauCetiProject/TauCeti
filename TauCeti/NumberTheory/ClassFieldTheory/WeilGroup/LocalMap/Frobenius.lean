/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.WeilGroup.Topology
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.LocalMap.FunctionField

/-!
# Frobenius and inertia elements at a place in the Weil group of a function field

Let `F` be a function field over a finite field `k`, let `E/F` be a normal extension, usually an
algebraic closure, and let `P` be a place of `F` with finite residue field. An embedding `j` of `E`
into an algebraic closure of the completion `F_P`, that is, a place of `E` above `P`, gives the
local Weil map `W_{F_P} → W_F`. Its image is the Weil group of the place `j`.

Let `m` be an integer. An element `u` of `W_F` has local degree `m` at `P` if, for some `j`, it is
the image of an element of `W_{F_P}` that acts on the residue field as the `m`-th power of the
geometric Frobenius. In Lean degrees are written multiplicatively, as elements of
`Multiplicative ℤ`, so this is `TauCeti.WeilGroup.HasLocalDegree P u (.ofAdd m)`. In particular:

* `HasLocalDegree P u (.ofAdd 1)` says that `u` is a *geometric Frobenius element at `P`*, usually
  written `Frob_P`;
* `HasLocalDegree P u 1` says that `u` is an *inertia element at `P`*, because the element `1` of
  `Multiplicative ℤ` is the integer `0`.

The set of elements of a given local degree at `P` is stable under conjugation, because all `j` are
allowed. Conversely two elements of the same local degree at `P` are conjugate in `W_F` up to an
inertia element at `P`. So a homomorphism from `W_F` which is trivial on the inertia elements at `P`
has one well-defined conjugacy class of values at the geometric Frobenius elements at `P`. This is
`TauCeti.WeilGroup.HasLocalDegree.isConj_apply`.

## Main definitions

* `TauCeti.WeilGroup.HasLocalDegree P u n`: the element `u` has local degree `n` at `P`.

## Main results

* `TauCeti.WeilGroup.exists_hasLocalDegree`: elements of every local degree exist.
* `TauCeti.WeilGroup.hasLocalDegree_conj_iff`: invariance under conjugation.
* `TauCeti.WeilGroup.HasLocalDegree.exists_conj_eq_mul`: uniqueness up to conjugation and inertia.
* `TauCeti.WeilGroup.HasLocalDegree.degree_eq`: the degree is `deg P` times the local degree, as
  integers.
* `TauCeti.WeilGroup.HasLocalDegree.unique`: an element has at most one local degree at `P`.

The last two results assume that the algebraic closure of `k` in `E` is infinite, as it is for an
algebraic closure `E` of `F`. Otherwise the degree on `W_F` is not defined.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

open TauCeti.ClassFieldTheory
open scoped PlaceCompletionExtension

namespace TauCeti.WeilGroup

variable {k F E : Type*} [Field k] [Fintype k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [Normal F E] (P : Place k F) [Finite P.ResidueField]

/-- The element `u` of the Weil group of `F` **has local degree `n` at the place `P`** if it is the
image, under the local Weil map along some embedding of `E` in an algebraic closure of `F_P`, of an
element that acts on the residue field as the `n.toAdd`-th power of the geometric Frobenius. For
`n = .ofAdd 1` this says that `u` is a geometric Frobenius element at `P`, and for `n = 1`, which is
the integer `0` written multiplicatively, that it is an inertia element at `P`. The inverse accounts
for the arithmetic normalization of `weilDegree`. -/
def HasLocalDegree (u : WeilGroup k F E) (n : Multiplicative ℤ) : Prop :=
  ∃ (j : E →ₐ[F] AlgebraicClosure P.Completion) (w : ClassFieldTheory.WeilGroup P.Completion),
    weilDegree P.Completion w = n⁻¹ ∧ (equivWeilSubgroup k F E).symm (localWeilMap k j w) = u

variable {P}

/-- The definition of the local degree. -/
theorem hasLocalDegree_iff {u : WeilGroup k F E} {n : Multiplicative ℤ} :
    HasLocalDegree P u n ↔
      ∃ (j : E →ₐ[F] AlgebraicClosure P.Completion) (w : ClassFieldTheory.WeilGroup P.Completion),
        weilDegree P.Completion w = n⁻¹ ∧
          (equivWeilSubgroup k F E).symm (localWeilMap k j w) = u :=
  .rfl

/-- The local degree of the value of a local Weil map at `w` is the inverse of `weilDegree w`, which
is normalized by the arithmetic Frobenius. -/
theorem hasLocalDegree_localWeilMap (j : E →ₐ[F] AlgebraicClosure P.Completion)
    (w : ClassFieldTheory.WeilGroup P.Completion) :
    HasLocalDegree P ((equivWeilSubgroup k F E).symm (localWeilMap k j w))
      (weilDegree P.Completion w)⁻¹ :=
  ⟨j, w, (inv_inv _).symm, rfl⟩

variable (E P) in
/-- There are elements of every local degree at `P`. In particular there are geometric Frobenius
elements. -/
theorem exists_hasLocalDegree (n : Multiplicative ℤ) :
    ∃ u : WeilGroup k F E, HasLocalDegree P u n := by
  obtain ⟨w, hw⟩ := surjective_weilDegree P.Completion n⁻¹
  exact ⟨_, IsAlgClosed.lift, w, hw, rfl⟩

/-- The identity is an inertia element at every place. -/
@[simp]
theorem hasLocalDegree_one : HasLocalDegree P (1 : WeilGroup k F E) 1 :=
  ⟨IsAlgClosed.lift, 1, by simp, by simp⟩

variable {u u' : WeilGroup k F E} {n : Multiplicative ℤ}

/-- The local degree of an integer power is the same power of the local degree. -/
theorem HasLocalDegree.zpow (h : HasLocalDegree P u n) (m : ℤ) :
    HasLocalDegree P (u ^ m) (n ^ m) := by
  obtain ⟨j, w, hw, rfl⟩ := h
  exact ⟨j, w ^ m, by rw [map_zpow, hw, inv_zpow], by simp only [map_zpow]⟩

/-- The local degree of a natural power is the same power of the local degree. -/
theorem HasLocalDegree.pow (h : HasLocalDegree P u n) (m : ℕ) : HasLocalDegree P (u ^ m) (n ^ m) :=
  mod_cast h.zpow m

/-- The local degree of the inverse is the inverse of the local degree. -/
theorem HasLocalDegree.inv (h : HasLocalDegree P u n) : HasLocalDegree P u⁻¹ n⁻¹ := by
  simpa using h.zpow (-1)

/-- The local degree of the inverse is the inverse of the local degree. -/
@[simp]
theorem hasLocalDegree_inv_iff : HasLocalDegree P u⁻¹ n ↔ HasLocalDegree P u n⁻¹ :=
  ⟨fun h ↦ by simpa only [inv_inv] using h.inv, fun h ↦ by simpa only [inv_inv] using h.inv⟩

/-- Conjugation does not change the local degree: it changes the embedding. -/
theorem HasLocalDegree.conj (h : HasLocalDegree P u n) (v : WeilGroup k F E) :
    HasLocalDegree P (v * u * v⁻¹) n := by
  obtain ⟨j, w, hw, rfl⟩ := h
  refine ⟨j.comp ((equivWeilSubgroup k F E v⁻¹ : Gal(E/F)) : E →ₐ[F] E), w, hw, ?_⟩
  rw [localWeilMap_comp]
  simp

/-- The local degree is invariant under conjugation. -/
@[simp]
theorem hasLocalDegree_conj_iff (v : WeilGroup k F E) :
    HasLocalDegree P (v * u * v⁻¹) n ↔ HasLocalDegree P u n :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj v⁻¹, (.conj · v)⟩

/-- **Two elements of the same local degree at `P` are conjugate up to an inertia element at `P`.**
For `n = .ofAdd 1` this is the uniqueness of the geometric Frobenius at `P`. -/
theorem HasLocalDegree.exists_conj_eq_mul (h : HasLocalDegree P u n) (h' : HasLocalDegree P u' n) :
    ∃ v i : WeilGroup k F E, HasLocalDegree P i 1 ∧ v * u' * v⁻¹ = i * u := by
  obtain ⟨j, w, hw, rfl⟩ := h
  obtain ⟨j', w', hw', rfl⟩ := h'
  obtain ⟨v, g, hv⟩ := exists_localWeilMap_eq_conj_comp (k := k) j j'
  refine ⟨((equivWeilSubgroup k F E).symm v)⁻¹, _,
    ⟨j, weilConj P.Completion g w' * w⁻¹, ?_, rfl⟩, ?_⟩
  · rw [map_mul, map_inv, weilDegree_weilConj, hw, hw', mul_inv_cancel, inv_one]
  · simp [hv, mul_assoc]

/-- **Well-definedness of the class of Frobenius.** A homomorphism that is trivial on the inertia
elements at `P` takes conjugate values at two elements of the same local degree at `P`. -/
theorem HasLocalDegree.isConj_apply {M : Type*} [Monoid M] {φ : WeilGroup k F E →* M}
    (hφ : ∀ i, HasLocalDegree P i 1 → φ i = 1) (h : HasLocalDegree P u n)
    (h' : HasLocalDegree P u' n) : IsConj (φ u') (φ u) := by
  obtain ⟨v, i, hi, hv⟩ := h.exists_conj_eq_mul h'
  simpa only [map_mul, hφ i hi, one_mul] using φ.map_isConj (isConj_iff.2 ⟨v, hv⟩)

/-- **The degree of an element of local degree `n` at `P`** is `n ^ deg P`, that is, the integer
`n.toAdd` times the degree of `P`. -/
theorem HasLocalDegree.degree_eq [Infinite (algebraicClosure k E)] (h : HasLocalDegree P u n) :
    degree k F E u = n ^ P.degree := by
  obtain ⟨j, w, hw, rfl⟩ := h
  rw [degree_equivWeilSubgroup_symm, degree_localWeilMap_completion, hw, inv_inv]

/-- **The local degree at `P` is unique.** So a geometric Frobenius element at `P` is not an inertia
element at `P`. -/
theorem HasLocalDegree.unique [Infinite (algebraicClosure k E)] {m : Multiplicative ℤ}
    (h : HasLocalDegree P u m) (h' : HasLocalDegree P u n) : m = n :=
  pow_left_injective (Nat.one_le_iff_ne_zero.1 P.one_le_degree)
    (h.degree_eq.symm.trans h'.degree_eq)

end TauCeti.WeilGroup
