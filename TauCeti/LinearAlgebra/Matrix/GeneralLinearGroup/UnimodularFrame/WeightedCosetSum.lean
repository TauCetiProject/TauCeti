/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Coset

/-!
# Weighted coset sums supported on integral frames

A frame over an ambient ring can often be made split integral by a change of basis. A
weighted sum over changes of basis modulo the integral general linear group, with data
supported on split integral frames, then has at most one nonzero term. This statement
keeps the original representative of that coset, so it needs no covariance of the data.
-/

public section

namespace Matrix

open TauCeti (unimodularFrames exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk)

/-- If `X * u` is split integral, a weighted sum of evaluations at `X * r q` with support
on split integral frames reduces to the term for the coset of `u`. In addition, the frame
at the chosen representative of that coset is split integral. -/
theorem exists_mem_unimodularFrames_and_finsum_eq
    {A m n C : Type*} [CommRing A] [Fintype m] [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring C]
    (X : Matrix m n A) (O : Subring A)
    {r : GL n A ⧸ (GeneralLinearGroup.map O.subtype).range → GL n A}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (w : GL n A → C) (f : Matrix m n A → C)
    (hf : ∀ Z, f Z ≠ 0 → ∃ Y ∈ unimodularFrames O m n, Y.map O.subtype = Z)
    (u : GL n A) {Y : Matrix m n O} (hY : Y ∈ unimodularFrames O m n)
    (hXu : Y.map O.subtype = X * u.val) :
    ∃ Z ∈ unimodularFrames O m n,
      Z.map O.subtype = X * (r (QuotientGroup.mk u)).val ∧
      (∑ᶠ q, w (r q) * f (X * (r q).val)) = w (r (QuotientGroup.mk u)) * f (Z.map O.subtype) := by
  let q₀ : GL n A ⧸ (GeneralLinearGroup.map O.subtype).range := QuotientGroup.mk u
  have hcoset (q) := exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk
    O.subtype_injective hY (g' := r q) hXu.symm
  obtain ⟨Z, hZ, hZX⟩ := (hcoset q₀).mpr (hr q₀)
  refine ⟨Z, hZ, hZX.symm, ?_⟩
  rw [← hZX]
  apply finsum_eq_single _ q₀
  intro q hq
  by_contra hne
  obtain ⟨Y', hY', hYX⟩ := hf (X * (r q).val) fun h ↦
    hne ((congrArg (w (r q) * ·) h).trans (mul_zero _))
  exact hq ((hr q).symm.trans ((hcoset q).mp ⟨Y', hY', hYX.symm⟩))

end Matrix
