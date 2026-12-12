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

/-- For an injective ring map `f : R →+* S`, suppose `X * u` is the image of a unimodular
frame over `R`. Then a weighted sum of evaluations at `X * r q` supported on such images
reduces to the term for the coset of `u`. The frame at the chosen representative of that
coset is also the image of a unimodular frame over `R`. -/
theorem exists_mem_unimodularFrames_and_finsum_eq
    {R S m n C : Type*} [CommRing R] [CommRing S] [Fintype m] [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring C]
    (X : Matrix m n S) {f : R →+* S} (hf : Function.Injective f)
    {r : GL n S ⧸ (GeneralLinearGroup.map f).range → GL n S}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (w : GL n S → C) (φ : Matrix m n S → C)
    (hφ : ∀ Z, φ Z ≠ 0 → ∃ Y ∈ unimodularFrames R m n, Y.map f = Z)
    (u : GL n S) {Y : Matrix m n R} (hY : Y ∈ unimodularFrames R m n)
    (hXu : Y.map f = X * u.val) :
    ∃ Z ∈ unimodularFrames R m n,
      Z.map f = X * (r (QuotientGroup.mk u)).val ∧
      (∑ᶠ q, w (r q) * φ (X * (r q).val)) = w (r (QuotientGroup.mk u)) * φ (Z.map f) := by
  let q₀ : GL n S ⧸ (GeneralLinearGroup.map f).range := QuotientGroup.mk u
  have hcoset (q) := exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk
    hf hY (g' := r q) hXu.symm
  obtain ⟨Z, hZ, hZX⟩ := (hcoset q₀).mpr (hr q₀)
  refine ⟨Z, hZ, hZX.symm, ?_⟩
  rw [← hZX]
  apply finsum_eq_single _ q₀
  intro q hq
  by_contra hne
  obtain ⟨Y', hY', hYX⟩ := hφ (X * (r q).val) fun h ↦
    hne ((congrArg (w (r q) * ·) h).trans (mul_zero _))
  exact hq ((hr q).symm.trans ((hcoset q).mp ⟨Y', hY', hYX.symm⟩))

end Matrix
