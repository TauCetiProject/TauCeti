/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameSection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Coset

/-!
# Weighted coset sums supported on integral frames

A frame over an ambient ring can often be made split integral by a change of basis. A
weighted sum over changes of basis modulo the integral general linear group, with data
supported on split integral frames, then has at most one nonzero term. This statement
keeps the original representative of that coset, so it needs no covariance of the data.

## Main results

* `Matrix.subsingleton_support_mul_apply_mul`: at most one term of the sum is nonzero.
* `Matrix.exists_mem_unimodularFrames_and_frameSection_eq`: if some change of basis makes the
  frame split integral, the sum is the term of its coset.

## Formalization source

The single-term argument is that of `New.exists_isPrimitiveMatrix_localSection_eq` in
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6`,
`src/New/Determinant/Exchange/MatchingPartners.lean`, Apache 2.0, which descends from
`lsernau/grh-lean`.
-/

public section

namespace Matrix

open TauCeti (unimodularFrames exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk)

/-- For an injective ring map `f : R →+* S`, if every nonzero weighted summand
`w (r q) * φ (X * r q)` is evaluated at the image of a unimodular frame over `R`, then at most one
coset `q` has a nonzero summand. -/
theorem subsingleton_support_mul_apply_mul {R S m n C : Type*} [CommRing R] [CommRing S]
    [Fintype m] [Fintype n] [DecidableEq n] [Zero C] [Mul C] (X : Matrix m n S) {f : R →+* S}
    (hf : Function.Injective f) {r : GL n S ⧸ (GeneralLinearGroup.map f).range → GL n S}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (w : GL n S → C) (φ : Matrix m n S → C)
    (hφ : ∀ q, w (r q) * φ (X * (r q).val) ≠ 0 →
      ∃ Y ∈ unimodularFrames R m n, Y.map f = X * (r q).val) :
    (Function.support fun q ↦ w (r q) * φ (X * (r q).val)).Subsingleton := by
  intro q hq q' hq'
  obtain ⟨Y, hY, hYX⟩ := hφ q hq
  obtain ⟨Y', hY', hYX'⟩ := hφ q' hq'
  have h := (exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk hf hY hYX.symm).mp
    ⟨Y', hY', hYX'.symm⟩
  rw [hr, hr] at h
  exact h.symm

/-- For an injective ring map `f : R →+* S`, suppose `X * u` is the image of a unimodular
frame over `R`. If every nonzero weighted summand is evaluated at such an image, the sum
reduces to the term for the coset of `u`. The frame at the chosen representative of that
coset is also the image of a unimodular frame over `R`. -/
theorem exists_mem_unimodularFrames_and_frameSection_eq
    {R S m n C : Type*} [CommRing R] [CommRing S] [Fintype m] [Fintype n] [DecidableEq n]
    [AddCommMonoid C] [Mul C]
    (X : Matrix m n S) {f : R →+* S} (hf : Function.Injective f)
    {r : GL n S ⧸ (GeneralLinearGroup.map f).range → GL n S}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (w : GL n S → C) (φ : Matrix m n S → C)
    (hφ : ∀ q, w (r q) * φ (X * (r q).val) ≠ 0 →
      ∃ Y ∈ unimodularFrames R m n, Y.map f = X * (r q).val)
    (u : GL n S) {Y : Matrix m n R} (hY : Y ∈ unimodularFrames R m n)
    (hXu : Y.map f = X * u.val) :
    ∃ Z ∈ unimodularFrames R m n,
      Z.map f = X * (r (QuotientGroup.mk u)).val ∧
      X.frameSection r w φ = w (r (QuotientGroup.mk u)) * φ (Z.map f) := by
  let q₀ : GL n S ⧸ (GeneralLinearGroup.map f).range := QuotientGroup.mk u
  have hcoset (q) := exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk
    hf hY (g' := r q) hXu.symm
  obtain ⟨Z, hZ, hZX⟩ := (hcoset q₀).mpr (hr q₀)
  refine ⟨Z, hZ, hZX.symm, ?_⟩
  rw [frameSection_def, ← hZX]
  apply finsum_eq_single _ q₀
  intro q hq
  by_contra hne
  obtain ⟨Y', hY', hYX⟩ := hφ q hne
  exact hq ((hr q).symm.trans ((hcoset q).mp ⟨Y', hY', hYX.symm⟩))

end Matrix
