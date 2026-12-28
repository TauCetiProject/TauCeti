/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.MinkowskiBound
import TauCeti.RepresentationTheory.OfGL

/-!
# Minkowski's bound for finite groups of rational matrices

This file proves Minkowski's theorem: the order of every finite subgroup of `GL_n(ℚ)` divides
Minkowski's bound `M(n) = ∏_p p ^ (∑_k ⌊n / (p ^ k * (p - 1))⌋)`
(`Subgroup.card_dvd_minkowskiBound`). It is the case of the natural representation of
`Representation.card_dvd_minkowskiBound`.

## References

* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. reine angew. Math. 101
  (1887), 196–202.
* J.-P. Serre, *Bounds for the orders of the finite subgroups of G(k)*, arXiv:1011.0346, §1.1.
-/

public section

open Module
open scoped MatrixGroups

/-- **Minkowski's theorem**: the order of a finite subgroup of `GL_n(ℚ)` divides Minkowski's
bound `M(n) = ∏_p p ^ (∑_k ⌊n / (p ^ k * (p - 1))⌋)`. -/
theorem Subgroup.card_dvd_minkowskiBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (GL ι ℚ)) [Finite H] :
    Nat.card H ∣ TauCeti.minkowskiBound (Fintype.card ι) := by
  have h := (Representation.ofGL H.subtype).card_dvd_minkowskiBound fun g h hgh ↦ by
    simp only [Representation.ofGL_apply] at hgh
    exact Subtype.ext (Units.ext (Matrix.toLin'.injective hgh))
  rwa [finrank_fintype_fun_eq_card] at h
