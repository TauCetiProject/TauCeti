/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import Mathlib.RingTheory.Etale.Field
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.CentralExtension
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hilbert90
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny

/-!
# Galois cohomology of `PGLₙ` over fields of cohomological dimension at most one

Let `k` be a field whose absolute Galois group has cohomological dimension at most one, and let `n`
be a natural number such that `n = 0` or `(n : k)` is invertible; positive multiples of the
characteristic of `k` are excluded. Then `H¹(k, PGLₙ)` is trivial: for `n ≠ 0` it is the image of
`H¹(k, SLₙ)`, which is trivial by Hilbert's Theorem 90, along the central isogeny `SLₙ → PGLₙ`,
whose kernel `μₙ` is étale.

## Main results

* `TauCeti.ProjectiveGeneralLinear.subsingleton_galoisH1`: `H¹(k, PGLₙ)` is trivial.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.2.2.
-/

public section

namespace TauCeti.ProjectiveGeneralLinear

universe u

variable {k : Type u} [Field k]

/-- **`H¹(k, PGLₙ)` is trivial** if the absolute Galois group of `k` has cohomological dimension at
most one and either `n = 0` as a natural number, or `(n : k)` is invertible. -/
theorem subsingleton_galoisH1 {n : ℕ} (hn : n ≠ 0 → (n : k) ≠ 0)
    (hcd : cohomologicalDimension.{u} (AbsoluteGaloisGroup k) ≤ 1) :
    Subsingleton (GaloisH1 k (coordinateHopfAlgebra n k)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · -- The group `PGL₀` is trivial.
    have : Subsingleton (GaloisPoints k (coordinateHopfAlgebra 0 k) (SeparableClosure k)) :=
      ((GaloisPoints.equiv k _ _).symm.trans
        (pointsMulEquiv 0 k (.of k (SeparableClosure k)))).subsingleton
    exact subsingleton_of_forall_eq 1 fun c ↦ c.induction_on fun f ↦
      congrArg NonabelianH1.mk (NonabelianH1.Cocycle.ext fun _ ↦ Subsingleton.elim _ _)
  have hf := SpecialLinear.isCentralIsogeny_conjugationMap n k
  let N := SpecialLinear.coordinateHopfAlgebra k n ⧸
    (CommHopfAlgCat.kernelHopfIdeal (SpecialLinear.conjugationMap n k)).toIdeal
  have : Module.Finite k N := CommHopfAlgCat.moduleFinite_quotient_kernelHopfIdeal hf.finite
  have : Algebra.FormallyUnramified k N :=
    SpecialLinear.algebraFormallyUnramified_quotient_kernelHopfIdeal_conjugationMap (hn hn0).isUnit
  have : Algebra.Etale k N :=
    ⟨.of_formallyUnramified_of_field k N, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  exact hf.subsingleton_galoisH1 hcd

end TauCeti.ProjectiveGeneralLinear
