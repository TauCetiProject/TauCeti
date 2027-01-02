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

Let `k` be a field and `n` a natural number. If `n = 0`, then `PGLₙ` is trivial, and so is
`H¹(k, PGLₙ)`. Suppose that `n` is invertible in `k`, and that the absolute Galois group of `k` has
`p`-cohomological dimension at most one for every prime divisor `p` of `n`. Then `H¹(k, PGLₙ)` is
trivial too: it is the image of `H¹(k, SLₙ)`, which is trivial by Hilbert's Theorem 90, along the
central isogeny `SLₙ → PGLₙ`, whose kernel `μₙ` is étale and killed by `n`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.subsingleton_galoisH1`: `H¹(k, PGLₙ)` is trivial.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.2.2.
-/

public section

namespace TauCeti.ProjectiveGeneralLinear

universe u

variable {k : Type u} [Field k]

/-- **`H¹(k, PGLₙ)` is trivial** if either `n = 0` as a natural number, or `(n : k)` is invertible
and the absolute Galois group of `k` has `p`-cohomological dimension at most one for every prime
divisor `p` of `n`. -/
theorem subsingleton_galoisH1 {n : ℕ} (hn : n ≠ 0 → (n : k) ≠ 0)
    (hcd : ∀ p ∈ n.primeFactors, cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup k) ≤ 1) :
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
  refine hf.subsingleton_galoisH1_of_forall_orderOf_eq fun p hp ⟨x, hx⟩ ↦
    hcd p (Nat.mem_primeFactors.2 ⟨hp, hx ▸ orderOf_dvd_of_pow_eq_one ?_, hn0⟩)
  -- The kernel of `SLₙ → PGLₙ` is killed by `n`.
  refine (GaloisPoints.equiv k _ _).symm.injective ?_
  rw [map_pow, map_one]
  exact SpecialLinear.pow_eq_one_of_kernelHopfIdeal_conjugationMap (.of k _) _

end TauCeti.ProjectiveGeneralLinear
