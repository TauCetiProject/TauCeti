/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.DiagonalizableGroup

/-!
# Polynomial loops of diagonalizable groups

For a commutative group `M`, let `D(M)` be the diagonalizable group with character group `M` over a
commutative ring `k`, and let `R` be a commutative `k`-algebra, possibly with nilpotent elements.
This file proves that every loop in `D(M)(R⸨t⸩)` is the product of a polynomial loop and a positive
loop. It follows that the comparison of coset spaces
`D(M)(R[t, t⁻¹]) / D(M)(R[t]) → D(M)(R⸨t⸩) / D(M)(R⟦t⟧)` is bijective. For `M = ℤⁿ` the group is a
split torus.

By `TauCeti.DiagonalizableGroup.loopFactorizationEquiv`, every loop is the product of a loop `tˡ`, a
strictly negative loop and a positive loop, and the first two are polynomial loops. As there, the
statements hold for every group `M`, with `D(M)(A)` read as the group of characters `M →* Aˣ`.

The statement of the loop factorization and its use for the coset spaces follow the treatment of
`GLₙ` over a field in `TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.GeneralLinear`.

## Main results

* `TauCeti.DiagonalizableGroup.exists_polynomialLoop_mul_positiveLoop`: every loop is the product of
  a polynomial loop and a positive loop.
* `TauCeti.DiagonalizableGroup.polynomialLoopCosetToLoopCoset_app_bijective`: the comparison of
  coset spaces is bijective.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 1.
-/

public section

open CategoryTheory WithConv TauCeti.HopfAlgebra TauCeti.LaurentSeries
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u v w w'

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.DiagonalizableGroup

/-- A loop whose values at characters are Laurent polynomials is a polynomial loop. -/
private theorem mem_range_mapValue_toLaurentSeriesAlgHom {k : Type u} [CommSemiring k]
    {M : Type v} [Group M] {R : Type w} [CommSemiring R] [Algebra k R]
    {g : WithConv (MonoidAlgebra k M →ₐ[k] R⸨X⸩)}
    (h : ∀ m, pointsMulEquiv g m ∈ (Units.map (LaurentPolynomial.toLaurentSeries (R := R) :
      R[T;T⁻¹] →* R⸨X⸩)).range) :
    g ∈ (AlgHom.mapValue (H := MonoidAlgebra k M)
      (LaurentPolynomial.toLaurentSeriesAlgHom k : R[T;T⁻¹] →ₐ[k] R⸨X⸩)).range := by
  have hinj : Function.Injective (LaurentPolynomial.toLaurentSeriesAlgHom (R := R) k) := by
    rw [LaurentPolynomial.coe_toLaurentSeriesAlgHom]
    exact LaurentPolynomial.toLaurentSeries_injective
  refine MonoidHom.mem_range.2 (MonoidHom.mem_mrange.1
    ((mem_mrange_mapValue_iff_forall_pointsMulEquiv hinj).2 fun m ↦ ?_))
  obtain ⟨a, ha⟩ := h m
  exact ⟨a, by simpa using congrArg Units.val ha⟩

variable (k : Type u) (M : Type v) [CommRing k] [Group M] (R : CommAlgCat.{w} k)

/-- **Loop factorization for diagonalizable groups.** Over every commutative `k`-algebra, a loop of
`D(M)` is the product of a polynomial loop and a positive loop. -/
theorem exists_polynomialLoop_mul_positiveLoop
    (g : (loopGroup k (MonoidAlgebra k M)).obj R) :
    ∃ (p : (polynomialLoopGroup k (MonoidAlgebra k M)).obj R)
      (q : (positiveLoopGroup k (MonoidAlgebra k M)).obj R),
      (polynomialLoopToLoop k (MonoidAlgebra k M)).app R p *
        (positiveLoopToLoop k (MonoidAlgebra k M)).app R q = g := by
  obtain ⟨⟨l, n, q⟩, hg⟩ := (loopFactorizationEquiv k M R).surjective g
  obtain ⟨p, hp⟩ := mul_mem
    (mem_range_mapValue_toLaurentSeriesAlgHom (g := locallyConstantLoopPoint k M R l) fun m ↦ by
      rw [pointsMulEquiv_locallyConstantLoopPoint]
      exact unitXPow_mem_range_map_toLaurentSeries _)
    (mem_range_mapValue_toLaurentSeriesAlgHom (g := n.val) fun m ↦
      negativeUnits_le_range_map_toLaurentSeries (mem_negativeLoopSubgroup_iff.1 n.property m))
  refine ⟨p, q, ?_⟩
  simp only [polynomialLoopToLoop_app_hom, positiveLoopToLoop_app_hom]
  rw [← hg, loopFactorizationEquiv_apply, ← mul_assoc, ← hp]
  -- The bundled loop group uses the convolution multiplication on these Hopf points.
  rfl

/-- **Polynomial and formal loops of a diagonalizable group have the same cosets.** The comparison
`D(M)(R[t, t⁻¹]) / D(M)(R[t]) → D(M)(R⸨t⸩) / D(M)(R⟦t⟧)` is bijective over every commutative
`k`-algebra. -/
theorem polynomialLoopCosetToLoopCoset_app_bijective :
    Function.Bijective
      ((polynomialLoopCosetToLoopCoset.{u, max u v, w, w'} k (MonoidAlgebra k M)).app R) :=
  (polynomialLoopCosetToLoopCoset_app_bijective_iff _ _ _).2
    (exists_polynomialLoop_mul_positiveLoop k M R)

end TauCeti.DiagonalizableGroup
