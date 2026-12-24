/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# Ample line bundles have positive degree on integral proper curves

Let `X` be an integral scheme, proper over a field `k` with fibres of dimension at most one, and
with more than one point; for instance an integral proper curve over `k`, singular or not. Then
every ample line bundle on `X` has positive Euler-characteristic degree
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerDegree_pos`). Finiteness of
`H⁰(X, 𝒪_X)` and `H¹(X, 𝒪_X)` is automatic
(`Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one`).

The argument uses only the definition of ampleness. Some positive power `L^⊗n` has a global section
`s` whose nonvanishing locus `X_s` is affine and nonempty. Since `X` has more than one point, it is
not affine (`AlgebraicGeometry.IsAffineOpen.ne_top_of_universallyClosed`), so `s`
vanishes somewhere. A section of a line bundle of nonpositive degree vanishes everywhere
or nowhere by
`InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_nonpos`.
Hence `n · deg L = deg L^⊗n > 0`.

This is one direction of the ampleness criterion on a proper curve, for an integral curve: an ample
line bundle has positive degree. The converse, that a line bundle of positive degree is ample, is
proved for integral projective curves in `TauCeti.AlgebraicGeometry.Curves.Degree.Criterion`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerDegree_pos`: an ample line bundle on an
  integral proper curve has positive degree.

## References

* [The Stacks Project, Section 33.44](https://stacks.math.columbia.edu/tag/0AYQ), *Degrees on
  curves*, where an invertible module on a proper curve over a field is shown to be ample exactly
  when its degree on every irreducible component is positive.
* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Corollary 3.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

namespace LineBundleClass

variable [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

/-- **An ample line bundle on an integral proper curve has positive degree.** Let `X` be an
integral scheme with more than one point, proper over `k` with fibres of dimension at most one.
Then every ample line-bundle class on `X` has positive Euler-characteristic degree. The curve `X`
may be singular, and `k` is arbitrary. -/
theorem IsAmple.eulerDegree_pos [Nontrivial X] {a : LineBundleClass X} (ha : a.IsAmple) :
    0 < eulerDegree k a := by
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    ((relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨n, -, L, hL, s, hx, hs⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  -- The section `s` vanishes somewhere, since its nonvanishing locus is affine but `X` is not.
  have hne : L.obj.nonvanishingLocus s ≠ ⊤ := hs.ne_top_of_universallyClosed (X ↘ Spec (.of k))
  have hdeg : 0 < L.eulerDegree k := not_le.mp fun h ↦
    hne ((L.nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_nonpos k h s).resolve_left
      fun hbot ↦ by simp [hbot] at hx)
  rw [← eulerDegree_mk, hL, eulerDegree_pow_of_isIntegral] at hdeg
  exact pos_of_mul_pos_right hdeg (Int.natCast_nonneg n)

end LineBundleClass

end TauCeti.AlgebraicGeometry
