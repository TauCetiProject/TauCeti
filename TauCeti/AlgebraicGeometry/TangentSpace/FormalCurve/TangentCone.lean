/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.FormalCurve.Basic
public import TauCeti.RingTheory.LocalRing.TangentCone

/-!
# The tangent cone obstruction to spanning by formal curves

At a rational point `x` of a scheme `X` over a field `k`, the derivative of every pointed
formal curve belongs to the reduced tangent cone. Its `k`-points are
`IsLocalRing.tangentConePoints k (X.presheaf.stalk x)`, by
`IsLocalRing.mem_tangentConePoints_iff_exists_quotient_nilradical`.
We use the same dual of the cotangent space as `formalCurveSpan`.

Consequently these points must span the tangent space if formal curves do. In particular,
a germ `a` in the maximal ideal `𝔪` with `a ^ n ∈ 𝔪 ^ (n + 1)` has differential annihilated
by the entire curve span. On the surface `x² + xyz = 0` at the origin this applies to
`x`, whose square lies in `𝔪³`.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric
  level structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5.
-/

public section

open AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {x : X}

/-- The derivatives of formal curves through a point lie in the reduced tangent cone,
including the zero derivative. -/
theorem formalCurveDerivatives_subset_tangentConePoints :
    formalCurveDerivatives k X x ⊆ tangentConePoints k (X.presheaf.stalk x) := by
  intro v hv
  obtain ⟨φ, rfl⟩ := mem_formalCurveDerivatives_iff.mp hv
  exact φ.curveDerivative_mem_tangentConePoints

/-- The curve span lies in the linear span of the rational points of the tangent cone. -/
theorem formalCurveSpan_le_span_tangentConePoints :
    formalCurveSpan k X x ≤ Submodule.span k (tangentConePoints k (X.presheaf.stalk x)) := by
  rw [formalCurveSpan_def]
  exact Submodule.span_mono formalCurveDerivatives_subset_tangentConePoints

/-- **Tangent cone obstruction.** If formal curves span the tangent space, the rational
points of the reduced tangent cone span it as well. -/
theorem span_tangentConePoints_eq_top_of_formalCurveSpan_eq_top
    (h : formalCurveSpan k X x = ⊤) :
    Submodule.span k (tangentConePoints k (X.presheaf.stalk x)) = ⊤ :=
  top_unique (h.ge.trans formalCurveSpan_le_span_tangentConePoints)

/-- If the order of a power of a germ exceeds the exponent, every vector in the curve
span annihilates the class of that germ. -/
theorem apply_toCotangent_eq_zero_of_mem_formalCurveSpan_of_pow_mem
    {v : Module.Dual k (ZariskiCotangentSpace X x)} (hv : v ∈ formalCurveSpan k X x)
    {a : maximalIdeal (X.presheaf.stalk x)} {n : ℕ}
    (ha : (a : X.presheaf.stalk x) ^ n ∈ maximalIdeal (X.presheaf.stalk x) ^ (n + 1)) :
    v (Ideal.toCotangent _ a) = 0 := by
  refine apply_eq_zero_of_mem_formalCurveSpan (fun w hw ↦
    apply_eq_zero_of_mem_tangentConePoints_of_isNilpotent
      (formalCurveDerivatives_subset_tangentConePoints hw) ?_) hv
  refine ⟨n, ?_⟩
  rw [Ideal.AssociatedGraded.ofCotangent_toCotangent, Ideal.AssociatedGraded.mk_pow,
    Ideal.AssociatedGraded.mk_eq_zero_iff]
  simpa using ha

end TauCeti.AlgebraicGeometry
