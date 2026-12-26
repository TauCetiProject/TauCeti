/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.FormalCurve.Basic
public import TauCeti.RingTheory.LocalRing.TangentCone
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.AffineBase

/-!
# The rational points of the tangent cone of a scheme

Let `X` be a scheme over a field `k` and `x` a point of `X`. The tangent cone of `X` at `x` is the
spectrum of the associated graded ring of the local ring `𝒪_{X,x}`. Its `k`-points, which are also
the `k`-points of the reduced tangent cone, form a subset of the tangent space
`Module.Dual k (ZariskiCotangentSpace X x)`, stable under scalar multiplication.

The derivative of every formal curve through `x` belongs to this subset. So if `X` is curve-spanned
at `x`, the `k`-points of the reduced tangent cone span the tangent space. This is an obstruction to
being curve-spanned that can be read off from equations of `X`.

No finiteness of `X` is needed, and `x` is not assumed to be rational: if the residue field of `x`
is not `k`, there are neither formal curves through `x` nor `k`-points of the tangent cone.

## Main declarations

* `TauCeti.AlgebraicGeometry.tangentConePoints`: the `k`-points of the tangent cone.
* `TauCeti.AlgebraicGeometry.formalCurveDerivatives_subset_tangentConePoints`: derivatives of formal
  curves are points of the tangent cone.
* `TauCeti.AlgebraicGeometry.span_tangentConePoints_eq_top`: at a curve-spanned point, the
  `k`-points of the tangent cone span the tangent space.
* `TauCeti.AlgebraicGeometry.apply_toCotangent_eq_zero_of_mem_formalCurveSpan_of_pow_mem`: a germ
  `a` in the maximal ideal `𝔪` with `a ^ n ∈ 𝔪 ^ (n + 1)` has differential annihilated by the curve
  span.
* `TauCeti.AlgebraicGeometry.tangentMap_mem_tangentConePoints` and
  `TauCeti.AlgebraicGeometry.image_tangentConePoints`: functoriality, and invariance under open
  immersions.
* `TauCeti.AlgebraicGeometry.tangentConePoints_eq_univ_of_mem_smoothLocus`: at a smooth rational
  point every tangent vector is a point of the tangent cone.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5.
-/

public section

open CategoryTheory AlgebraicGeometry
open _root_.IsLocalRing (maximalIdeal)

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (x : X)

/-- The `k`-points of the tangent cone of `X` at `x`, as vectors of the tangent space: the
`k`-points of the tangent cone of the local ring `𝒪_{X,x}`. By
`TauCeti.IsLocalRing.mem_tangentConePoints_iff_exists_nilradical_le_ker` they are the `k`-points of
the reduced tangent cone. -/
abbrev tangentConePoints : Set (Module.Dual k (ZariskiCotangentSpace X x)) :=
  IsLocalRing.tangentConePoints k (X.presheaf.stalk x)

variable {k X x}

/-- **Derivatives of formal curves are points of the tangent cone.** -/
theorem formalCurveDerivatives_subset_tangentConePoints :
    formalCurveDerivatives k X x ⊆ tangentConePoints k X x := by
  intro v hv
  obtain ⟨φ, rfl⟩ := mem_formalCurveDerivatives_iff.mp hv
  exact φ.curveDerivative_mem_tangentConePoints

/-- The curve span is contained in the span of the `k`-points of the tangent cone. -/
theorem formalCurveSpan_le_span_tangentConePoints :
    formalCurveSpan k X x ≤ Submodule.span k (tangentConePoints k X x) := by
  rw [formalCurveSpan_def]
  exact Submodule.span_mono formalCurveDerivatives_subset_tangentConePoints

/-- **The tangent cone obstruction.** If `X` is curve-spanned at `x`, then the `k`-points of the
tangent cone, that is, of the reduced tangent cone, span the tangent space. -/
theorem span_tangentConePoints_eq_top (h : formalCurveSpan k X x = ⊤) :
    Submodule.span k (tangentConePoints k X x) = ⊤ :=
  top_le_iff.mp (h.ge.trans formalCurveSpan_le_span_tangentConePoints)

/-- If a power `a ^ n` of a germ `a` in the maximal ideal `𝔪` lies in `𝔪 ^ (n + 1)`, every vector in
the curve span annihilates the class of `a`. -/
theorem apply_toCotangent_eq_zero_of_mem_formalCurveSpan_of_pow_mem
    {v : Module.Dual k (ZariskiCotangentSpace X x)} (hv : v ∈ formalCurveSpan k X x)
    {a : maximalIdeal (X.presheaf.stalk x)} {n : ℕ}
    (ha : (a : X.presheaf.stalk x) ^ n ∈ maximalIdeal (X.presheaf.stalk x) ^ (n + 1)) :
    v (Ideal.toCotangent _ a) = 0 := by
  refine apply_eq_zero_of_mem_formalCurveSpan (fun w hw ↦
    IsLocalRing.apply_eq_zero_of_mem_tangentConePoints_of_isNilpotent
      (formalCurveDerivatives_subset_tangentConePoints hw) ⟨n, ?_⟩) hv
  rw [Ideal.AssociatedGraded.ofCotangent_toCotangent, Ideal.AssociatedGraded.mk_pow,
    Ideal.AssociatedGraded.mk_eq_zero_iff]
  simpa using ha

/-! ### Functoriality -/

section Functoriality

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {y : Y}

/-- The tangent map of a morphism over `Spec k` takes points of the tangent cone to points of the
tangent cone. -/
theorem tangentMap_mem_tangentConePoints (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (h : f x = y)
    {v : Module.Dual k (ZariskiCotangentSpace X x)} (hv : v ∈ tangentConePoints k X x) :
    f.tangentMap k h v ∈ tangentConePoints k Y y := by
  rw [Scheme.Hom.tangentMap_eq_dualMap]
  exact (f.stalkAlgHom k h).dualMap_cotangentSpaceMap_mem_tangentConePoints hv

/-- Where the stalk map of `f` is an isomorphism, for instance for an isomorphism or an open
immersion, the tangent map of `f` identifies the points of the tangent cones. -/
theorem image_tangentConePoints (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (h : f x = y)
    [IsIso (f.stalkMap x)] :
    f.tangentMap k h '' tangentConePoints k X x = tangentConePoints k Y y := by
  rw [Scheme.Hom.tangentMap_eq_dualMap]
  exact AlgHom.image_dualMap_cotangentSpaceMap_tangentConePoints (f.stalkAlgHom_bijective k h)

end Functoriality

/-! ### Smooth points -/

/-- At a `k`-rational point whose local ring is formally smooth over `k`, every tangent vector is a
point of the tangent cone. -/
theorem tangentConePoints_eq_univ [Algebra.FormallySmooth k (X.presheaf.stalk x)]
    (hx : Function.Surjective (algebraMap k (X.residueField x))) :
    tangentConePoints k X x = Set.univ :=
  Set.univ_subset_iff.mp <|
    (formalCurveDerivatives_eq_univ hx).ge.trans formalCurveDerivatives_subset_tangentConePoints

/-- At a `k`-rational point of the smooth locus of a scheme locally of finite type over `k`, every
tangent vector is a point of the tangent cone. -/
theorem tangentConePoints_eq_univ_of_mem_smoothLocus
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hs : x ∈ (X ↘ Spec (.of k)).smoothLocus)
    (hx : Function.Surjective (algebraMap k (X.residueField x))) :
    tangentConePoints k X x = Set.univ :=
  have := (Scheme.mem_smoothLocus_iff_formallySmooth_stalk x).mp hs
  tangentConePoints_eq_univ hx

end TauCeti.AlgebraicGeometry
