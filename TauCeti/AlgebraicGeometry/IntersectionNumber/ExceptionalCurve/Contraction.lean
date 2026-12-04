/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Proper
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# A normal contraction from a morphism with exceptional fibre

Suppose a proper morphism from an integral scheme to a locally Noetherian scheme
has an exceptional curve of the first kind as a scheme-theoretic fibre and is quasi-finite
elsewhere. The source map in its proper–finite factorization contracts that curve, with the
same fibre ideal, and is an isomorphism off the contracted point. When the source is normal,
so is the intermediate target. Keeping the fibre ideal identifies all its powers with powers of
the pulled-back point ideal, as needed to study regularity at the contracted point.

## References

* [The Stacks Project, Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M)
  for the use of the proper–finite factorization to contract the exceptional curve.
* Adapted from `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/NormalModel.lean`
  of [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} {E : X.IdealSheafData}

namespace IsExceptionalCurveOfFirstKind

/-- If a proper morphism `g` is quasi-finite off an exceptional curve, the source map of its
relative normalization is a modification. -/
theorem isModification_toNormalization [IsIntegral X] (hE : E.IsExceptionalCurveOfFirstKind)
    (g : X ⟶ Y) [IsProper g] (hquasi : ∀ x, x ∉ E.support → g.QuasiFiniteAt x) :
    IsModification g.toNormalization :=
  g.isModification_toNormalization_of_quasiFiniteAt
    (hquasi _ hE.isEffectiveCartier.genericPoint_notMem_support)

/-- If an exceptional curve is the scheme-theoretic fibre over the closed point `p` of a
proper morphism `g` that is quasi-finite off the curve, the source map `g.toNormalization` of
the relative normalization has singleton centre `{q}` over `p`, and the scheme-theoretic fibre
over `q` is the curve. The map `g.fromNormalization` is finite. For integral `X`, the map
`g.toNormalization` is a modification by `isModification_toNormalization`; if `X` is moreover
normal, so is the relative normalization, by
`Scheme.Hom.isNormalScheme_normalization_of_isNormalScheme`. -/
theorem exists_centre_toNormalization_eq_singleton_and_comap_ker_fromSpecResidueField_eq
    [IsLocallyNoetherian Y] (hE : E.IsExceptionalCurveOfFirstKind) (g : X ⟶ Y) [IsProper g] {p : Y}
    (hp : IsClosed ({p} : Set Y)) (hEeq : (Y.fromSpecResidueField p).ker.comap g = E)
    (hquasi : ∀ x, x ∉ E.support → g.QuasiFiniteAt x) :
    ∃ q : g.normalization, g.fromNormalization q = p ∧ g.toNormalization.centre = {q} ∧
      (g.normalization.fromSpecResidueField q).ker.comap g.toNormalization = E := by
  have := hE.isIntegral_subscheme
  have hs : (E.support : Set X) = g ⁻¹' {p} := by
    rw [← hEeq, g.coe_support_comap_ker_fromSpecResidueField hp]
  have hrange : g ⁻¹' {p} = Set.range E.subschemeι := by
    rw [← hs, E.range_subschemeι]
  have hconn : _root_.IsConnected (g ⁻¹' {p}) := by
    rw [hrange]
    exact isConnected_range E.subschemeι.continuous
  have hn : ¬ (g ⁻¹' {p}).Subsingleton := by
    rw [hrange]
    intro h
    have : Subsingleton E.subscheme :=
      ⟨fun x y ↦ E.subschemeι.injective (h (Set.mem_range_self x) (Set.mem_range_self y))⟩
    have hdim := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr this
    rw [hE.topologicalKrullDim_subscheme] at hdim
    exact one_ne_zero hdim
  obtain ⟨q, hq, hf, hc⟩ := g.exists_centre_toNormalization_eq_singleton hconn hn
    (fun x hx ↦ hquasi x (by rwa [← SetLike.mem_coe, hs]))
  refine ⟨q, hq, hc, ?_⟩
  have hclosed : IsClosed ({q} : Set g.normalization) := by
    rw [← hc]
    exact g.toNormalization.isClosed_centre
  have heq : (Y.fromSpecResidueField (g.fromNormalization q)).ker.comap
      (g.toNormalization ≫ g.fromNormalization) = E := by
    rwa [g.toNormalization_fromNormalization, hq]
  refine (g.toNormalization.comap_ker_fromSpecResidueField_eq_of_comp g.fromNormalization
    hclosed (by rwa [hq]) ?_ (by rw [heq]; infer_instance)).trans heq
  rw [g.toNormalization_fromNormalization, hq, hf]

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData
