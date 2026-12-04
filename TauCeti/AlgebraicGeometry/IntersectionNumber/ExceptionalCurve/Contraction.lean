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

Suppose a proper morphism from a normal integral scheme to a locally Noetherian scheme
has an exceptional curve of the first kind as a scheme-theoretic fibre and is quasi-finite
elsewhere. The source map in its proper–finite factorization contracts that curve, with the
same fibre ideal. The intermediate target is normal and the contraction is an isomorphism
off the contracted point. Keeping the fibre ideal identifies all its powers with powers of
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

variable {X Y : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian Y]
  {E : X.IdealSheafData}

/-- If an exceptional curve is the scheme-theoretic fibre over the closed point `p` of a
proper morphism `g` that is quasi-finite off the curve, the relative normalization gives a
normal modification with the same scheme-theoretic fibre and with singleton centre.
The map `g.toNormalization` is a contraction and `g.fromNormalization` is finite. -/
theorem IsExceptionalCurveOfFirstKind.exists_contraction_factor_of_fiber
    (hE : E.IsExceptionalCurveOfFirstKind) (g : X ⟶ Y) [IsProper g] {p : Y}
    (hp : IsClosed ({p} : Set Y)) (hEeq : (Y.fromSpecResidueField p).ker.comap g = E)
    (hquasi : ∀ x, x ∉ E.support → g.QuasiFiniteAt x) :
    IsNormalScheme g.normalization ∧ IsModification g.toNormalization ∧
      ∃ q : g.normalization, g.fromNormalization q = p ∧ g.toNormalization.centre = {q} ∧
        (g.normalization.fromSpecResidueField q).ker.comap g.toNormalization = E := by
  have := hE.isIntegral_subscheme
  have := isClosed_singleton_iff_isClosedImmersion.mp hp
  have hs : (E.support : Set X) = g ⁻¹' {p} := by
    rw [← hEeq, support_comap, Closeds.coe_preimage, Scheme.Hom.support_ker,
      Scheme.range_fromSpecResidueField, hp.closure_eq]
  have hconn : _root_.IsConnected (g ⁻¹' {p}) := by
    rw [← hs, ← E.range_subschemeι]
    exact isConnected_range E.subschemeι.continuous
  have hn : ¬ (g ⁻¹' {p}).Subsingleton := by
    rw [← hs, ← E.range_subschemeι]
    intro h
    have : Subsingleton E.subscheme :=
      ⟨fun x y ↦ E.subschemeι.injective (h (Set.mem_range_self x) (Set.mem_range_self y))⟩
    have hdim := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr this
    rw [hE.topologicalKrullDim_subscheme] at hdim
    exact one_ne_zero hdim
  obtain ⟨q, hq, hf, hc⟩ := g.exists_centre_eq_singleton_toNormalization hconn hn
    (fun x hx ↦ hquasi x (by rwa [← SetLike.mem_coe, hs]))
  refine ⟨g.isNormalScheme_normalization_of_isNormalScheme,
    g.isModification_toNormalization_of_quasiFiniteAt
      (hquasi _ hE.isEffectiveCartier.genericPoint_notMem_support), q, hq, hc, ?_⟩
  have hclosed : IsClosed ({q} : Set g.normalization) := hc ▸ g.toNormalization.isClosed_centre
  have hpre : g.toNormalization ⁻¹' {q} =
      (g.toNormalization ≫ g.fromNormalization) ⁻¹' {g.fromNormalization q} := by
    rwa [g.toNormalization_fromNormalization, hq]
  have heq : (Y.fromSpecResidueField (g.fromNormalization q)).ker.comap
      (g.toNormalization ≫ g.fromNormalization) = E := by
    rwa [g.toNormalization_fromNormalization, hq]
  exact (g.toNormalization.comap_ker_fromSpecResidueField_eq_of_comp g.fromNormalization
    hclosed (hq.symm ▸ hp) hpre (heq.symm ▸ inferInstanceAs (IsReduced E.subscheme))).trans heq

end AlgebraicGeometry.Scheme.IdealSheafData
