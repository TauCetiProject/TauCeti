/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Proper

import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# A contraction with a single exceptional curve

Let a proper morphism from an irreducible scheme to a locally Noetherian scheme have
an exceptional curve of the first kind as a scheme-theoretic fibre, and be quasi-finite
away from that fibre. The first map in its Stein factorization contracts the curve to
one closed point and is an isomorphism elsewhere.
The fibre over that point is still the same closed subscheme. When the source is
normal, the relative normalization is normal by
`Scheme.Hom.isNormalScheme_normalization_of_isProper`.

## References

* [The Stacks Project, Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
* Adapted from `IntersectionNumber/ExceptionalCurve/NormalModel.lean` and
  `IdealSheaf/ResidueField.lean` in [QPainleve](https://github.com/q-painleve-lean/QPainleve)
  (Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

universe u

variable {X Y : Scheme.{u}} {E : X.IdealSheafData}

/-- If a proper morphism has an exceptional curve of the first kind as its fibre over a
closed point and is quasi-finite elsewhere, the map to its relative normalization is
a modification with one-point centre. The scheme-theoretic fibre at the centre is
the original exceptional curve. -/
theorem exists_contraction_toNormalization [IrreducibleSpace X] [IsLocallyNoetherian Y]
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y) [IsProper f] {p : Y}
    (hp : IsClosed ({p} : Set Y)) (hE' : (Y.fromSpecResidueField p).ker.comap f = E)
    (hf : ∀ x, f x ≠ p → f.QuasiFiniteAt x) :
    IsModification f.toNormalization ∧
      ∃ q : f.normalization, f.fromNormalization q = p ∧
        f.toNormalization.centre = {q} ∧
        (f.normalization.fromSpecResidueField q).ker.comap f.toNormalization = E := by
  have : IsFinite f.fromNormalization := f.isFinite_fromNormalization_of_isProper
  have : IsIntegral E.subscheme := hE.isIntegral_subscheme
  have hpre : f ⁻¹' {p} = (E.support : Set X) := by
    have : IsClosedImmersion (Y.fromSpecResidueField p) :=
      isClosed_singleton_iff_isClosedImmersion.mp hp
    rw [← hE', support_comap, Closeds.coe_preimage, Scheme.Hom.support_ker,
      Scheme.range_fromSpecResidueField, hp.closure_eq]
  have hconn : _root_.IsConnected (f ⁻¹' {p}) := by
    rw [hpre, ← E.range_subschemeι]
    exact isConnected_range E.subschemeι.continuous
  have hnontriv : ¬ (f ⁻¹' {p}).Subsingleton := by
    rw [hpre, ← E.range_subschemeι]
    have : Nontrivial E.subscheme :=
      nontrivial_of_topologicalKrullDim_pos (by rw [hE.topologicalKrullDim_subscheme]; decide)
    intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne E.subscheme
    exact hxy (E.subschemeι.injective (h (Set.mem_range_self x) (Set.mem_range_self y)))
  obtain ⟨q, hqp, hqpre, hcentre⟩ :=
    f.exists_centre_eq_singleton_toNormalization hconn hnontriv hf
  obtain ⟨x, hx⟩ := hE.isEffectiveCartier.dense_support_compl.nonempty
  have hxp : f x ≠ p := by
    rw [Closeds.coe_compl, Set.mem_compl_iff, ← hpre] at hx
    exact fun h ↦ hx (Set.mem_singleton_iff.mpr h)
  refine ⟨f.isModification_toNormalization_of_quasiFiniteAt (hf x hxp), q, hqp, hcentre, ?_⟩
  let I := (f.normalization.fromSpecResidueField q).ker.comap f.toNormalization
  have hq : IsClosed ({q} : Set f.normalization) := hcentre ▸ f.toNormalization.isClosed_centre
  have : IsClosedImmersion (f.normalization.fromSpecResidueField q) :=
    isClosed_singleton_iff_isClosedImmersion.mp hq
  have hs : I.support = E.support := SetLike.coe_injective (by
    dsimp only [I]
    rw [support_comap, Closeds.coe_preimage, Scheme.Hom.support_ker,
      Scheme.range_fromSpecResidueField, hq.closure_eq, hqpre, hpre])
  refine le_antisymm ?_ ?_
  · -- The original fibre is reduced and the two fibres have the same support.
    rw [← (E.isReduced_subscheme_iff_radical_eq.mp inferInstance), ← vanishingIdeal_support, ← hs]
    exact le_support_iff_le_vanishingIdeal.mp le_rfl
  · have hle : (Y.fromSpecResidueField p).ker.comap f.fromNormalization ≤
        (f.normalization.fromSpecResidueField q).ker := by
      subst p
      rw [← le_map_iff_comap_le, map_ker,
        ← f.fromNormalization.SpecMap_residueFieldMap_fromSpecResidueField q]
      exact Scheme.Hom.le_ker_comp _ _
    rw [← hE']
    simpa only [← comap_comp, f.toNormalization_fromNormalization] using
      comap_mono f.toNormalization hle

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
