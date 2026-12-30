/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Quotient.RelationFamily.Hilbert
import TauCeti.AlgebraicGeometry.Hilbert.Curve.Geometry
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FiberProduct
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.CategoryTheory.EquivalenceRelation

/-!
# Finite locally free quotients of smooth proper curves

The quotient of a smooth proper curve by a finite locally free closed equivalence relation
of positive constant degree is again a smooth proper curve over the same field. It sits in
the Hilbert scheme of points, and restricting the universal family recovers the quotient map.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.RelationFamily

universe u

/-- A closed equivalence relation of positive constant finite locally free degree on a smooth
proper curve over a field admits a smooth proper quotient curve. The projection is the restriction
of the universal family on the degree Hilbert scheme and is the fppf coequalizer. -/
theorem exists_smooth_proper_quotient_of_curve
    {k : Type u} [Field k] {C R : Scheme.{u}} {f : C ⟶ Spec (.of k)}
    [IsProper f] [SmoothOfRelativeDimension 1 f] {i : R ⟶ pullback f f}
    [IsFinite (i ≫ pullback.fst f f)] [Flat (i ≫ pullback.fst f f)]
    {d : ℕ} (hrank : ∀ x, (i ≫ pullback.fst f f).finrank x = d)
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f)) (hd : 0 < d) :
    ∃ (H : Over (Spec (.of k))) (Q : Scheme.{u}) (q : C ⟶ Q) (j : Q ⟶ H.left)
      (e : (hilbertFunctor f d).RepresentableBy H),
      IsClosedImmersion j ∧ q ≫ j ≫ H.hom = f ∧
      IsProper (j ≫ H.hom) ∧ SmoothOfRelativeDimension 1 (j ≫ H.hom) ∧
      IsFinite q ∧ Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      (∀ y, q.finrank y = d) ∧
      (∃ b, IsPullback b q e.hilbertUniversalProjection j ∧ b ≫ e.hilbertUniversalPoint = 𝟙 C) ∧
      ∃ k : IsKernelPair q (i ≫ pullback.fst f f) (i ≫ pullback.snd f f),
        Nonempty (IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map q)
          (by simp only [← Functor.map_comp, k.w]) : Cofork
          (Scheme.fppfTopology.yoneda.map (i ≫ pullback.fst f f))
          (Scheme.fppfTopology.yoneda.map (i ≫ pullback.snd f f)))) := by
  have hrep n := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper
    f n
  obtain ⟨H, ⟨e⟩⟩ := (hrep d).has_representation
  have := AlgebraicGeometry.isClosedImmersion_of_isProper_fst (i := i)
  obtain ⟨Q, q, j, hj, hf, hfin, hflat, hfp, hsurj, hdq, hp, hk⟩ :=
    e.exists_quotient_of_hilbertFunctor hrank hrel hd
  have : IsProper H.hom := Hilbert.isProper_of_representableBy_hilbertFunctor f d
    (fun n _ ↦ hrep n) e
  have : IsProper (j ≫ H.hom) := inferInstance
  have : SmoothOfRelativeDimension 1 (q ≫ j ≫ H.hom) := by rw [hf]; infer_instance
  have hs := SmoothOfRelativeDimension.of_comp_locallyQuasiFinite_flat_surjective
    (d := 1) q (j ≫ H.hom)
  exact ⟨H, Q, q, j, e, hj, hf, inferInstance, hs, hfin, hflat, hfp, hsurj, hdq, hp, hk⟩

end TauCeti.AlgebraicGeometry.RelationFamily
