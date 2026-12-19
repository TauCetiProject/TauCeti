/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import TauCeti.AlgebraicGeometry.Descent.Finite
import TauCeti.AlgebraicGeometry.Descent.Representable
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Descent of degree-zero Picard representability along a finite field extension

For a smooth proper geometrically connected curve, a projective scheme representing its
degree-zero Picard sheaf after a finite field extension yields a representing scheme over the
original field. The sheaf comparison supplies the canonical descent datum, and projectivity
provides affine neighborhoods of finite orbits.

The projective case of finite descent is [Stacks Project, Lemma 39.25.3](https://stacks.math.columbia.edu/tag/0CCJ).
The passage from effective descent to representability is the same as in
`AlgebraicGeometry.Scheme.Hom.exists_isQuasiAffine_nonempty_representableBy`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

local notation "p" => Spec.algebraMap k K

/-- If the degree-zero Picard sheaf after a finite field extension has a projective representing
scheme, the degree-zero Picard sheaf over the original field is representable. -/
theorem exists_representableBy_relativePicardDegreeZeroFppfSheaf_of_finite
    [Module.Finite k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    {P : Scheme.{u}} [P.Over (Spec (.of K))] [P.IsProjectiveOver K]
    (e : ((relativePicardDegreeZeroFppfSheaf (pullback.fst p f)).obj ⋙
      forget AddCommGrpCat).RepresentableBy (Over.mk (P ↘ Spec (.of K)))) :
    ∃ Q : Over (Spec (.of k)),
      Nonempty (((relativePicardDegreeZeroFppfSheaf f).obj ⋙
        forget AddCommGrpCat).RepresentableBy Q) := by
  let F := (sheafCompose (Scheme.fppfTopology.over (Spec (.of k)))
    (forget AddCommGrpCat.{u + 1})).obj (relativePicardDegreeZeroFppfSheaf f)
  let e' : ((Over.map p).op ⋙ F.obj).RepresentableBy (Over.mk (P ↘ Spec (.of K))) :=
    e.ofIso (Functor.isoWhiskerRight
      ((sheafToPresheaf _ AddCommGrpCat.{u + 1}).mapIso
        (relativePicardDegreeZeroFppfSheafBaseChangeIso f p)) _ ≪≫ Functor.associator _ _ _)
  have : IsProper (P ↘ Spec (.of K)) := Scheme.IsProjectiveOver.isProper K
  have : IsLocallyNoetherian (Over.mk (P ↘ Spec (.of K))).left :=
    LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of K))
  obtain ⟨Q, g, hg⟩ := e'.descentDatum.exists_baseChange_hom_isIso_of_isFinite
    (fun _ s hs _ ↦ by
      obtain ⟨U, hU, hsU, _⟩ :=
        P.exists_isAffineOpen_superset_of_isProjectiveOver K hs (W := ⊤) (by simp)
      exact ⟨U, hU, hsU⟩)
  exact ⟨Q, ⟨e'.descend (Scheme.Hom.isSheafFor_singleton_counit p F) g⟩⟩

end TauCeti.AlgebraicGeometry
