/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Finite.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Descent.Projective.Basic
import TauCeti.AlgebraicGeometry.Descent.Representable

/-!
# Representability by descent along finite locally free covers

Let `p : S' ⟶ S` be a finite, flat, surjective morphism locally of finite presentation, with `S`
affine. If the restriction to schemes over `S'` of an fppf sheaf `F` on schemes over `S` is
represented by a scheme in which finite sets of points lie in affine opens, then `F` is
representable (`AlgebraicGeometry.Scheme.Hom.isRepresentable_of_isFinite`). If it is represented by
a scheme projective over `S'`, then `F` is represented by a scheme projective over `S`
(`TauCeti.AlgebraicGeometry.exists_isProjectiveOver_representableBy_of_finite`). This applies to a
finite extension of fields, separable or not, and is how a Picard scheme constructed over a finite
extension descends to the ground field.

The sheaf `F` induces a descent datum relative to `p` on the representing scheme
(`CategoryTheory.Functor.RepresentableBy.descentDatum`). Its orbits are finite, so they lie in
affine opens, and the datum is effective
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isFinite`). The descended scheme represents
`F` (`CategoryTheory.Functor.RepresentableBy.descend`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.isRepresentable_of_isFinite`: representability of fppf sheaves
  descends along finite locally free covers, when finite sets of points lie in affine opens.
* `TauCeti.AlgebraicGeometry.exists_isProjectiveOver_representableBy_of_finite`: an fppf sheaf
  represented by a projective scheme after a finite faithfully flat extension of rings is
  represented by a projective scheme.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe w u

namespace AlgebraicGeometry.Scheme

/-- **Representability descends along finite locally free covers.** Let `p : S' ⟶ S` be finite,
flat, surjective and locally of finite presentation, with `S` affine, and let `F` be a sheaf on the
big fppf site of `S`. If the restriction of `F` to schemes over `S'` is represented by a scheme `X`
in which every finite set of points lies in an affine open, then `F` is representable. -/
theorem Hom.isRepresentable_of_isFinite {S S' : Scheme.{u}} (p : S' ⟶ S) [IsAffine S] [IsFinite p]
    [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (F : Sheaf (fppfTopology.over S) (Type w)) {X : Over S'}
    (e : ((Over.map p).op ⋙ F.obj).RepresentableBy X)
    (h : ∀ s : Set X.left, s.Finite → ∃ U : X.left.Opens, IsAffineOpen U ∧ s ⊆ U) :
    F.obj.IsRepresentable := by
  obtain ⟨X₀, f, hf⟩ := e.descentDatum.exists_baseChange_hom_isIso_of_isFinite fun x ↦
    h _ ((Scheme.Hom.finite_preimage_singleton _ x).image _)
  exact (e.descend (p.isSheafFor_singleton_counit F) f).isRepresentable

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- **Representability by a projective scheme descends along finite faithfully flat extensions.**
Let `R'` be a finite, faithfully flat and finitely presented `R`-algebra, for instance a finite
extension of a field `R`, and let `F` be a sheaf on the big fppf site of `Spec R`. If the
restriction of `F` to schemes over `R'` is represented by a scheme projective over `R'`, then `F` is
represented by a scheme projective over `R`. -/
theorem exists_isProjectiveOver_representableBy_of_finite {R R' : Type u} [CommRing R]
    [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Module.FaithfullyFlat R R']
    [Algebra.FinitePresentation R R'] (F : Sheaf (fppfTopology.over (Spec (.of R))) (Type w))
    {X : Over (Spec (.of R'))}
    (hX : let : X.left.Over (Spec (.of R')) := ⟨X.hom⟩; X.left.IsProjectiveOver R')
    (e : ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap R R')))).op ⋙ F.obj).RepresentableBy
      X) :
    ∃ X₀ : Over (Spec (.of R)),
      (let : X₀.left.Over (Spec (.of R)) := ⟨X₀.hom⟩; X₀.left.IsProjectiveOver R) ∧
        Nonempty (F.obj.RepresentableBy X₀) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let : X.left.Over (Spec (.of R')) := ⟨X.hom⟩
  have : X.left.IsProjectiveOver R' := hX
  have : LocallyOfFinitePresentation p := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have := p.isRepresentable_of_isFinite F e fun s hs ↦
    (exists_isAffineOpen_superset_of_isProjectiveOver R' (W := ⊤) hs fun _ _ ↦ trivial).imp
      fun _ hU ↦ ⟨hU.1, hU.2.1⟩
  let X₀ := F.obj.reprX
  let : X₀.left.Over (Spec (.of R)) := ⟨X₀.hom⟩
  let i : X ≅ (Over.pullback p).obj X₀ :=
    e.uniqueUpToIso ((Over.mapPullbackAdj p).representableByComp F.obj.representableBy)
  have hi : i.hom.left ≫ pullback.snd X₀.hom p = X.hom := Over.w i.hom
  have h : IsPullback (i.hom.left ≫ pullback.fst X₀.hom p) X.hom X₀.hom p :=
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hi]⟩
      ((Over.forget _).mapIso i) rfl hi
  exact ⟨X₀, isProjectiveOver_of_isPullback_of_finite_faithfullyFlat
    (R := R) (R' := R') (X := X₀.left) (Y := X.left) h, ⟨F.obj.representableBy⟩⟩

end TauCeti.AlgebraicGeometry
