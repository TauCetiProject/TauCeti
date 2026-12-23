/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Open
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Descent.Projective.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
import TauCeti.AlgebraicGeometry.Descent.Representable
import TauCeti.AlgebraicGeometry.Descent.Saturation

/-!
# Effective descent along finite locally free covers

Let `p : S' ⟶ S` be a finite, flat, surjective and universally open morphism (for instance one
locally of finite presentation), with `S` affine, and let `D` be a descent datum relative to `p` on
a scheme `X ⟶ S'`, with action `D.act : S' ×_S X ⟶ X`, `(s, x) ↦ s · x`. The *orbit* of a point
`x` of `X` is the image under `D.act` of the fibre over `x` of the second projection
`S' ×_S X ⟶ X`. It is finite, since `p` is.
This file shows that `D` is effective as soon as every orbit lies in an affine open of `X`
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isFinite`, SGA 1, Exposé VIII,
Corollaire 7.6). In particular every descent datum on a scheme in which finite sets of points lie
in affine opens, such as a quasi-projective scheme, is effective along `p`. No descent datum on an
ample line bundle is needed, in contrast with descent along general fpqc covers.

Let `U` be an affine open containing the orbit of `x`. The points of `X` whose whole orbit lies in
`U` form an open contained in `U`, since `p` is universally closed, and it is stable under `D`,
since the orbits are the classes of an equivalence relation. The saturation of a small affine
neighbourhood of `x` is then a quasi-compact stable open inside `U`, hence quasi-affine. So `X` is
covered by stable quasi-affine opens, and descent data on such schemes are effective.

For sheaves, this gives representability by descent. If the restriction to schemes over `S'` of an
fppf sheaf `F` on schemes over `S` is represented by a scheme in which finite sets of points lie in
affine opens, then `F` is representable
(`AlgebraicGeometry.Scheme.Hom.isRepresentable_of_isFinite`).
If it is represented by a scheme projective over `S'`, then `F` is represented by a scheme
projective over `S` (`AlgebraicGeometry.Scheme.exists_isProjectiveOver_representableBy_of_finite`).
This applies to a finite extension of fields, separable or not, and is how a Picard scheme
constructed over a finite extension descends to the ground field.

## Main results

* `TauCeti.DescentDatum.isStable_fiberSubsetOpen_preimage_act`: the open of points whose whole
  orbit lies in a given open is stable.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isFinite`: a descent datum along a finite
  locally free cover is effective if every orbit lies in an affine open.
* `AlgebraicGeometry.Scheme.Hom.isRepresentable_of_isFinite`: the corresponding representability
  statement for fppf sheaves.
* `AlgebraicGeometry.Scheme.exists_isProjectiveOver_representableBy_of_finite`: an fppf sheaf
  represented by a projective scheme after a finite faithfully flat extension of rings is
  represented by a projective scheme.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* The Stacks Project, Chapter *Descent*, Section *Descent data for schemes over schemes*.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe w u

namespace TauCeti.DescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

local notation "r" => pullback.snd p (X.hom ≫ p)

/-- The open of points whose whole orbit `{s · x}` lies in `U` is contained in `U`: the orbit of `x`
contains `x = π x · x`. -/
theorem fiberSubsetOpen_preimage_act_le [UniversallyClosed p] (U : X.left.Opens) :
    Scheme.Hom.fiberSubsetOpen r (D.act ⁻¹ᵁ U) ≤ U := by
  intro x hx
  have h₁ := congrArg (fun f : X.left ⟶ X.left ↦ f x) D.isEquivalenceRelation.reflexivity₁
  have h₂ := congrArg (fun f : X.left ⟶ X.left ↦ f x) D.isEquivalenceRelation.reflexivity₂
  simp only [Scheme.Hom.comp_apply, Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply]
    at h₁ h₂
  have h := (Scheme.Hom.mem_fiberSubsetOpen _ _ _).mp hx (D.isEquivalenceRelation.refl x) h₂
  rwa [Scheme.Hom.mem_preimage, h₁] at h

/-- The open of points whose whole orbit `{s · x}` lies in `U` is stable under the descent datum:
points in the same orbit have the same orbit. With `fiberSubsetOpen_preimage_act_le`, it is a stable
open inside `U`. -/
theorem isStable_fiberSubsetOpen_preimage_act [UniversallyClosed p] (U : X.left.Opens) :
    D.IsStable (Scheme.Hom.fiberSubsetOpen r (D.act ⁻¹ᵁ U)) := by
  refine isStable_of_forall_mem fun z hz ↦ (Scheme.Hom.mem_fiberSubsetOpen _ _ _).mpr fun w hw ↦ ?_
  obtain ⟨t, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback w z hw
  have h₁ := congrArg (fun f ↦ f t) D.isEquivalenceRelation.transitivity₁
  have h₂ := congrArg (fun f ↦ f t) D.isEquivalenceRelation.transitivity₂
  simp only [Scheme.Hom.comp_apply] at h₁ h₂
  have h := (Scheme.Hom.mem_fiberSubsetOpen _ _ _).mp hz (D.isEquivalenceRelation.trans t) h₂
  rwa [Scheme.Hom.mem_preimage, h₁] at h

/-- **Effective descent along finite locally free covers** (SGA 1, Exposé VIII, Corollaire 7.6).
Let `p : S' ⟶ S` be finite, flat, surjective and universally open, with `S` affine, for instance
finite locally free and surjective, and let `D` be a descent datum relative to `p` on a scheme `X`
over `S'`. If the orbit `{s · x}` of every point `x` of `X` lies in an affine open, then `D` is
effective: it is isomorphic to the canonical descent datum on the base change of a scheme over `S`.
-/
theorem exists_baseChange_hom_isIso_of_isFinite [IsAffine S] [IsFinite p] [Flat p]
    [UniversallyOpen p] [Surjective p]
    (h : ∀ x : X.left, ∃ U : X.left.Opens, IsAffineOpen U ∧ D.act '' (r ⁻¹' {x}) ⊆ U) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  have : IsAffine S' := isAffine_of_isAffineHom p
  choose U hU hxU using h
  -- `W x` is an affine neighbourhood of `x` consisting of points whose orbits lie in `U x`.
  have hx (x : X.left) : ∃ W : X.left.Opens, IsAffineOpen W ∧ x ∈ W ∧
      W ≤ Scheme.Hom.fiberSubsetOpen r (D.act ⁻¹ᵁ U x) :=
    exists_isAffineOpen_mem_and_subset ((Scheme.Hom.mem_fiberSubsetOpen _ _ _).mpr
      fun z hz ↦ hxU x ⟨z, hz, rfl⟩)
  choose W hW hxW hWU using hx
  have ha := D.isOpenMap_act
  -- Its saturation still lies in `U x`, since the points whose orbits lie in `U x` form a stable
  -- open. So the saturations are quasi-affine, and they cover `X`.
  have hle (x : X.left) : D.saturation ha (W x) ≤ U x :=
    ((D.saturation ha).closure_min (hWU x) ((isClosed_saturation_iff ha).mpr
      (D.isStable_fiberSubsetOpen_preimage_act (U x)))).trans
        (D.fiberSubsetOpen_preimage_act_le (U x))
  have (x : X.left) : (D.saturation ha (W x)).toScheme.IsQuasiAffine := by
    have : IsAffine (U x).toScheme := hU x
    have : CompactSpace (D.saturation ha (W x)) := isCompact_iff_compactSpace.mp
      (D.isCompact_saturation ha (W x) (hW x).isCompact)
    exact Scheme.IsQuasiAffine.of_isImmersion (X.left.homOfLE (hle x))
  exact D.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine
    (fun x ↦ D.saturation ha (W x))
    (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, (D.saturation ha).le_closure (W x) (hxW x)⟩)
    fun x ↦ D.isStable_saturation ha (W x)

end TauCeti.DescentDatum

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

end AlgebraicGeometry.Scheme
