/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Sites.Affine
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
public import TauCeti.CategoryTheory.Sites.Precoverage

/-!
# Sheafification on the big étale and fppf sites

The category of schemes in `Type u` has its objects in `Type (u + 1)`, and so have its slices
`Over S`. Hence Mathlib's sheafification of presheaves with values in the universe of the objects of
the site does not apply to presheaves on it with values in `Type u`. These have a sheafification
nonetheless for the topology given by the jointly surjective families of morphisms in `P`, when `P`
contains the open immersions and implies locally of finite type, as for the étale and the fppf
topology: every covering of a scheme `X` is refined by a covering with members `Spec A ⟶ X` locally
of finite type, and up to isomorphism over `X` these are indexed by a type in `Type u`.

For the big étale and fppf sites of a scheme `S`, and for their slices at every `U : Over S`, the
instances of `CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers` give `HasSheafify` and
`WEqualsLocallyBijective` for presheaves with values in `Type u`.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_family_Spec_locallyOfFiniteType`: up to isomorphism, the affine
  schemes locally of finite type over `X` are indexed by a type in `Type u`.
* `AlgebraicGeometry.Scheme.hasCofinalSmallCovers_grothendieckTopology`: the topology given by `P`
  has cofinal `u`-small covers.
* `AlgebraicGeometry.Scheme.hasCofinalSmallCovers_etaleTopology`,
  `AlgebraicGeometry.Scheme.hasCofinalSmallCovers_fppfTopology`: the étale and fppf topologies.
-/

public section

universe u

open CategoryTheory MorphismProperty

namespace AlgebraicGeometry.Scheme

/-- Up to isomorphism over `X`, the morphisms `Spec A ⟶ X` locally of finite type form a family
indexed by a type in `Type u`. -/
theorem exists_family_Spec_locallyOfFiniteType (X : Scheme.{u}) :
    ∃ (ι : Type u) (A : ι → CommRingCat.{u}) (f : ∀ i, Spec (A i) ⟶ X),
      (∀ i, LocallyOfFiniteType (f i)) ∧ ∀ (B : CommRingCat.{u}) (b : Spec B ⟶ X),
        LocallyOfFiniteType b → ∃ (i : ι) (g : Spec B ≅ Spec (A i)), g.hom ≫ f i = b := by
  let W : MorphismProperty Scheme.{u} := @LocallyOfFiniteType
  have : EssentiallySmall.{u} (W.CostructuredArrow ⊤ Scheme.Spec X) :=
    essentiallySmall_costructuredArrow_Spec W le_rfl
  let e := equivSmallModel.{u} (W.CostructuredArrow ⊤ Scheme.Spec X)
  refine ⟨SmallModel.{u} (W.CostructuredArrow ⊤ Scheme.Spec X),
    fun i ↦ (e.inverse.obj i).left.unop, fun i ↦ (e.inverse.obj i).hom,
    fun i ↦ (e.inverse.obj i).prop, fun B b hb ↦ ?_⟩
  let g := (MorphismProperty.CostructuredArrow.forget W ⊤ Scheme.Spec X).mapIso
    (e.unitIso.app (affineOverMk (P := W) b hb))
  exact ⟨e.functor.obj (affineOverMk (P := W) b hb),
    Scheme.Spec.mapIso ((CostructuredArrow.proj _ _).mapIso g), CostructuredArrow.w g.hom⟩

/-- If `P` contains the open immersions and implies locally of finite type, the topology on schemes
given by the jointly surjective families of morphisms in `P` has cofinal `u`-small covers: those by
affine schemes locally of finite type. -/
theorem hasCofinalSmallCovers_grothendieckTopology (P : MorphismProperty Scheme.{u})
    (hP : @IsOpenImmersion ≤ P) (hP' : P ≤ @LocallyOfFiniteType) :
    (grothendieckTopology P).HasCofinalSmallCovers.{u} where
  exists_ofArrows_mem X := by
    obtain ⟨κ, A, a, -, ha⟩ := exists_family_Spec_locallyOfFiniteType X
    refine ⟨κ, fun i ↦ Spec (A i), a, fun R hR ↦ ?_⟩
    obtain ⟨ι, Y, f, hf, hfR, hfP⟩ :=
      (precoverage P).exists_ofArrows_le_of_mem_toGrothendieck_of_le @LocallyOfFiniteType
        (inf_le_right.trans (MorphismProperty.precoverage_monotone hP')) hR
    -- The affine opens of the sources of the `f i` give a covering family of `X`.
    let 𝒰 (i : ι) := (Y i).affineOpenCover
    have h𝒰 (i : ι) : Sieve.ofArrows (𝒰 i).openCover.X (𝒰 i).openCover.f ∈
        grothendieckTopology P (Y i) :=
      Precoverage.toGrothendieck_mono (precoverage_mono hP) _
        (Cover.mem_grothendieckTopology (𝒰 i).openCover)
    refine (grothendieckTopology P).superset_covering ?_
      ((grothendieckTopology P).bindOfArrows hf h𝒰)
    rw [Presieve.bindOfArrows_ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨⟨i, j⟩⟩
    -- Its members are isomorphic over `X` to morphisms `a k`, which lie in `R` too.
    have : LocallyOfFiniteType (f i) := hfP i
    have : IsOpenImmersion ((𝒰 i).openCover.f j) := (𝒰 i).openCover.map_prop j
    have hij : LocallyOfFiniteType ((𝒰 i).openCover.f j ≫ f i) := inferInstance
    obtain ⟨k, g, hg⟩ := ha _ ((𝒰 i).openCover.f j ≫ f i) hij
    have hk : R (a k) := by
      rw [← g.inv_comp_eq.2 hg.symm]
      exact R.downward_closed (R.downward_closed (hfR _ (Sieve.ofArrows_mk _ _ i)) _) _
    exact ⟨_, g.hom, _, ⟨(⟨k, hk⟩ : { k // R (a k) })⟩, hg⟩

/-- The étale topology on schemes has cofinal `u`-small covers. -/
instance hasCofinalSmallCovers_etaleTopology : etaleTopology.{u}.HasCofinalSmallCovers.{u} :=
  hasCofinalSmallCovers_grothendieckTopology @Etale
    (fun _ _ f (_ : IsOpenImmersion f) ↦ inferInstanceAs (Etale f))
    fun _ _ f (_ : Etale f) ↦ inferInstanceAs (LocallyOfFiniteType f)

/-- The fppf topology on schemes has cofinal `u`-small covers. -/
instance hasCofinalSmallCovers_fppfTopology : fppfTopology.{u}.HasCofinalSmallCovers.{u} :=
  hasCofinalSmallCovers_grothendieckTopology (@Flat ⊓ @LocallyOfFinitePresentation)
    (fun _ _ f (_ : IsOpenImmersion f) ↦
      ⟨inferInstanceAs (Flat f), inferInstanceAs (LocallyOfFinitePresentation f)⟩)
    fun _ _ f ⟨_, (_ : LocallyOfFinitePresentation f)⟩ ↦ inferInstanceAs (LocallyOfFiniteType f)

end AlgebraicGeometry.Scheme
