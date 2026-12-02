/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.SpectralObject
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence

/-!
# The spectral sequence of a homological functor on a right derived functor

Let `F : C ⥤ D` be an additive functor between abelian categories with K-injective
replacements, and `H : D(D) ⥤ A` a homological functor with a shift sequence. For an object `X`
of `C`, apply `H` to the truncations of `RF(X[0])` for the canonical t-structure. The resulting
spectral object is functorial in `X`. When `H` vanishes on `D^{≥1}` it is first quadrant, since
`RF(X[0])` lies in `D^{≥0}`, and its spectral sequence strongly converges to the filtration of
the abutment defined by the truncations of `RF(X[0])`. Its page-two terms are
`E₂^{p,q} = (H.shift p)(RᵠF(X)[0])`, which a given identification
`singleFunctor D 0 ⋙ H.shift p ≅ Φ` turns into `Φ(RᵠF(X))`, naturally in `X`. Its abutment in
degree `n` is `(H.shift n)(RF(X[0]))`, which a given identification
`singleFunctor C 0 ⋙ RF ⋙ H.shift n ≅ Ψ` turns into `Ψ(X)`, naturally in `X`.

The Leray spectral sequence (`H` hypercohomology, `F` a direct image of sheaves) and the
spectral sequence of a composite of right derived functors (`H = H⁰ ∘ RG`) are instances.

## Main definitions and results

* `CategoryTheory.Functor.rightDerivedSpectralObject`: the spectral object, functorial in `X`
  through `CategoryTheory.Functor.rightDerivedSpectralObjectFunctor`.
* `CategoryTheory.Functor.isFirstQuadrant_rightDerivedSpectralObject`: it is first quadrant when
  `H` vanishes on `D^{≥1}`.
* `CategoryTheory.Functor.rightDerivedSpectralSequence`: its spectral sequence, with
  `rightDerivedSpectralSequenceStrongConvergence` when it is first quadrant.
* `CategoryTheory.Functor.rightDerivedSpectralSequenceSecondPageXIso`: the page-two terms
  `Φ(RᵠF(X))`, with their naturality in `X`.
* `CategoryTheory.Functor.rightDerivedSpectralObjectAbutmentIso`: the abutment in degree `n` is
  `Ψ(X)`, with its naturality in `X`.
-/

public section

open CategoryTheory DerivedCategory Triangulated Abelian.SpectralObject Limits

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {A : Type*} [Category* A] [Abelian A]
  (F : C ⥤ D) [F.Additive] (H : DerivedCategory D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- The spectral object of the truncations of `RF(X[0])` under a homological functor `H`, as a
functor of `X`. -/
noncomputable abbrev rightDerivedSpectralObjectFunctor : C ⥤ Abelian.SpectralObject A EInt :=
  singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ TStructure.t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor H EInt

/-- The spectral object of the truncations of `RF(X[0])` under a homological functor `H`. -/
noncomputable abbrev rightDerivedSpectralObject (X : C) : Abelian.SpectralObject A EInt :=
  (F.rightDerivedSpectralObjectFunctor H).obj X

/-- The spectral object of the truncations of `RF(X[0])` under `H` is first quadrant when `H`
vanishes on `D^{≥1}`, as `RF(X[0])` lies in `D^{≥0}`. -/
lemma isFirstQuadrant_rightDerivedSpectralObject
    (hH : ∀ Y : DerivedCategory D, TStructure.t.IsGE Y 1 → IsZero (H.obj Y)) (X : C) :
    (F.rightDerivedSpectralObject H X).IsFirstQuadrant := by
  have : TStructure.t.IsGE (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0 :=
    F.isGE_rightDerivedFunctor_obj_singleFunctor_obj X
  exact TStructure.t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _ hH _

/-- The cohomological spectral sequence of the truncations of `RF(X[0])` under `H`. -/
noncomputable abbrev rightDerivedSpectralSequence (X : C) :=
  (F.rightDerivedSpectralObject H X).spectralSequence coreE₂Cohomological

/-- When it is first quadrant, the spectral sequence of the truncations of `RF(X[0])` under `H`
strongly converges in every total degree to the finite filtration of `(H.shift n)(RF(X[0]))`
defined by the truncations of `RF(X[0])`. -/
noncomputable def rightDerivedSpectralSequenceStrongConvergence (X : C)
    [(F.rightDerivedSpectralObject H X).IsFirstQuadrant] :
    (F.rightDerivedSpectralSequence H X).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (F.rightDerivedSpectralObject H X).filteredAbutment :=
  (F.rightDerivedSpectralObject H X).strongConvergenceOfHasConvergenceBounds Set.univ
    (fun n _ ↦ ⟨min 0 (n + 1), n + 1,
      (F.rightDerivedSpectralObject H X).hasConvergenceBounds_of_isFirstQuadrant n⟩)

variable {H} {Φ : D ⥤ A}

/-- The degree `p, q` term on page `2` of the spectral sequence of the truncations of `RF(X[0])`
under `H` is `Φ(RᵠF(X))`, for an identification `e` of `H.shift p` on objects in degree `0`
with `Φ`. -/
noncomputable def rightDerivedSpectralSequenceSecondPageXIso (X : C) (p q : ℕ)
    (e : singleFunctor D 0 ⋙ H.shift (p : ℤ) ≅ Φ) :
    ((F.rightDerivedSpectralSequence H X).page 2).X (p, q) ≅ Φ.obj ((F.rightDerived q).obj X) :=
  spectralSequenceFirstPageXIso H _ p q ≪≫
    (H.shift (p : ℤ)).mapIso
      ((singleFunctor D 0).mapIso ((F.rightDerivedFunctorHomologyIso q).app X)) ≪≫
    e.app _

/-- The page-two identification is the page-two term of the truncation spectral object, followed
by the identification of the cohomology of `RF(X[0])` with the classical right derived functor
and by `e`. -/
lemma rightDerivedSpectralSequenceSecondPageXIso_hom (X : C) (p q : ℕ)
    (e : singleFunctor D 0 ⋙ H.shift (p : ℤ) ≅ Φ) :
    (F.rightDerivedSpectralSequenceSecondPageXIso X p q e).hom =
      (spectralSequenceFirstPageXIso H (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X))
          p q).hom ≫
        (H.shift (p : ℤ)).map
          ((singleFunctor D 0).map ((F.rightDerivedFunctorHomologyIso q).hom.app X)) ≫
        e.hom.app _ := by
  rfl

/-- The page-two identification commutes with morphisms in `C`. -/
@[reassoc]
lemma rightDerivedSpectralSequenceSecondPageXIso_hom_naturality {X Y : C} (f : X ⟶ Y)
    (p q : ℕ) (e : singleFunctor D 0 ⋙ H.shift (p : ℤ) ≅ Φ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((F.rightDerivedSpectralObjectFunctor H).map f) 2 le_rfl (p, q) ≫
        (F.rightDerivedSpectralSequenceSecondPageXIso Y p q e).hom =
      (F.rightDerivedSpectralSequenceSecondPageXIso X p q e).hom ≫
        Φ.map ((F.rightDerived q).map f) := by
  have hpage := spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom H
    (F.rightDerivedFunctor.map ((singleFunctor C 0).map f)) (p : ℤ) (q : ℤ)
  have hcoh := congrArg (H.shift (p : ℤ)).map
    (congrArg (singleFunctor D 0).map ((F.rightDerivedFunctorHomologyIso q).hom.naturality f))
  have he := e.hom.naturality ((F.rightDerived q).map f)
  simp only [Functor.comp_map, Functor.map_comp] at hcoh he
  simp only [rightDerivedSpectralSequenceSecondPageXIso_hom, rightDerivedSpectralObjectFunctor,
    Functor.comp_map, Category.assoc]
  rw [reassoc_of% hpage, reassoc_of% hcoh, he]

variable {Ψ : C ⥤ A}

/-- The abutment in degree `n` of the spectral object of the truncations of `RF(X[0])` under `H`
is `Ψ(X)`, for an identification `e` of `X ↦ (H.shift n)(RF(X[0]))` with `Ψ`. -/
noncomputable def rightDerivedSpectralObjectAbutmentIso (X : C) (n : ℕ)
    (e : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    (F.rightDerivedSpectralObject H X).abutment n ≅ Ψ.obj X :=
  TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso H _ n ≪≫ e.app X

omit [HasInjectiveResolutions C] in
/-- The abutment identification is the identification of the abutment of the truncation spectral
object with `(H.shift n)(RF(X[0]))`, followed by `e`. -/
lemma rightDerivedSpectralObjectAbutmentIso_hom (X : C) (n : ℕ)
    (e : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    (F.rightDerivedSpectralObjectAbutmentIso X n e).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso H
          (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) n).hom ≫ e.hom.app X := by
  rfl

omit [HasInjectiveResolutions C] in
/-- The abutment identification commutes with morphisms in `C`. -/
@[reassoc]
lemma rightDerivedSpectralObjectAbutmentIso_hom_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ)
    (e : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    (((F.rightDerivedSpectralObjectFunctor H).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (F.rightDerivedSpectralObjectAbutmentIso Y n e).hom =
    (F.rightDerivedSpectralObjectAbutmentIso X n e).hom ≫ Ψ.map f := by
  have h₁ := TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality H
    (F.rightDerivedFunctor.map ((singleFunctor C 0).map f)) (n : ℤ)
  have h₂ := e.hom.naturality f
  simp only [Functor.comp_map] at h₂
  simp only [rightDerivedSpectralObjectAbutmentIso_hom, rightDerivedSpectralObjectFunctor,
    Functor.comp_map, Category.assoc]
  rw [reassoc_of% h₁, h₂]

end CategoryTheory.Functor
