/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.SpectralObject
public import TauCeti.Algebra.Homology.SpectralObject.Edge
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

For an additive functor `G : D ⥤ E` and any complex `L` in `D(D)`, the truncations of `L` under
`H⁰ ∘ RG` give the hypercohomology spectral sequence

`E₂^{p,q} = RᵖG(Hᵠ(L)) ⇒ H^{p+q}(RG(L))`

(`CategoryTheory.Functor.rightHyperderivedSpectralSequence`), natural in `L`, which strongly
converges for `L ≥ a` (`rightHyperderivedSpectralSequenceStrongConvergence`) and is first quadrant
when `L ≥ 0`. Its terms with `p < 0` vanish
(`TStructure.isZero_mapHomologicalFunctor_spectralObject_spectralSequence_page_two_X_of_add_le`),
and its abutment in degree `n` is `Hⁿ(RG(L))`
(`CategoryTheory.Functor.rightHyperderivedSpectralObjectAbutmentIso`).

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
* `map_toRightDerivedZero_app_comp_rightDerivedSpectralSequenceSecondPageXIso_inv_comp`: the
  edge morphism `E₂^{n,0} ↠ E_∞^{n,0} ↪ (H.shift n)(RF(X[0]))` from the bottom row, read
  through `Φ(F(X)) ⟶ Φ(R⁰F(X)) ≅ E₂^{n,0}`, is `H.shift n` applied to the comparison
  `F(X)[0] ⟶ RF(X[0])`.
* `CategoryTheory.Functor.isZero_rightDerivedSpectralSequence_page_two_X`: when the spectral object
  is first quadrant, `E₂^{p,q}` vanishes when `RᵠF(X)` does. So the spectral sequence collapses
  onto its bottom row when the `RᵠF(X)` vanish for `q > 0`: it degenerates at `E₂`
  (`CategoryTheory.Functor.rightDerivedSpectralSequence_degeneratesAt_two`), and in total degree
  `n` both halves of the edge morphism `E₂^{n,0} ↠ E_∞^{n,0} ↪ (H.shift n)(RF(X[0]))` are
  isomorphisms as soon as `RᵠF(X) = 0` for `0 < q ≤ n`
  (`CategoryTheory.Functor.isIso_rightDerivedSpectralObject_spectralSequencePageXToEInfty`, which
  only needs `0 < q < n`, and
  `CategoryTheory.Functor.isIso_rightDerivedSpectralObject_EInftyToAbutment`).
* `CategoryTheory.Functor.rightHyperderivedSpectralSequence`: the hypercohomology spectral
  sequence `RᵖG(Hᵠ(L)) ⇒ H^{p+q}(RG(L))` of a complex `L`, with
  `rightHyperderivedSpectralSequenceStrongConvergence` for `L ≥ a`, the page-two terms in
  `rightHyperderivedSpectralSequenceSecondPageXIso` and the abutment `Hⁿ(RG(L))` in
  `rightHyperderivedSpectralObjectAbutmentIso`, both natural in `L`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 5.7 (hyperhomology), for the hypercohomology spectral sequence of a bounded below
  complex.
-/

public section

open CategoryTheory DerivedCategory Triangulated Abelian.SpectralObject Limits

universe w w' w'' v v' v'' u u' u''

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
    (F.rightDerivedSpectralObjectAbutmentIso X n e).hom ≫ Ψ.map f :=
  TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso_trans_hom_naturality H
    (L := singleFunctor C 0 ⋙ F.rightDerivedFunctor) f n e

section Edge

attribute [local instance] isGE_rightDerivedFunctor_obj_singleFunctor_obj

/-- The map `F(X)[0] ⟶ R⁰F(X)[0] ≅ H⁰(RF(X[0]))[0] ≅ τ_{≥0} τ_{<1} RF(X[0]) ≅ τ_{<1} RF(X[0])`,
followed by `τ_{<1} RF(X[0]) ⟶ RF(X[0])`, is the comparison `F(X)[0] ⟶ RF(X[0])`. -/
private lemma singleFunctor_map_comp_truncLTι (X : C) :
    (singleFunctor D 0).map
        (F.toRightDerivedZero.app X ≫ (F.rightDerivedFunctorHomologyIso 0).inv.app X) ≫
      (truncGETruncLTIsoSingleFunctor
        (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0).inv ≫
      CategoryTheory.inv ((TStructure.t.truncGEπ 0).app
        ((TStructure.t.truncLT 1).obj (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)))) ≫
      (TStructure.t.truncLTι 1).app (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) =
    (F.rightDerivedFunctorSingleUnit 0).app X := by
  let u := (F.rightDerivedFunctorSingleUnit 0).app X
  have : TStructure.t.IsLE ((F ⋙ singleFunctor D 0).obj X) 0 :=
    inferInstanceAs (((singleFunctor D 0).obj (F.obj X)).IsLE 0)
  have hE : (singleFunctor D 0).map
      (F.toRightDerivedZero.app X ≫ (F.rightDerivedFunctorHomologyIso 0).inv.app X) =
      TStructure.t.liftTruncLT u 0 1 (by simp) ≫
        (TStructure.t.truncGEπ 0).app
          ((TStructure.t.truncLT 1).obj (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X))) ≫
        (truncGETruncLTIsoSingleFunctor
          (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0).hom := by
    -- Both are morphisms from `F(X)[0]`, which is `≤ 0`, to an object placed in degree `0`, so
    -- they are determined by the maps they induce on `H⁰`.
    apply hom_ext_of_isLE_of_isGE (q := 0)
    rw [← cancel_mono ((singleFunctorCompHomologyFunctorIso D 0).hom.app _)]
    have h := (singleFunctorCompHomologyFunctorIso D 0).hom.naturality
      (F.toRightDerivedZero.app X ≫ (F.rightDerivedFunctorHomologyIso 0).inv.app X)
    simp only [Functor.comp_map, Functor.id_map] at h
    rw [h, toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit]
    simp only [Category.assoc, Iso.hom_inv_id_app, Functor.map_comp]
    -- `erw` identifies the cohomology objects `H⁰(RF(X[0]))` written through `(0 : ℕ)` and
    -- `(0 : ℤ)`, and the truncation `τ_{<0+1}` with `τ_{<1}`.
    erw [homologyFunctor_map_truncGETruncLTIsoSingleFunctor_hom,
      homologyFunctor_map_truncGEπ_app_comp_homologyTruncGETruncLTIso_hom, ← Functor.map_comp,
      TStructure.t.liftTruncLT_ι, Iso.hom_inv_id_app_assoc, Category.comp_id]
  rw [hE]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  exact TStructure.t.liftTruncLT_ι u 0 1 _

/-- **The bottom edge morphism of the spectral sequence of a right derived functor.** In total
degree `n`, the edge morphism `E₂^{n,0} ↠ E_∞^{n,0} ↪ (H.shift n)(RF(X[0]))` from the bottom row,
from which all outgoing differentials vanish since `RF(X[0])` lies in `D^{≥0}`, read through the
identification `Φ(F(X)) ⟶ Φ(R⁰F(X)) ≅ E₂^{n,0}` given by `F(X) ⟶ R⁰F(X)` and by
`rightDerivedSpectralSequenceSecondPageXIso`, and through the identification of the abutment with
`Ψ(X)`, is `H.shift n` applied to the comparison `F(X)[0] ⟶ RF(X[0])`. -/
theorem map_toRightDerivedZero_app_comp_rightDerivedSpectralSequenceSecondPageXIso_inv_comp
    (X : C) (n : ℕ) (e : singleFunctor D 0 ⋙ H.shift (n : ℤ) ≅ Φ)
    (eΨ : singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ H.shift (n : ℤ) ≅ Ψ) :
    Φ.map (F.toRightDerivedZero.app X) ≫
      (F.rightDerivedSpectralSequenceSecondPageXIso X n 0 e).inv ≫
      (F.rightDerivedSpectralObject H X).spectralSequencePageXToEInfty 2 le_rfl
        ((n : ℤ), ((0 : ℕ) : ℤ)) n rfl
        (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H _ (a := 0) _ _
          (by simp)) ≫
      (F.rightDerivedSpectralObject H X).EInftyToAbutment ((0 : ℕ) : ℤ) n
        (Abelian.SpectralObject.isZero_abutmentFiltration _
          (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H _ (a := 0) _ _
            le_rfl)) ≫
      (F.rightDerivedSpectralObjectAbutmentIso X n eΨ).hom =
    e.inv.app (F.obj X) ≫ (H.shift (n : ℤ)).map ((F.rightDerivedFunctorSingleUnit 0).app X) ≫
      eΨ.hom.app X := by
  have he := e.inv.naturality (F.toRightDerivedZero.app X)
  simp only [Functor.comp_map] at he
  rw [rightDerivedSpectralObjectAbutmentIso_hom]
  simp only [rightDerivedSpectralSequenceSecondPageXIso, Iso.trans_inv, Iso.app_inv,
    Functor.mapIso_inv, Category.assoc]
  rw [reassoc_of% he]
  congr 1
  -- The first page is that of the truncation spectral object at `(n, (0 : ℕ))`; `erw` matches
  -- it with the bottom row `(n, (0 : ℤ))` of `DerivedCategory.spectralSequenceFirstPageXIso`.
  erw [DerivedCategory.spectralSequenceFirstPageXIso_inv_comp_EInftyToAbutment_assoc]
  simp only [← Functor.map_comp_assoc]
  rw [F.singleFunctor_map_comp_truncLTι X]

end Edge

section FirstQuadrant

/-! ### Collapse onto the bottom row -/

variable (H) (X : C) [(F.rightDerivedSpectralObject H X).IsFirstQuadrant]

/-- **`E₂^{p,q}` vanishes with `RᵠF(X)`.** When the spectral object of the truncations of
`RF(X[0])` under `H` is first quadrant, the term `E₂^{p,q} = (H.shift p)(RᵠF(X)[0])` of its
spectral sequence vanishes when `RᵠF(X)` does, for all integers `p` and `q`. For `q < 0` the
hypothesis is about `R⁰F(X)`, through `Int.toNat`, but then `E₂^{p,q}` vanishes anyway. -/
lemma isZero_rightDerivedSpectralSequence_page_two_X (p q : ℤ)
    (h : IsZero ((F.rightDerived q.toNat).obj X)) :
    IsZero (((F.rightDerivedSpectralSequence H X).page 2).X (p, q)) := by
  by_cases hpq : p < 0 ∨ q < 0
  · exact (F.rightDerivedSpectralObject H X).isZero_spectralSequence_page_X_of_isFirstQuadrant 2
      le_rfl _ hpq
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by lia)
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by lia)
  rw [Int.toNat_natCast] at h
  exact ((singleFunctor D 0 ⋙ H.shift (p : ℤ)).map_isZero h).of_iso
    (F.rightDerivedSpectralSequenceSecondPageXIso X p q (Iso.refl _))

/-- **Degeneration at `E₂`.** If `RᵠF(X)` vanishes for all `q > 0`, the spectral sequence of the
truncations of `RF(X[0])` under `H`, when first quadrant, degenerates at `E₂`: it is concentrated
on the bottom row, and all its differentials from the page `2` on vanish. -/
theorem rightDerivedSpectralSequence_degeneratesAt_two
    (hF : ∀ q : ℕ, 0 < q → IsZero ((F.rightDerived q).obj X)) :
    (F.rightDerivedSpectralSequence H X).DegeneratesAt 2 :=
  (F.rightDerivedSpectralObject H X).spectralSequence_degeneratesAt_two_of_isFirstQuadrant
    fun pq hq ↦ F.isZero_rightDerivedSpectralSequence_page_two_X H X pq.1 pq.2 (hF _ (by lia))

/-- **No differential reaches `E₂^{n,0}`.** If `RᵠF(X)` vanishes for `0 < q < n`, the epimorphism
`E₂^{n,0} ↠ E_∞^{n,0}` of the spectral sequence of the truncations of `RF(X[0])` under `H`, when
first quadrant, is an isomorphism. -/
theorem isIso_rightDerivedSpectralObject_spectralSequencePageXToEInfty (n : ℕ)
    (hF : ∀ q : ℕ, 0 < q → q < n → IsZero ((F.rightDerived q).obj X)) :
    IsIso ((F.rightDerivedSpectralObject H X).spectralSequencePageXToEInfty 2 le_rfl ((n : ℤ), 0)
      n (add_zero _).symm ((F.rightDerivedSpectralObject H X).isZero₁_of_isFirstQuadrant _ _ _
        (by simp) _)) :=
  (F.rightDerivedSpectralObject H X).isIso_spectralSequencePageXToEInfty_of_isFirstQuadrant n
    fun q hq hqn ↦ F.isZero_rightDerivedSpectralSequence_page_two_X H X _ q
      (hF _ (by lia) (by lia))

/-- **`E_∞^{n,0}` is the whole abutment.** If `RᵠF(X)` vanishes for `0 < q ≤ n`, the edge map
`E_∞^{n,0} ↪ (H.shift n)(RF(X[0]))` from the bottom row of the spectral sequence of the truncations
of `RF(X[0])` under `H`, when first quadrant, into its abutment is an isomorphism. -/
theorem isIso_rightDerivedSpectralObject_EInftyToAbutment (n : ℕ)
    (hF : ∀ q : ℕ, 0 < q → q ≤ n → IsZero ((F.rightDerived q).obj X)) :
    IsIso ((F.rightDerivedSpectralObject H X).EInftyToAbutment 0 n
      ((F.rightDerivedSpectralObject H X).isZero_abutmentFiltration
        ((F.rightDerivedSpectralObject H X).isZero₁_of_isFirstQuadrant _ _ _ le_rfl _))) :=
  (F.rightDerivedSpectralObject H X).isIso_EInftyToAbutment_of_isFirstQuadrant n
    fun q hq hqn ↦ F.isZero_rightDerivedSpectralSequence_page_two_X H X _ q
      (hF _ (by lia) (by lia))

end FirstQuadrant

/-! ### The hypercohomology spectral sequence of a complex -/

section Hyperderived

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
  [HasInjectiveResolutions D] [EnoughInjectives D] [TauCeti.HasKInjectiveResolutions D]
  (G : D ⥤ E) [G.Additive]

/-- The spectral object of the truncations of a complex `L` in `D(D)` under `H⁰ ∘ RG`, as a
functor of `L`. -/
noncomputable abbrev rightHyperderivedSpectralObjectFunctor :
    DerivedCategory D ⥤ Abelian.SpectralObject E EInt :=
  TStructure.t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (G.rightDerivedFunctor ⋙ homologyFunctor E 0) EInt

/-- The spectral object of the truncations of a complex `L` in `D(D)` under `H⁰ ∘ RG`. -/
noncomputable abbrev rightHyperderivedSpectralObject (L : DerivedCategory D) :
    Abelian.SpectralObject E EInt :=
  G.rightHyperderivedSpectralObjectFunctor.obj L

/-- The hypercohomology spectral sequence `E₂^{p,q} = RᵖG(Hᵠ(L)) ⇒ H^{p+q}(RG(L))` of a complex
`L` in `D(D)`. -/
noncomputable abbrev rightHyperderivedSpectralSequence (L : DerivedCategory D) :=
  (G.rightHyperderivedSpectralObject L).spectralSequence coreE₂Cohomological

omit [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- For `L ≥ 0` the spectral object of the truncations of `L` under `H⁰ ∘ RG` is first quadrant,
as `H⁰ ∘ RG` vanishes on `D^{≥1}`. -/
instance (L : DerivedCategory D) [L.IsGE 0] :
    (G.rightHyperderivedSpectralObject L).IsFirstQuadrant :=
  have : TStructure.t.IsGE L 0 := ‹L.IsGE 0›
  TStructure.t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _
    G.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE L

omit [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- **Strong convergence for a complex bounded below.** For `L ≥ a`, the hypercohomology
spectral sequence of `G` on `L` strongly converges in every total degree `n` to the finite
filtration of `H^n(RG(L))` defined by the truncations of `L`. -/
noncomputable def rightHyperderivedSpectralSequenceStrongConvergence (L : DerivedCategory D)
    (a : ℤ) [L.IsGE a] :
    (G.rightHyperderivedSpectralSequence L).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (G.rightHyperderivedSpectralObject L).filteredAbutment :=
  have : TStructure.t.IsGE L a := ‹L.IsGE a›
  (G.rightHyperderivedSpectralObject L).strongConvergenceOfHasConvergenceBounds Set.univ
    fun n _ ↦ ⟨_, _, TStructure.t.hasConvergenceBounds_mapHomologicalFunctor_spectralObject _
      G.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE L (a := a) n⟩

omit [HasInjectiveResolutions D] in
/-- The comparison `E_∞^{p,q} ≅ gr^p H^{p+q}(RG(L))` of
`rightHyperderivedSpectralSequenceStrongConvergence` is the limit-page identification of any
convergence bounds in total degree `p + q`; in particular it does not depend on the lower bound
`a` of `L`. -/
theorem rightHyperderivedSpectralSequenceStrongConvergence_comparison (L : DerivedCategory D)
    (a : ℤ) [L.IsGE a] (pq : ℤ × ℤ) {a' b' : ℤ}
    (hab : (G.rightHyperderivedSpectralObject L).HasConvergenceBounds (pq.1 + pq.2) a' b') :
    (G.rightHyperderivedSpectralSequenceStrongConvergence L a).comparison pq (Set.mem_univ _) =
      hab.limitPageIsoGr pq rfl :=
  (G.rightHyperderivedSpectralObject L).strongConvergenceOfHasConvergenceBounds_comparison _ _
    pq _ hab

omit [EnoughInjectives D] in
/-- The degree `p, q` term on page `2` of the hypercohomology spectral sequence of `G` on a
complex `L` is `RᵖG(Hᵠ(L))`. The `p`th shift of `H⁰ ∘ RG` (for the composite shift sequence) is
`RG ⋙ homologyFunctor E p`, so `rightDerivedFunctorHomologyIso` identifies it with `RᵖG` on
objects in degree `0`. Only `p ≥ 0` is needed, the terms with `p < 0` vanishing
(`TStructure.isZero_mapHomologicalFunctor_spectralObject_spectralSequence_page_two_X_of_add_le`),
while `q` ranges over the integers since `L` need not lie in `D^{≥0}`. -/
noncomputable def rightHyperderivedSpectralSequenceSecondPageXIso (L : DerivedCategory D)
    (p : ℕ) (q : ℤ) :
    ((G.rightHyperderivedSpectralSequence L).page 2).X (p, q) ≅
      (G.rightDerived p).obj ((homologyFunctor D q).obj L) :=
  spectralSequenceFirstPageXIso (G.rightDerivedFunctor ⋙ homologyFunctor E 0) L p q ≪≫
    (G.rightDerivedFunctorHomologyIso p).app _

omit [EnoughInjectives D] in
/-- The page-two identification of the hypercohomology spectral sequence is the page-two term of
the truncation spectral object of `L`, followed by the identification `Hᵖ(RG(M[0])) ≅ RᵖG(M)`. -/
lemma rightHyperderivedSpectralSequenceSecondPageXIso_hom (L : DerivedCategory D) (p : ℕ)
    (q : ℤ) :
    (G.rightHyperderivedSpectralSequenceSecondPageXIso L p q).hom =
      (spectralSequenceFirstPageXIso (G.rightDerivedFunctor ⋙ homologyFunctor E 0) L p q).hom ≫
        (G.rightDerivedFunctorHomologyIso p).hom.app _ :=
  (rfl)

omit [EnoughInjectives D] in
/-- The page-two identification of the hypercohomology spectral sequence commutes with morphisms
in `D(D)`. -/
@[reassoc]
lemma rightHyperderivedSpectralSequenceSecondPageXIso_hom_naturality
    {L L' : DerivedCategory D} (f : L ⟶ L') (p : ℕ) (q : ℤ) :
    spectralSequencePageXMap coreE₂Cohomological
        (G.rightHyperderivedSpectralObjectFunctor.map f) 2 le_rfl (p, q) ≫
        (G.rightHyperderivedSpectralSequenceSecondPageXIso L' p q).hom =
      (G.rightHyperderivedSpectralSequenceSecondPageXIso L p q).hom ≫
        (G.rightDerived p).map ((homologyFunctor D q).map f) :=
  spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_trans_hom
    (G.rightDerivedFunctor ⋙ homologyFunctor E 0) f p q (G.rightDerivedFunctorHomologyIso p)

omit [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- The abutment in degree `n` of the hypercohomology spectral sequence of `G` on a complex `L` is
`Hⁿ(RG(L))`. The `n`th shift of `H⁰ ∘ RG` (for the composite shift sequence) is
`RG ⋙ homologyFunctor E n`, so this is the identification of the abutment of the truncation
spectral object of `L` with `(H⁰ ∘ RG).shift n (L)`. -/
noncomputable def rightHyperderivedSpectralObjectAbutmentIso (L : DerivedCategory D) (n : ℤ) :
    (G.rightHyperderivedSpectralObject L).abutment n ≅
      (homologyFunctor E n).obj (G.rightDerivedFunctor.obj L) :=
  TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
    (G.rightDerivedFunctor ⋙ homologyFunctor E 0) L n

omit [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- The abutment identification of the hypercohomology spectral sequence is the identification of
the abutment of the truncation spectral object of `L` with `(H⁰ ∘ RG).shift n (L)`. -/
lemma rightHyperderivedSpectralObjectAbutmentIso_hom (L : DerivedCategory D) (n : ℤ) :
    (G.rightHyperderivedSpectralObjectAbutmentIso L n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
        (G.rightDerivedFunctor ⋙ homologyFunctor E 0) L n).hom :=
  (rfl)

omit [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- The abutment identification of the hypercohomology spectral sequence commutes with morphisms
in `D(D)`. -/
@[reassoc]
lemma rightHyperderivedSpectralObjectAbutmentIso_hom_naturality {L L' : DerivedCategory D}
    (f : L ⟶ L') (n : ℤ) :
    ((G.rightHyperderivedSpectralObjectFunctor.map f).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (G.rightHyperderivedSpectralObjectAbutmentIso L' n).hom =
    (G.rightHyperderivedSpectralObjectAbutmentIso L n).hom ≫
      (homologyFunctor E n).map (G.rightDerivedFunctor.map f) :=
  TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality
    (G.rightDerivedFunctor ⋙ homologyFunctor E 0) f n

end Hyperderived

end CategoryTheory.Functor
