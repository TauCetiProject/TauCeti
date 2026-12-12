/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.ComplexPullback
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.HigherDirectImage
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.Spec
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Finite projective cohomology models for proper families

For a quasi-compact separated family over a Noetherian affine base, one bounded
complex of finite projective modules computes the higher direct images of
quasi-coherent, base-flat coefficients with finite cohomology after arbitrary
Cartesian base change. Properness supplies finiteness of cohomology for finitely
presented coefficients over a Noetherian base.
The complex comes from `exists_finite_projective_complex_cohomology_pullback`;
the sheaf-valued Čech comparison upgrades that result to higher direct images.
The comparison is an existence statement for each square and degree separately.
It gives no compatibility with canonical base-change maps or their composition.

## References

* D. Mumford, *Abelian Varieties*, §5.
* [The Stacks Project, Lemma 0B91](https://stacks.math.columbia.edu/tag/0B91).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory ComplexShape Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

/-- For each Cartesian square and degree, the homology of the termwise pullback of the
associated sheaf complex is isomorphic to the corresponding higher direct image.
The existence of these isomorphisms is asserted independently of any compatibility
with base-change maps or across successive base changes. -/
def CochainComplex.ComputesHigherDirectImages {A : CommRingCat.{u}} {X : Scheme.{u}}
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (f : X ⟶ Spec A) (M : X.Modules) : Prop :=
  ∀ {X' S' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ Spec A},
    IsPullback g' f' f g → ∀ n : ℕ, Nonempty
      ((((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
        (Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).obj K).homology (n : ℤ) ≅
        (f'.higherDirectImage n).obj ((Scheme.Modules.pullback g').obj M))

/-- A comparison isomorphism for each Cartesian square and degree supplies a cohomology model. -/
theorem CochainComplex.ComputesHigherDirectImages.of_nonempty_iso
    {A : CommRingCat.{u}} {X : Scheme.{u}} {K : CochainComplex (ModuleCat.{u} A) ℤ}
    {f : X ⟶ Spec A} {M : X.Modules}
    (h : ∀ {X' S' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ Spec A},
      IsPullback g' f' f g → ∀ n : ℕ, Nonempty
        ((((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
          (Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).obj K).homology (n : ℤ) ≅
          (f'.higherDirectImage n).obj ((Scheme.Modules.pullback g').obj M))) :
    K.ComputesHigherDirectImages f M :=
  h

/-- A cohomology model gives an isomorphism for a specified Cartesian square and degree. -/
theorem CochainComplex.ComputesHigherDirectImages.nonempty_iso
    {A : CommRingCat.{u}} {X X' S' : Scheme.{u}} {K : CochainComplex (ModuleCat.{u} A) ℤ}
    {f : X ⟶ Spec A} {M : X.Modules} (h : K.ComputesHigherDirectImages f M)
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ Spec A} (H : IsPullback g' f' f g) (n : ℕ) :
    Nonempty ((((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
      (Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).obj K).homology (n : ℤ) ≅
      (f'.higherDirectImage n).obj ((Scheme.Modules.pullback g').obj M)) :=
  h H n

/-- Extending scalars in a higher direct image model gives a model for the
base-changed scheme and coefficients. -/
theorem CochainComplex.ComputesHigherDirectImages.extendScalars
    {A B : CommRingCat.{u}} {X Y : Scheme.{u}} {f : X ⟶ Spec A} {p : Y ⟶ Spec B}
    {M : X.Modules} {K : CochainComplex (ModuleCat.{u} A) ℤ}
    (h : K.ComputesHigherDirectImages f M) (φ : A ⟶ B) {i : Y ⟶ X}
    (H : IsPullback i p f (Spec.map φ)) :
    CochainComplex.ComputesHigherDirectImages
      (((ModuleCat.extendScalars φ.hom).mapHomologicalComplex (.up ℤ)).obj K)
      p ((Scheme.Modules.pullback i).obj M) := by
  apply CochainComplex.ComputesHigherDirectImages.of_nonempty_iso
  intro X' S' g' f' g H' n
  obtain ⟨e⟩ := h.nonempty_iso (H'.paste_horiz H) n
  let T := tilde.functor A
  let G := Scheme.Modules.pullback g
  let e₀ := (Functor.mapHomologicalComplexCompIso
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ) (.up ℤ)).app K
  let e₁ := (Functor.mapHomologicalComplexCompIso
    (pullbackComp g (Spec.map φ)) (.up ℤ)).app ((T.mapHomologicalComplex (.up ℤ)).obj K)
  exact ⟨HomologicalComplex.homologyMapIso
    ((G.mapHomologicalComplex (.up ℤ)).mapIso e₀.symm ≪≫ e₁) n ≪≫ e ≪≫
    (f'.higherDirectImage n).mapIso ((pullbackComp g' i).app M).symm⟩

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- For a finite affine-intersection cover of a separated scheme over `Spec R`,
the degree-`n` homology of the pulled-back tilde Čech complex identifies with the
higher direct image of the pulled-back module in the given Cartesian square. -/
def homologyPullbackTildeCechComplexIsoHigherDirectImage {X X' S' : Scheme.{u}}
    [X.Over (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ Spec (.of R)}
    (H : IsPullback g' f' (X ↘ Spec (.of R)) g) (n : ℕ) :
    ((((tilde.functor (.of R)).mapHomologicalComplex (.up ℤ) ⋙
      (Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).obj
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).extend
          embeddingUpNat)).homology (n : ℤ)) ≅
      (f'.higherDirectImage n).obj ((Scheme.Modules.pullback g').obj M) := by
  let f := X ↘ Spec (.of R)
  let T := tilde.functor (.of R)
  let G := Scheme.Modules.pullback g
  let M' := (Scheme.Modules.pullback g').obj M
  let U' (i : ι) := g' ⁻¹ᵁ U i
  let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
  let D := ((pushforward f).mapHomologicalComplex (.up ℕ)).obj ((cechSheafComplexFunctor U).obj M)
  let D' := ((pushforward f').mapHomologicalComplex (.up ℕ)).obj
    ((cechSheafComplexFunctor U').obj M')
  have hAff (s : Finset ι) (hs : s.Nonempty) : IsAffineHom ((s.inf U).ι ≫ f) := by
    have : IsAffine (s.inf U).toScheme := hU s hs
    infer_instance
  have : IsIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U) :=
    isIso_cechSheafComplexPushforwardBaseChange H M U hAff
  have hU' (i : ι) : IsAffineHom ((U' i).ι ≫ f') := by
    have : IsAffineHom ((U i).ι ≫ f) := by
      have h := hAff {i} (Finset.singleton_nonempty i)
      rw [Finset.inf_singleton] at h
      exact h
    exact MorphismProperty.of_isPullback (H.restrictSource (U i)) inferInstance
  have hcover' : ⨆ i, U' i = ⊤ := by
    simp only [U', ← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]
  have : IsSeparated f' := MorphismProperty.of_isPullback (P := @IsSeparated) H inferInstance
  let e := HomologicalComplex.mapExtendIso T C embeddingUpNat ≪≫
    (embeddingUpNat.extendFunctor _).mapIso (tildeCechComplexIso R U M hU)
  let b := (G.mapHomologicalComplex (.up ℤ)).mapIso e ≪≫
    HomologicalComplex.mapExtendIso G D embeddingUpNat ≪≫
    (embeddingUpNat.extendFunctor _).mapIso
      (asIso (cechSheafComplexPushforwardBaseChange H.toCommSq M U))
  exact HomologicalComplex.homologyMapIso b (n : ℤ) ≪≫
    HomologicalComplex.extendHomologyIso D' embeddingUpNat (embeddingUpNat_f n) ≪≫
    (higherDirectImageIsoHomologyPushforwardCechSheafComplex U' f' hU' hcover' M' n).symm

/-- For a quasi-compact separated family over a Noetherian affine base, a quasi-coherent,
base-flat module with finite cohomology has a bounded finite projective complex computing its
higher direct images after arbitrary base change. -/
theorem exists_finite_projective_complex_higherDirectImage [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [CompactSpace X]
    [IsSeparated (X ↘ Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent]
    (hflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfinite : ∀ n : ℕ, Module.Finite R (Cohomology M n)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ),
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE b ∧
        (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
        P.ComputesHigherDirectImages (X ↘ Spec (.of R)) M := by
  let f := X ↘ Spec (.of R)
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, ψ, hP₀, hP₁, hP, _, hψ, _⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hflat hfinite
  let A := (sectionsBasePresheafFunctor R).obj M
  let C := (cechComplexFunctor U).obj A
  let E := ((strictMonoCechComplexHomotopyEquiv U A).symm).extend embeddingUpNat
  let χ : P ⟶ C.extend embeddingUpNat := ψ ≫ E.hom
  have hχ (B : CommRingCat.{u}) (r : CommRingCat.of R ⟶ B) :
      QuasiIso (((ModuleCat.extendScalars r.hom).mapHomologicalComplex (.up ℤ)).map χ) := by
    let F := ModuleCat.extendScalars r.hom
    have := hψ B r.hom
    have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map E.hom) :=
      (F.mapHomotopyEquiv E).quasiIso_hom
    rw [Functor.map_comp]
    exact quasiIso_comp _ _
  refine ⟨P, Nat.card ι - 1, hP₀, hP₁, hP, ?_⟩
  apply CochainComplex.ComputesHigherDirectImages.of_nonempty_iso
  intro X' S' g' f' g H n
  let F := (tilde.functor (.of R)).mapHomologicalComplex (.up ℤ) ⋙
    (Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)
  have hmap : QuasiIso (F.map χ) :=
    quasiIso_pullback_tilde_of_quasiIso_extendScalars (R := .of R) χ hχ g
  let e := homologyPullbackTildeCechComplexIsoHigherDirectImage M U hU hcover H n
  exact ⟨isoOfQuasiIsoAt (F.map χ) (n : ℤ) ≪≫ e⟩

/-- For a proper family over a Noetherian affine base, a finitely presented, base-flat
module has a bounded finite projective complex computing its higher direct images after
arbitrary base change. -/
theorem exists_finite_projective_complex_higherDirectImage_of_isProper [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsFinitePresentation]
    (hflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ),
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE b ∧
        (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
        P.ComputesHigherDirectImages (X ↘ Spec (.of R)) M := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  exact exists_finite_projective_complex_higherDirectImage M hflat
    (finite_cohomology_of_isProper R M)

end TauCeti.AlgebraicGeometry
