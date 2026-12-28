/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Sections of finite morphisms

For a finite morphism `f : X ⟶ Spec R`, the global sections `Γ(X, ⊤)` form a finite
`R`-module. `AlgebraicGeometry.Scheme.Hom.moduleFinite_appTop` states this for an existing
`R`-algebra structure compatible with the map of global sections. It transports Mathlib's
`Scheme.Hom.finite_appTop` across the canonical isomorphism `R ≅ Γ(Spec R, ⊤)`. When `R` has
finitely many maximal ideals, `Γ(X, ⊤)` therefore also has finitely many maximal ideals
(`AlgebraicGeometry.Scheme.Hom.finite_maximalSpectrum_appTop`).

This finiteness is used to compute the rank of a finite morphism over a field as the dimension
of its global sections.

A scheme finite over `Spec R` is the spectrum of a finite `R`-algebra, flat over `R` when the
morphism is flat (`AlgebraicGeometry.Scheme.Hom.exists_iso_Spec_of_isFinite`), and the
isomorphism can be taken in `Over (Spec R)` (`AlgebraicGeometry.exists_overIso_Spec_of_isFinite`).
So is the fibre `X ×_Y Spec R` of a finite morphism `X ⟶ Y` over any `Spec R ⟶ Y`
(`AlgebraicGeometry.Scheme.Hom.exists_iso_Spec_pullback_of_isFinite`), for instance over the
identity section of a group scheme over `Spec R`.

For a finite flat morphism `g : Z ⟶ Y` over an affine scheme `Y` whose global sections form a local
ring, `Γ(Z, ⊤)` is free over `Γ(Y, ⊤)` (`AlgebraicGeometry.Scheme.Hom.free_appTop`), with no
finite-presentation assumption. If `g : Y ⟶ S` is finite, flat and locally of finite presentation
(finite locally free), its sections `Γ(Y, g⁻¹ U)` over an affine open `U` of `S` form a projective
`Γ(S, U)`-module (`AlgebraicGeometry.Scheme.Hom.projective_app`), and restriction to a smaller
affine open is a base change of finite projective algebras
(`AlgebraicGeometry.Scheme.Hom.isPushout_and_projective_app_restrict`).

Finite, locally finite type and locally finitely presented morphisms each respect isomorphisms
(`TauCeti.isFinite_respectsIso`, `TauCeti.locallyOfFiniteType_respectsIso` and
`TauCeti.locallyOfFinitePresentation_respectsIso`; for flat morphisms this is
`TauCeti.flat_respectsIso` in `TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic`),
and hence transfer from a closed immersion composite `i ≫ f` to `i.ker.subschemeι ≫ f`
(`AlgebraicGeometry.Scheme.Hom.isFinite_ker_subschemeι_comp`,
`AlgebraicGeometry.Scheme.Hom.flat_ker_subschemeι_comp`,
`AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_ker_subschemeι_comp`).
When the composite is finite and flat, the rank is preserved as well
(`AlgebraicGeometry.Scheme.Hom.finrank_ker_subschemeι_comp`).

The instance stating that finiteness of a morphism is local on the target
(`AlgebraicGeometry.isZariskiLocalAtTarget_isFinite`) is in
`TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal`.

## References

* The statement of `AlgebraicGeometry.Scheme.Hom.exists_iso_Spec_pullback_of_isFinite` follows
  the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.Variety.exists_finite_kernel_ring`).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The spectrum of a module-finite `R`-algebra is finite over `Spec R`. -/
instance isFinite_SpecMap_algebraMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- A finite morphism to the spectrum of a commutative ring has module-finite global sections,
for any `R`-algebra structure on `Γ(X, ⊤)` given by the map of global sections. -/
theorem Scheme.Hom.moduleFinite_appTop {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsFinite f] [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) :
    Module.Finite R Γ(X, ⊤) := by
  rw [← RingHom.finite_algebraMap, hf]
  exact (RingHom.finite_respectsIso.cancel_left_isIso _ _).mpr f.finite_appTop

/-- A scheme finite over `Spec R` is the spectrum of a finite `R`-algebra, which is flat over `R`
when the morphism is flat: there are a finite ring homomorphism `φ : R ⟶ A` and an isomorphism
`X ≅ Spec A` under which `g` becomes `Spec.map φ`. -/
theorem Scheme.Hom.exists_iso_Spec_of_isFinite {R : CommRingCat.{u}} {X : Scheme.{u}}
    (g : X ⟶ Spec R) [IsFinite g] :
    ∃ (A : CommRingCat.{u}) (φ : R ⟶ A) (e : X ≅ Spec A),
      e.hom ≫ Spec.map φ = g ∧ φ.hom.Finite ∧ (Flat g → φ.hom.Flat) := by
  have : IsAffine X := isAffine_of_isAffineHom g
  refine ⟨Γ(X, ⊤), (Scheme.ΓSpecIso R).inv ≫ g.appTop, X.isoSpec, ?_,
    (RingHom.finite_respectsIso.cancel_left_isIso _ _).mpr g.finite_appTop,
    fun _ ↦ (RingHom.Flat.respectsIso.cancel_left_isIso _ _).mpr g.flat_appTop⟩
  -- Naturality of `isoSpec` turns the goal into `Spec.map` of `Γ(Spec R, ⊤) ≅ R` and back.
  rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom]
  simp

/-- **A finite scheme over `Spec R` is `Spec` of a finite `R`-algebra, over `Spec R`.** An object
`X` of `Over (Spec R)` with finite structure morphism is isomorphic, in `Over (Spec R)`, to `Spec S`
with `Spec.algebraMap R S`, for a finite `R`-algebra `S`, flat over `R` when `X.hom` is flat. -/
theorem exists_overIso_Spec_of_isFinite {R : Type u} [CommRing R] (X : Over (Spec (.of R)))
    [IsFinite X.hom] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Over.mk (Spec.algebraMap R S) ≅ X),
      Module.Finite R S ∧ (Flat X.hom → Module.Flat R S) := by
  obtain ⟨S, φ, e, he, hfin, hflat⟩ := X.hom.exists_iso_Spec_of_isFinite
  let := φ.hom.toAlgebra
  have hS : Spec.algebraMap R S = Spec.map φ := by
    rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  refine ⟨S, inferInstance, inferInstance, Over.isoMk e.symm ?_, RingHom.finite_algebraMap.mp hfin,
    fun h ↦ RingHom.flat_algebraMap_iff.mp (hflat h)⟩
  rw [Iso.symm_hom, Iso.inv_comp_eq]
  exact he.symm.trans (congrArg (e.hom ≫ ·) hS.symm)

/-- **The fibre of a finite morphism over an affine point.** For a finite morphism `f : X ⟶ Y` and
any `s : Spec R ⟶ Y`, the fibre `X ×_Y Spec R` is `Spec A` for a finite `R`-algebra `A`,
compatibly with the projection to `Spec R`, and `A` is flat over `R` if `f` is flat. For `s` the
identity section `η[B].left` of a group scheme `B` over `Spec R` and `f` a homomorphism, this
fibre is the kernel of `f` (`TauCeti.GroupScheme.isPullback_kernel_left`). -/
theorem Scheme.Hom.exists_iso_Spec_pullback_of_isFinite {R : CommRingCat.{u}} {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] (s : Spec R ⟶ Y) :
    ∃ (A : CommRingCat.{u}) (φ : R ⟶ A) (e : Limits.pullback f s ≅ Spec A),
      e.hom ≫ Spec.map φ = Limits.pullback.snd f s ∧ φ.hom.Finite ∧ (Flat f → φ.hom.Flat) := by
  obtain ⟨A, φ, e, he, hfin, hflat⟩ := (Limits.pullback.snd f s).exists_iso_Spec_of_isFinite
  exact ⟨A, φ, e, he, hfin, fun _ ↦ hflat inferInstance⟩

/-- For a finite morphism `g : Z ⟶ Spec R` over a ring `R` with finitely many maximal ideals, the
coordinate ring `Γ(Z, ⊤)` has finitely many maximal ideals. -/
theorem Scheme.Hom.finite_maximalSpectrum_appTop {R : Type u} [CommRing R]
    [Finite (MaximalSpectrum R)] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of R)) [IsFinite g] :
    Finite (MaximalSpectrum Γ(Z, ⊤)) := by
  let : Algebra R Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra
  have : Module.Finite R Γ(Z, ⊤) := g.moduleFinite_appTop rfl
  exact TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite R

/-- For a finite flat morphism `g : Z ⟶ Y` over an affine scheme `Y` with `Γ(Y, ⊤)` local,
`Γ(Z, ⊤)` is a free `Γ(Y, ⊤)`-module. -/
theorem Scheme.Hom.free_appTop {Z Y : Scheme.{u}} (g : Z ⟶ Y) [IsAffine Y] [IsFinite g] [Flat g]
    [IsLocalRing Γ(Y, ⊤)] : letI := g.appTop.hom.toAlgebra; Module.Free Γ(Y, ⊤) Γ(Z, ⊤) := by
  have : IsAffine Z := isAffine_of_isAffineHom g
  have := g.finite_appTop; have := g.flat_appTop; algebraize [g.appTop.hom]
  exact Module.free_of_flat_of_isLocalRing

/-- The sections of a finite, flat, locally finitely presented morphism `g : Y ⟶ S` over an affine
open `U` of `S` form a projective module over `Γ(S, U)`. -/
theorem Scheme.Hom.projective_app {Y S : Scheme.{u}} (g : Y ⟶ S) [IsFinite g] [Flat g]
    [LocallyOfFinitePresentation g] (U : S.affineOpens) :
    letI := (g.app U).hom.toAlgebra
    Module.Projective Γ(S, U) Γ(Y, g ⁻¹ᵁ U) := by
  have hflat := g.flat_appLE U.property (U.property.preimage g) le_rfl
  have hfp := g.finitePresentation_appLE U.property (U.property.preimage g) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hflat hfp
  have hfin := g.finite_app U U.property
  algebraize [(g.app U).hom]
  have := Module.FinitePresentation.of_finite_of_finitePresentation (R := Γ(S, U))
    (S := Γ(Y, g ⁻¹ᵁ U))
  exact Module.Flat.projective_of_finitePresentation

/-- **Restriction of sections of a finite locally free morphism is a base change.** Let `g : Y ⟶ S`
be finite, flat and locally of finite presentation, and let `W ≤ V` be affine opens of `S`. For the
algebra structures given by `g` and by restriction, `Γ(Y, g ⁻¹ᵁ W)` is the base change of
`Γ(Y, g ⁻¹ᵁ V)` along `Γ(S, V) → Γ(S, W)`, and the algebras over `V` and over `W` are finite
projective. This is the input for the compatibility of norms and traces with restriction. -/
theorem Scheme.Hom.isPushout_and_projective_app_restrict {Y S : Scheme.{u}} (g : Y ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] {V W : S.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hWV : W ≤ V) :
    letI := (g.app V).hom.toAlgebra
    letI := (g.app W).hom.toAlgebra
    letI := (S.presheaf.map (homOfLE hWV).op).hom.toAlgebra
    letI := (Y.presheaf.map (homOfLE (g.preimage_mono hWV)).op).hom.toAlgebra
    letI := (S.presheaf.map (homOfLE hWV).op ≫ g.app W).hom.toAlgebra
    ∃ (_ : IsScalarTower Γ(S, V) Γ(S, W) Γ(Y, g ⁻¹ᵁ W))
      (_ : IsScalarTower Γ(S, V) Γ(Y, g ⁻¹ᵁ V) Γ(Y, g ⁻¹ᵁ W)),
      Algebra.IsPushout Γ(S, V) Γ(S, W) Γ(Y, g ⁻¹ᵁ V) Γ(Y, g ⁻¹ᵁ W) ∧
        (Module.Finite Γ(S, V) Γ(Y, g ⁻¹ᵁ V) ∧
          Module.Projective Γ(S, V) Γ(Y, g ⁻¹ᵁ V)) ∧
        Module.Finite Γ(S, W) Γ(Y, g ⁻¹ᵁ W) ∧
          Module.Projective Γ(S, W) Γ(Y, g ⁻¹ᵁ W) := by
  let := (g.app V).hom.toAlgebra
  let := (g.app W).hom.toAlgebra
  let := (S.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE (g.preimage_mono hWV)).op).hom.toAlgebra
  let := (S.presheaf.map (homOfLE hWV).op ≫ g.app W).hom.toAlgebra
  have h := g.isPushout_app_restrict hV hW hWV
  have h₁ : IsScalarTower Γ(S, V) Γ(S, W) Γ(Y, g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have h₂ : IsScalarTower Γ(S, V) Γ(Y, g ⁻¹ᵁ V) Γ(Y, g ⁻¹ᵁ W) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  exact ⟨h₁, h₂, CommRingCat.isPushout_iff_isPushout.mp h,
    ⟨g.finite_app V hV, g.projective_app ⟨V, hV⟩⟩, g.finite_app W hW, g.projective_app ⟨W, hW⟩⟩

end AlgebraicGeometry

namespace TauCeti

open AlgebraicGeometry

universe u

/-- Finite morphisms of schemes respect isomorphisms. -/
instance isFinite_respectsIso :
    MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) ↦ inferInstance)

/-- Morphisms of schemes locally of finite type respect isomorphisms. -/
instance locallyOfFiniteType_respectsIso :
    MorphismProperty.RespectsIso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) ↦ inferInstance)

/-- Morphisms of schemes locally of finite presentation respect isomorphisms. -/
instance locallyOfFinitePresentation_respectsIso :
    MorphismProperty.RespectsIso
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) ↦ inferInstance)

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {Z X S : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ S) [IsClosedImmersion i]

/-- If `i : Z ⟶ X` is a closed immersion with `i ≫ f` finite, then `V(i.ker) ⟶ S` is finite. -/
instance isFinite_ker_subschemeι_comp [IsFinite (i ≫ f)] : IsFinite (i.ker.subschemeι ≫ f) := by
  rw [← (Iso.inv_comp_eq (asIso i.toImage)).mpr (i.toImage_imageι_assoc f).symm]; infer_instance

/-- If `i : Z ⟶ X` is a closed immersion with `i ≫ f` flat, then `V(i.ker) ⟶ S` is flat. -/
instance flat_ker_subschemeι_comp [Flat (i ≫ f)] : Flat (i.ker.subschemeι ≫ f) := by
  rw [← (Iso.inv_comp_eq (asIso i.toImage)).mpr (i.toImage_imageι_assoc f).symm]; infer_instance

/-- For a closed immersion `i` with `i ≫ f` finite and flat, the closed subscheme cut out by
`i.ker` has the same rank over the base. -/
lemma finrank_ker_subschemeι_comp [Flat (i ≫ f)] [IsFinite (i ≫ f)] :
    (i.ker.subschemeι ≫ f).finrank = (i ≫ f).finrank := by
  calc
    (i.ker.subschemeι ≫ f).finrank =
        (i.toImage ≫ i.ker.subschemeι ≫ f).finrank :=
      (finrank_comp_left_of_isIso i.toImage (i.ker.subschemeι ≫ f)).symm
    _ = (i ≫ f).finrank := congrArg Scheme.Hom.finrank (i.toImage_imageι_assoc f)

/-- If `i : Z ⟶ X` is a closed immersion with `i ≫ f` locally of finite presentation, then
`V(i.ker) ⟶ S` is locally of finite presentation. -/
instance locallyOfFinitePresentation_ker_subschemeι_comp [LocallyOfFinitePresentation (i ≫ f)] :
    LocallyOfFinitePresentation (i.ker.subschemeι ≫ f) := by
  rw [← (Iso.inv_comp_eq (asIso i.toImage)).mpr (i.toImage_imageι_assoc f).symm]; infer_instance

end AlgebraicGeometry.Scheme.Hom
