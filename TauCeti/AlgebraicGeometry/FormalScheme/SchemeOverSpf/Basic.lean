/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Morphism
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Schemes over a formal spectrum

Let `A` be an adic ring and `W` a scheme, regarded as a formal scheme by
`TauCeti.FormalScheme.ofScheme`. A morphism `f : W ⟶ Spf A` has an underlying morphism of schemes
`toSpec f : W ⟶ Spec A`, which determines it and is compatible with composition with morphisms of
schemes. For the thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal of definition `J`, it is the closed
immersion `Spec (A ⧸ J) ⟶ Spec A`. If `W` is quasi-compact, then `f` lives over a
thickening of `Spf A`: for every ideal of definition `I` of `A`, it factors through
`Spec (A ⧸ I ^ n) ⟶ Spf A` for some `n ≥ 1`. Indeed, on a quasi-compact scheme, continuity on affine
opens means that the map on global functions has open kernel, which then contains a power of `I`.
A morphism `g : W ⟶ Spec (A ⧸ J)` is proper exactly when the underlying morphism `W ⟶ Spec A` of its
composite with `Spec (A ⧸ J) ⟶ Spf A` is, so the properness of a factorization of `f` through a
thickening does not depend on the thickening.

## Main definitions

* `TauCeti.FormalScheme.specQuotientι`: the thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal of
  definition `J`, as a morphism of formal schemes.
* `TauCeti.FormalScheme.toSpec`: the morphism of schemes `W ⟶ Spec A` underlying a morphism
  `W ⟶ Spf A` from a scheme.

## Main results

* `TauCeti.FormalScheme.toSpec_injective`: a morphism from a scheme to `Spf A` is determined by
  its underlying morphism of schemes.
* `TauCeti.FormalScheme.mem_range_toSpec_iff`: the morphisms `W ⟶ Spec A` underlying a morphism to
  `Spf A` are those with image in `V(I)`, for an ideal of definition `I`.
* `TauCeti.FormalScheme.exists_ofScheme_map_comp_specQuotientι_eq_iff`: a morphism `f` from a
  scheme to `Spf A` factors through `Spec (A ⧸ J)` iff `J` maps to zero in the global functions.
* `TauCeti.FormalScheme.continuousOnAffines_ofScheme_iff`: on a quasi-compact scheme, a ring map
  from `A` to the global functions is continuous on affine opens iff its kernel is open.
* `TauCeti.FormalScheme.exists_ofScheme_map_comp_specQuotientι_pow_eq`: a morphism from a
  quasi-compact scheme to `Spf A` factors through `Spec (A ⧸ I ^ n) ⟶ Spf A` for some `n ≥ 1`.
* `TauCeti.FormalScheme.isProper_toSpec_ofScheme_map_comp_specQuotientι_iff`: a morphism
  `g : W ⟶ Spec (A ⧸ J)` is proper iff the morphism to `Spec A` underlying its composite with
  `Spec (A ⧸ J) ⟶ Spf A` is proper.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. (2) 193 (2021),
  Appendix B.1.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.4.6.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {I J : Ideal A} {W : Scheme.{u}}

/-- The thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal of definition `J`, as a morphism of formal
schemes: the morphism `TauCeti.FormalScheme.Spf.fromSpecQuotient` of locally ringed spaces. -/
noncomputable def specQuotientι (hJ : IsAdic J) : ofScheme.obj (Spec (.of (A ⧸ J))) ⟶ ofSpf A :=
  InducedCategory.homMk (Spf.fromSpecQuotient hJ)

/-- The underlying morphism of locally ringed spaces of the thickening `Spec (A ⧸ J) ⟶ Spf A`. -/
@[simp]
theorem forgetToLocallyRingedSpace_map_specQuotientι (hJ : IsAdic J) :
    forgetToLocallyRingedSpace.map (specQuotientι hJ) = Spf.fromSpecQuotient hJ := (rfl)

/-- The thickening of an ideal of definition is a monomorphism of formal schemes. -/
instance (hJ : IsAdic J) : Mono (specQuotientι hJ) :=
  forgetToLocallyRingedSpace.mono_of_mono_map (Spf.fromSpecQuotient_mono hJ)

/-- On global functions, the thickening `Spec (A ⧸ J) ⟶ Spf A` is the quotient map `A → A ⧸ J`. -/
@[simp]
theorem sectionsHom_specQuotientι_apply (hJ : IsAdic J) (a : A) :
    sectionsHom (specQuotientι hJ) a =
      (Scheme.ΓSpecIso (.of (A ⧸ J))).inv (Ideal.Quotient.mk J a) := by
  rw [sectionsHom_apply, forgetToLocallyRingedSpace_map_specQuotientι, Spf.topSectionsIso_def]
  -- `Scheme.ΓSpecIso` is the bundled form of `toSpecΓ` (`Scheme.ΓSpecIso_inv`).
  exact ConcreteCategory.congr_hom (Spf.globalSectionsIso_inv_comp_fromSpecQuotient hJ) a

/-- Precomposing with a morphism of schemes `g` composes `sectionsHom` with `g` on global
functions. The global functions of `ofScheme.obj W` are those of `W`, by definition of
`AlgebraicGeometry.Scheme.toFormalScheme`, so both sides lie in `Γ(W, ⊤)`. This takes priority
over `sectionsHom_comp_apply`, so that simp reaches `g.appTop` on schemes. -/
@[simp high]
theorem sectionsHom_ofScheme_map_comp_apply {W' : Scheme.{u}} (g : W ⟶ W')
    (f : ofScheme.obj W' ⟶ ofSpf A) (a : A) :
    sectionsHom (ofScheme.map g ≫ f) a = g.appTop (sectionsHom f a) :=
  sectionsHom_comp_apply (ofScheme.map g) f a

/-- The morphism of schemes `W ⟶ Spec A` underlying a morphism `f : W ⟶ Spf A` from a scheme `W`:
it induces `sectionsHom f` on global functions (`ΓSpecIso_inv_toSpec_appTop`). -/
noncomputable def toSpec (f : ofScheme.obj W ⟶ ofSpf A) : W ⟶ Spec (.of A) :=
  W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (sectionsHom f))

/-- `toSpec f` induces `sectionsHom f` on global functions. -/
@[reassoc (attr := simp)]
theorem ΓSpecIso_inv_toSpec_appTop (f : ofScheme.obj W ⟶ ofSpf A) :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (toSpec f).appTop = CommRingCat.ofHom (sectionsHom f) := by
  rw [toSpec, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
  -- The sides differ only in writing `Γ(W, ⊤)` for the global functions of `ofScheme.obj W`.
  rfl

/-- `toSpec f` pulls the function `a` on `Spec A` back to `sectionsHom f a`. -/
@[simp]
theorem ΓSpecIso_inv_toSpec_appTop_apply (f : ofScheme.obj W ⟶ ofSpf A) (a : A) :
    (toSpec f).appTop ((Scheme.ΓSpecIso (.of A)).inv a) = sectionsHom f a :=
  ConcreteCategory.congr_hom (ΓSpecIso_inv_toSpec_appTop f) a

/-- A morphism from a scheme to `Spf A` is determined by its underlying morphism to `Spec A`. -/
theorem toSpec_injective : Function.Injective (toSpec (W := W) (A := A)) := fun f₁ f₂ h ↦ by
  have h' := ΓSpecIso_inv_toSpec_appTop f₁
  rw [h, ΓSpecIso_inv_toSpec_appTop] at h'
  exact sectionsHom_injective (congrArg CommRingCat.Hom.hom h').symm

/-- A morphism of schemes `f : W ⟶ Spec A` underlies a morphism `W ⟶ Spf A` exactly when its image
lies in the zero locus of an ideal of definition `I` of `A`. -/
theorem mem_range_toSpec_iff (hI : IsAdic I) {f : W ⟶ Spec (.of A)} :
    f ∈ Set.range (toSpec (W := W) (A := A)) ↔ Set.range f ⊆ PrimeSpectrum.zeroLocus I := by
  let φ : A →+* (ofScheme.obj W).presheaf.obj (op ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom
  -- `φ a` vanishes at `x` exactly when `a` lies in the prime `f x`.
  have hφ (a : A) (x : W) :
      a ∈ (f x).asIdeal ↔ W.toLocallyRingedSpace.Γevaluation x (φ a) = 0 := by
    rw [← f.ker_Γevaluation_residueFieldMap x, Scheme.Γevaluation_naturality, RingHom.mem_ker,
      ← Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply]
    -- `φ` is by definition the ring map of `(Scheme.ΓSpecIso _).inv ≫ f.appTop`; the sides differ
    -- only in writing `Γ(W, ⊤)` for the global functions of `ofScheme.obj W`.
    rfl
  have hcont : ContinuousOnAffines (ofScheme.obj W) A φ ↔
      Set.range f ⊆ PrimeSpectrum.zeroLocus I :=
    (continuousOnAffines_iff_residue hI φ).trans
      ⟨fun h _ ⟨x, hx⟩ a ha ↦ hx ▸ (hφ a x).2 (h a ha x),
        fun h a ha x ↦ (hφ a x).1 (h ⟨x, rfl⟩ ha)⟩
  refine ⟨?_, fun h ↦ ⟨homOfContinuousOnAffines φ (hcont.2 h), ?_⟩⟩
  · rintro ⟨g, rfl⟩
    refine hcont.1 ?_
    have : φ = sectionsHom g := congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_toSpec_appTop g)
    exact this ▸ continuousOnAffines_sectionsHom g
  · refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (.of A)).inv).1 ?_)
    rw [ΓSpecIso_inv_toSpec_appTop, sectionsHom_homOfContinuousOnAffines]
    -- Again `φ` is by definition the ring map of the right side, and the sides differ only in
    -- writing `Γ(W, ⊤)` for the global functions of `ofScheme.obj W`.
    exact CommRingCat.ofHom_hom ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop)

/-- Precomposing a morphism `f : W' ⟶ Spf A` with a morphism of schemes `g : W ⟶ W'` precomposes
the underlying morphism to `Spec A` with `g`. -/
@[simp, reassoc]
theorem toSpec_ofScheme_map_comp {W' : Scheme.{u}} (g : W ⟶ W') (f : ofScheme.obj W' ⟶ ofSpf A) :
    toSpec (ofScheme.map g ≫ f) = g ≫ toSpec f := by
  refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (.of A)).inv).mp ?_)
  rw [ΓSpecIso_inv_toSpec_appTop, Scheme.Hom.comp_appTop, ΓSpecIso_inv_toSpec_appTop_assoc]
  ext a
  -- The right side is the composite of `sectionsHom f` and `g.appTop`, applied to `a`.
  exact sectionsHom_ofScheme_map_comp_apply g f a

/-- The morphism of schemes underlying the thickening `Spec (A ⧸ J) ⟶ Spf A` is the closed
immersion `Spec (A ⧸ J) ⟶ Spec A`. -/
@[simp]
theorem toSpec_specQuotientι (hJ : IsAdic J) :
    toSpec (specQuotientι hJ) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (.of A)).inv).mp ?_)
  rw [ΓSpecIso_inv_toSpec_appTop, ← Scheme.ΓSpecIso_inv_naturality]
  ext a
  -- The right side is the composite of `A → A ⧸ J` and `(Scheme.ΓSpecIso _).inv`, applied to `a`.
  exact sectionsHom_specQuotientι_apply hJ a

/-- A morphism `f : W ⟶ Spf A` from a scheme factors as `g` followed by the thickening
`Spec (A ⧸ J) ⟶ Spf A` exactly when `g` followed by the closed immersion `Spec (A ⧸ J) ⟶ Spec A` is
`toSpec f`. -/
theorem ofScheme_map_comp_specQuotientι_eq_iff (hJ : IsAdic J) (g : W ⟶ Spec (.of (A ⧸ J)))
    (f : ofScheme.obj W ⟶ ofSpf A) :
    ofScheme.map g ≫ specQuotientι hJ = f ↔
      g ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = toSpec f := by
  rw [← toSpec_specQuotientι hJ, ← toSpec_ofScheme_map_comp]
  exact toSpec_injective.eq_iff.symm

/-- A morphism `f : W ⟶ Spf A` from a scheme factors through the thickening
`Spec (A ⧸ J) ⟶ Spf A` of an ideal of definition `J` exactly when `J` maps to zero in the global
functions of `W`. -/
theorem exists_ofScheme_map_comp_specQuotientι_eq_iff (hJ : IsAdic J)
    (f : ofScheme.obj W ⟶ ofSpf A) :
    (∃ g : W ⟶ Spec (.of (A ⧸ J)), ofScheme.map g ≫ specQuotientι hJ = f) ↔
      J ≤ RingHom.ker (sectionsHom f) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ a ha
    rw [RingHom.mem_ker, sectionsHom_ofScheme_map_comp_apply, sectionsHom_specQuotientι_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
    -- The zero of `Γ(W, ⊤)` is that of the global functions of `ofScheme.obj W`.
    rfl
  · have hker : J ≤ RingHom.ker ((Scheme.ΓSpecIso (.of A)).inv ≫ (toSpec f).appTop).hom := by
      rw [ΓSpecIso_inv_toSpec_appTop]
      exact h
    exact ⟨(toSpec f).liftQuotient J hker, (ofScheme_map_comp_specQuotientι_eq_iff hJ _ f).mpr
      ((toSpec f).liftQuotient_comp J hker)⟩

/-- On a quasi-compact scheme `W`, a ring map `A →+* Γ(W, ⊤)` is continuous on affine opens exactly
when its kernel is open. -/
theorem continuousOnAffines_ofScheme_iff [CompactSpace W]
    (φ : A →+* (ofScheme.obj W).presheaf.obj (op ⊤)) :
    ContinuousOnAffines (ofScheme.obj W) A φ ↔ IsOpen (RingHom.ker φ : Set A) := by
  refine ⟨fun h ↦ ?_, continuousOnAffines_of_isOpen_ker⟩
  obtain ⟨hfg, hadic, -⟩ := IsAdicRing.ideal_spec A
  -- The chosen ideal of definition maps to functions vanishing at every point, hence nilpotent.
  have hrad : IsAdicRing.ideal A ≤ (RingHom.ker φ).radical := fun a ha ↦ by
    have hbot : W.basicOpen (φ a) = ⊥ := eq_bot_iff.mpr fun x hx ↦
      ((LocallyRingedSpace.Γevaluation_eq_zero_iff_notMem_basicOpen _ x _).mp
        ((continuousOnAffines_iff_residue hadic φ).mp h a ha x) hx).elim
    obtain ⟨k, hk⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot (φ a)).mpr hbot
    exact ⟨k, by rwa [RingHom.mem_ker, map_pow]⟩
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hfg
  exact Submodule.isOpen_mono hm (hadic.isOpen_pow m)

/-- A morphism from a quasi-compact scheme to `Spf A` kills an open ideal of `A` on global
functions. -/
theorem isOpen_ker_sectionsHom [CompactSpace W] (f : ofScheme.obj W ⟶ ofSpf A) :
    IsOpen (RingHom.ker (sectionsHom f) : Set A) :=
  (continuousOnAffines_ofScheme_iff _).mp (continuousOnAffines_sectionsHom f)

/-- **A morphism from a quasi-compact scheme to `Spf A` factors through a thickening.** For every
ideal of definition `I` of `A`, it factors through `Spec (A ⧸ I ^ n) ⟶ Spf A` for some `n ≥ 1`. -/
theorem exists_ofScheme_map_comp_specQuotientι_pow_eq [CompactSpace W] (hI : IsAdic I)
    (f : ofScheme.obj W ⟶ ofSpf A) :
    ∃ (n : ℕ) (hn : 0 < n) (g : W ⟶ Spec (.of (A ⧸ I ^ n))),
      ofScheme.map g ≫ specQuotientι (is_ideal_adic_pow hI hn) = f := by
  obtain ⟨n, hn⟩ := hI.exists_pow_succ_le (isOpen_ker_sectionsHom f)
  exact ⟨n + 1, n.succ_pos, (exists_ofScheme_map_comp_specQuotientι_eq_iff _ f).mpr hn⟩

/-- A morphism `g : W ⟶ Spec (A ⧸ J)` is proper exactly when the morphism `W ⟶ Spec A` underlying
its composite with the thickening `Spec (A ⧸ J) ⟶ Spf A` is proper. So whether a factorization of
`f : W ⟶ Spf A` through a thickening is proper does not depend on the thickening. -/
theorem isProper_toSpec_ofScheme_map_comp_specQuotientι_iff (hJ : IsAdic J)
    (g : W ⟶ Spec (.of (A ⧸ J))) :
    IsProper (toSpec (ofScheme.map g ≫ specQuotientι hJ)) ↔ IsProper g := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    IsClosedImmersion.spec_of_quotient_mk (R := .of A) J
  simp [IsProper.comp_iff]

end TauCeti.FormalScheme
