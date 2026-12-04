/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Morphism
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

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
That criterion holds for any topological ring `A` with separately continuous addition, since the
section topologies of a scheme are discrete.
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

variable {A : Type u} [CommRing A] [TopologicalSpace A] {W : Scheme.{u}}

/-- On a quasi-compact scheme `W`, a ring map `A →+* Γ(W, ⊤)` is continuous on affine opens exactly
when its kernel is open. Indeed, the section topologies of `W` are discrete, and the kernel is the
intersection of the kernels of the restrictions to finitely many affine opens covering `W`. -/
theorem continuousOnAffines_ofScheme_iff [SeparatelyContinuousAdd A] [CompactSpace W]
    (φ : A →+* (ofScheme.obj W).presheaf.obj (op ⊤)) :
    ContinuousOnAffines (ofScheme.obj W) A φ ↔ IsOpen (RingHom.ker φ : Set A) := by
  refine ⟨fun h ↦ ?_, continuousOnAffines_of_isOpen_ker⟩
  obtain ⟨s, hs, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : W.Opens) : Set W) from isCompact_univ)
  have hker : (RingHom.ker φ : Set A) = ⋂ U ∈ s,
      (fun a ↦ W.presheaf.map (homOfLE le_top : (U : W.Opens) ⟶ ⊤).op (φ a)) ⁻¹' {0} := by
    ext a
    simp only [SetLike.mem_coe, RingHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨fun ha U _ ↦ by rw [ha]; exact map_zero _, fun ha ↦ ?_⟩
    -- A function vanishing on each open of a cover of `W` is zero.
    exact W.sheaf.eq_of_locally_eq' (fun V : s ↦ ((V : W.affineOpens) : W.Opens)) ⊤
      (fun _ ↦ homOfLE le_top)
      (hcover.le.trans (iSup₂_le fun U hU ↦ le_iSup (fun V : s ↦ ((V : W.affineOpens) : W.Opens))
        ⟨U, hU⟩)) _ 0 fun V ↦ (ha V.val V.property).trans (map_zero _).symm
  rw [hker]
  -- On an affine open the section topology is discrete, so the preimage of `0` is open.
  refine hs.isOpen_biInter fun U _ ↦ ?_
  have hc := (continuousOnAffines_iff _ _ φ).mp h (U : W.Opens) (isAffineOpen_ofScheme U.property)
  rw [sectionsTopology_ofScheme U.property] at hc
  exact continuous_def.mp hc {0} (@isOpen_discrete _ ⊥ (discreteTopology_bot _) {0})

variable [IsTopologicalRing A] [IsAdicRing A] {I J : Ideal A}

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
the morphism corresponding to `sectionsHom f` under the Γ–Spec adjunction, so that it induces
`sectionsHom f` on global functions (`ΓSpecIso_inv_toSpec_appTop`). -/
noncomputable def toSpec (f : ofScheme.obj W ⟶ ofSpf A) : W ⟶ Spec (.of A) :=
  ΓSpec.adjunction.homEquiv W (op (.of A)) (CommRingCat.ofHom (sectionsHom f)).op

/-- `toSpec f` induces `sectionsHom f` on global functions. -/
@[reassoc (attr := simp)]
theorem ΓSpecIso_inv_toSpec_appTop (f : ofScheme.obj W ⟶ ofSpf A) :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (toSpec f).appTop = CommRingCat.ofHom (sectionsHom f) :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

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

/-- Precomposing a morphism `f : W' ⟶ Spf A` with a morphism of schemes `g : W ⟶ W'` precomposes
the underlying morphism to `Spec A` with `g`. -/
@[simp, reassoc]
theorem toSpec_ofScheme_map_comp {W' : Scheme.{u}} (g : W ⟶ W') (f : ofScheme.obj W' ⟶ ofSpf A) :
    toSpec (ofScheme.map g ≫ f) = g ≫ toSpec f := by
  refine Eq.trans ?_ (ΓSpec.adjunction.homEquiv_naturality_left g _)
  -- On global functions, precomposing with `g` composes `sectionsHom f` with `g.appTop`.
  exact congrArg (ΓSpec.adjunction.homEquiv W (op (.of A))) (Quiver.Hom.unop_inj
    (CommRingCat.hom_ext (RingHom.ext fun a ↦ sectionsHom_ofScheme_map_comp_apply g f a)))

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
