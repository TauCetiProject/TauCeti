/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Relatively ample line bundles

Let `f : X ⟶ S` be a morphism of schemes. A line-bundle class `a` on `X` is *relatively ample*
for `f`, or `f`-ample, if for every affine open `V` of `S` its restriction to the open subscheme
`f⁻¹ V` of `X` is ample. This is the positivity notion for families: a prestable family of
marked nodal curves, with its sections disjoint and in the smooth locus, is stable exactly when its
log-dualizing sheaf `ω(Σsᵢ)` is relatively ample; and a relatively ample line bundle gives an open
immersion of `X` into the relative `Proj` over `S` of its section algebra.

Ampleness of the restrictions forces the preimages of affine opens to be quasi-compact and
quasi-separated, so a morphism with a relatively ample line bundle is quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`) and quasi-separated
(`LineBundleClass.IsRelativelyAmple.quasiSeparated`). For this reason the quasi-compactness of
`f`, which is part of the usual statement of the definition, is not imposed separately.

The preimage of an affine open under an affine morphism is affine, and every line bundle on an
affine scheme is ample, so every line-bundle class is relatively ample for an affine morphism
(`LineBundleClass.isRelativelyAmple_of_isAffineHom`). The trivial class is relatively ample
exactly when the preimages of affine opens are quasi-affine, that is, when `f` is quasi-affine
(`LineBundleClass.isRelativelyAmple_one_iff`). More generally, relative ampleness is preserved by
pullback along an affine morphism `X' ⟶ X`, for instance a closed immersion
(`LineBundleClass.IsRelativelyAmple.pullback`): over an affine open `V` of the base, the preimage
of `V` in `X'` maps to the preimage of `V` in `X` by an affine morphism, and ampleness is preserved
by affine pullback. Over a base with affine diagonal, such as a separated
one, the inclusions of preimages of affine opens are affine morphisms, so an ample class is
relatively ample; over an affine base the two notions agree
(`LineBundleClass.isRelativelyAmple_iff_isAmple`).

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple f a`: the line-bundle class `a` on
  `X` is relatively ample for `f : X ⟶ S`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiCompact` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiSeparated`: a morphism with a
  relatively ample line bundle is quasi-compact and quasi-separated.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_pow`: if a positive power `aⁿ`
  is relatively ample, then so is `a`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.pullback`: the pullback of a
  `g`-ample class along an affine morphism `f` is `f ≫ g`-ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_of_isAffineHom`: every line-bundle
  class is relatively ample for an affine morphism.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isRelativelyAmple`: an ample class is
  relatively ample for every morphism to a scheme with affine diagonal.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_isAmple`: over an affine base,
  relative ampleness is ampleness.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_one_iff`: the trivial class is
  relatively ample exactly when the preimage of every affine open is quasi-affine.

## References

* The Stacks Project, *Morphisms of Schemes*, Section *Relatively ample sheaves*: the definition
  of a relatively ample invertible sheaf and its first properties.
* A. Grothendieck, *EGA II*, Section 4.6.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X S : Scheme.{u}}

/-- A line-bundle class `a` on `X` is **relatively ample** for a morphism `f : X ⟶ S`, or
`f`-ample, if for every affine open `V` of `S` the restriction of `a` to the open subscheme `f⁻¹ V`
of `X` is ample. Such an `f` is automatically quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`). -/
structure IsRelativelyAmple (f : X ⟶ S) (a : LineBundleClass X) : Prop where
  /-- The restriction of `a` to the preimage of every affine open of the base is ample. -/
  isAmple_pullback (V : S.Opens) (hV : IsAffineOpen V) : (pullback (f ⁻¹ᵁ V).ι a).IsAmple

/-- Relative ampleness is ampleness over every affine open of the base. -/
theorem isRelativelyAmple_iff {f : X ⟶ S} {a : LineBundleClass X} :
    a.IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (pullback (f ⁻¹ᵁ V).ι a).IsAmple :=
  ⟨fun h ↦ h.isAmple_pullback, fun h ↦ ⟨h⟩⟩

/-- A morphism with a relatively ample line-bundle class is quasi-compact: the preimage of every
affine open carries an ample line bundle, so it is quasi-compact. -/
theorem IsRelativelyAmple.quasiCompact {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiCompact f :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun V hV ↦
    isCompact_iff_compactSpace.mpr (h.isAmple_pullback V hV).compactSpace

/-- A morphism with a relatively ample line-bundle class is quasi-separated: the preimage of every
affine open carries an ample line bundle, so it is quasi-separated. -/
theorem IsRelativelyAmple.quasiSeparated {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiSeparated f :=
  HasAffineProperty.of_iSup_eq_top (fun V : S.affineOpens ↦ V) (iSup_affineOpens_eq_top S)
    fun V ↦ (h.isAmple_pullback V V.property).quasiSeparatedSpace

/-- If a positive power `aⁿ` of a line-bundle class is relatively ample, then so is `a`. -/
theorem IsRelativelyAmple.of_pow {f : X ⟶ S} {a : LineBundleClass X} {n : ℕ} (hn : 0 < n)
    (h : (a ^ n).IsRelativelyAmple f) : a.IsRelativelyAmple f where
  isAmple_pullback V hV := IsAmple.of_pow hn (pullback_pow _ a n ▸ h.isAmple_pullback V hV)

/-- **Relative ampleness is preserved by affine pullback.** If `a` is relatively ample for
`g : Y ⟶ S` and `f : X ⟶ Y` is an affine morphism, for instance a closed immersion, then the
pullback of `a` to `X` is relatively ample for `f ≫ g`. -/
theorem IsRelativelyAmple.pullback {Y : Scheme.{u}} {g : Y ⟶ S} {a : LineBundleClass Y}
    (h : a.IsRelativelyAmple g) (f : X ⟶ Y) [IsAffineHom f] :
    (pullback f a).IsRelativelyAmple (f ≫ g) where
  isAmple_pullback V hV := by
    have : IsAffineHom (f ∣_ (g ⁻¹ᵁ V)) := IsZariskiLocalAtTarget.restrict ‹_› _
    have h' := (h.isAmple_pullback V hV).pullback (f ∣_ (g ⁻¹ᵁ V))
    rw [pullback_comp, morphismRestrict_ι, ← pullback_comp] at h'
    -- `(f ≫ g) ⁻¹ᵁ V` is `f ⁻¹ᵁ g ⁻¹ᵁ V` by definition (`Scheme.Hom.comp_preimage`)
    exact h'

/-- **Every line bundle is relatively ample for an affine morphism.** The preimage of an affine
open under an affine morphism is affine, and every line bundle on an affine scheme is ample. -/
theorem isRelativelyAmple_of_isAffineHom (f : X ⟶ S) [IsAffineHom f] (a : LineBundleClass X) :
    a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffine (f ⁻¹ᵁ V) := hV.preimage f
    isAmple_of_isAffine _

/-- An ample line-bundle class is relatively ample for every morphism to a base with affine
diagonal, for instance a separated base. -/
theorem IsAmple.isRelativelyAmple
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from S))] {a : LineBundleClass X}
    (h : a.IsAmple) (f : X ⟶ S) : a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffineHom V.ι := hV.isAffineHom_ι
    have : IsAffineHom (f ⁻¹ᵁ V).ι :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict f V) inferInstance
    h.pullback _

/-- **Over an affine base, relative ampleness is ampleness.** -/
theorem isRelativelyAmple_iff_isAmple [IsAffine S] (f : X ⟶ S) (a : LineBundleClass X) :
    a.IsRelativelyAmple f ↔ a.IsAmple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRelativelyAmple f⟩
  have : IsIso (f ⁻¹ᵁ ⊤).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact (isAmple_pullback_iff_of_isIso _ a).mp (h.isAmple_pullback ⊤ (isAffineOpen_top S))

/-- **The structure sheaf is relatively ample exactly for quasi-affine morphisms**: the trivial
class is relatively ample for `f` if and only if the preimage of every affine open of the base is
quasi-affine. -/
@[simp]
theorem isRelativelyAmple_one_iff {f : X ⟶ S} :
    (1 : LineBundleClass X).IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (f ⁻¹ᵁ V).toScheme.IsQuasiAffine := by
  simp only [isRelativelyAmple_iff, pullback_one, isAmple_one_iff]

end TauCeti.AlgebraicGeometry.LineBundleClass
