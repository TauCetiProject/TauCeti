/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.Modules.Localization

/-!
# Relatively globally generated line bundles

Let `f : X ⟶ S` be a morphism of schemes. A line-bundle class `a` on `X` is *relatively globally
generated* for `f`, or `f`-globally generated, if for every affine open `V` of `S` its restriction
to the open subscheme `f⁻¹ V` of `X` is globally generated. Over an affine open `V` the sections
of `f_* L` are `Γ(f⁻¹ V, L)`, so global generation of `L` on `f⁻¹ V` makes the evaluation map
`f^* f_* L ⟶ L` surjective over `f⁻¹ V`. For quasi-compact quasi-separated `f`, where relative
global generation is local on the base, the definition is the usual affine-local form of the
surjectivity of the evaluation map: it tests that map, not only the fibres of `f`. The definition
follows the one of relative ampleness, `LineBundleClass.IsRelativelyAmple`. A positive
power of a relatively globally generated class defines the relative morphism to a projective bundle
over `S`, and relative semiampleness is the existence of such a power.

Relatively globally generated classes form a submonoid of the Picard group. Globally generated
classes and pullbacks `f^* b` of classes on the base are relatively globally generated, and
relative global generation is preserved by pullback along every morphism `g : X' ⟶ X`, for the
composite `g ≫ f`. Over an affine base it is global generation. Every class is relatively
globally generated for an affine morphism, in particular for the identity.

For quasi-compact quasi-separated `f`, relative global generation may be tested on a single affine
open cover of the base, so it is local on the base. If `L` is generated near a point `x` over the
basic open `D(r)` of an affine open `V` of `S`, then a section of `L` over `f⁻¹ D(r)` that does
not vanish at `x` extends, after multiplication by a power of `f^* r`, to a section over the
quasi-compact quasi-separated open `f⁻¹ V`, still not vanishing at `x`
(`InvertibleSheaf.exists_mem_nonvanishingLocus_of_basicOpen`).

## Main definitions

* `LineBundleClass.IsRelativelyGloballyGenerated f a`: the restriction
  of `a` to the preimage under `f` of every affine open of the base is globally generated.

## Main results

* `LineBundleClass.IsRelativelyGloballyGenerated.pullback`: relative
  global generation is preserved by pullback along any morphism.
* `LineBundleClass.isRelativelyGloballyGenerated_pullback`: pullbacks
  of classes on the base are relatively globally generated.
* `LineBundleClass.isRelativelyGloballyGenerated_iff_isGloballyGenerated`:
  over an affine base, relative global generation is global generation.
* `LineBundleClass.isRelativelyGloballyGenerated_iff_of_iSup_eq_top_of_isAffineOpen`
  and `LineBundleClass.isRelativelyGloballyGenerated_iff_of_iSup_eq_top`:
  for quasi-compact quasi-separated `f`, relative global generation can be tested on one affine
  open cover of the base, and is local on the base.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5 for global generation and Section 7
  for relative notions.
* A. Grothendieck, *EGA II*, Section 3.4.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

/-- **Extending a generating section from a basic open.** Let `U` be a quasi-compact
quasi-separated open of `X` and `g` a function on `U`. If a section of a line bundle `L` over the
basic open `X_g ⊆ U` does not vanish at `x`, then some section of `L` over `U` does not vanish at
`x` either: a power of `g` times the given section extends to `U`. -/
theorem exists_mem_nonvanishingLocus_of_basicOpen (L : InvertibleSheaf X) {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (g : Γ(X, U))
    (t : Γ(L.obj, X.basicOpen g)) {x : X} (hx : x ∈ L.obj.nonvanishingLocus t) :
    ∃ s : Γ(L.obj, U), x ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hs⟩ :=
    (L.obj.isLocalizedModule_basicOpenRestrict_of_qcqs hU hU' g).surj t
  refine ⟨s, ?_⟩
  -- The restriction of `s` to `X_g` is `g ^ k • t`, which does not vanish at `x ∈ X_g`.
  have hxg : x ∈ X.basicOpen g := Scheme.Modules.nonvanishingLocus_le t hx
  have h := congrArg L.obj.nonvanishingLocus hs
  simp only [Submonoid.smul_def, Scheme.Modules.basicOpen_smul_def,
    Scheme.Modules.nonvanishingLocus_smul, X.basicOpen_res, Scheme.Modules.basicOpenRestrict_apply,
    Scheme.Modules.nonvanishingLocus_map] at h
  have hxk : x ∈ X.basicOpen (g ^ k) := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa using (X.basicOpen_le g) hxg
    · rwa [X.basicOpen_pow g hk]
  have hmem : x ∈ X.basicOpen g ⊓ L.obj.nonvanishingLocus s := h ▸ ⟨⟨hxg, hxk⟩, hx⟩
  exact hmem.2

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y S : Scheme.{u}}

/-! ### Relative global generation -/

/-- A line-bundle class `a` on `X` is **relatively globally generated** for a morphism
`f : X ⟶ S`, or `f`-globally generated, if for every affine open `V` of `S` the restriction of `a`
to the open subscheme `f⁻¹ V` of `X` is globally generated. -/
structure IsRelativelyGloballyGenerated (f : X ⟶ S) (a : LineBundleClass X) : Prop where
  /-- The restriction of `a` to the preimage of every affine open of the base is globally
  generated. -/
  isGloballyGenerated_pullback (V : S.Opens) (hV : IsAffineOpen V) :
    (pullback (f ⁻¹ᵁ V).ι a).IsGloballyGenerated

/-- Relative global generation is global generation over every affine open of the base. -/
theorem isRelativelyGloballyGenerated_iff {f : X ⟶ S} {a : LineBundleClass X} :
    a.IsRelativelyGloballyGenerated f ↔
      ∀ V : S.Opens, IsAffineOpen V → (pullback (f ⁻¹ᵁ V).ι a).IsGloballyGenerated :=
  ⟨fun h ↦ h.isGloballyGenerated_pullback, fun h ↦ ⟨h⟩⟩

/-- A globally generated class is relatively globally generated for every morphism: its
restriction to every open subscheme is globally generated. -/
theorem IsGloballyGenerated.isRelativelyGloballyGenerated {a : LineBundleClass X}
    (h : a.IsGloballyGenerated) (f : X ⟶ S) : a.IsRelativelyGloballyGenerated f where
  isGloballyGenerated_pullback _ _ := h.pullback _

/-- The trivial class is relatively globally generated. -/
@[simp]
theorem isRelativelyGloballyGenerated_one (f : X ⟶ S) :
    (1 : LineBundleClass X).IsRelativelyGloballyGenerated f :=
  isGloballyGenerated_one.isRelativelyGloballyGenerated f

/-- The product of two relatively globally generated classes is relatively globally generated. -/
theorem IsRelativelyGloballyGenerated.mul {f : X ⟶ S} {a b : LineBundleClass X}
    (ha : a.IsRelativelyGloballyGenerated f) (hb : b.IsRelativelyGloballyGenerated f) :
    (a * b).IsRelativelyGloballyGenerated f where
  isGloballyGenerated_pullback V hV := by
    rw [pullback_mul]
    exact (ha.isGloballyGenerated_pullback V hV).mul (hb.isGloballyGenerated_pullback V hV)

/-- Every natural power of a relatively globally generated class is relatively globally
generated. -/
theorem IsRelativelyGloballyGenerated.pow {f : X ⟶ S} {a : LineBundleClass X}
    (ha : a.IsRelativelyGloballyGenerated f) (n : ℕ) :
    (a ^ n).IsRelativelyGloballyGenerated f where
  isGloballyGenerated_pullback V hV := by
    rw [pullback_pow]
    exact (ha.isGloballyGenerated_pullback V hV).pow n

/-- The **relatively globally generated classes** for `f : X ⟶ S`, a submonoid of the Picard
group of `X`. -/
def relativelyGloballyGeneratedClasses (f : X ⟶ S) : Submonoid (LineBundleClass X) where
  carrier := {a | a.IsRelativelyGloballyGenerated f}
  one_mem' := isRelativelyGloballyGenerated_one f
  mul_mem' ha hb := ha.mul hb

/-- Membership in the submonoid of relatively globally generated classes is relative global
generation. -/
@[simp]
theorem mem_relativelyGloballyGeneratedClasses {f : X ⟶ S} {a : LineBundleClass X} :
    a ∈ relativelyGloballyGeneratedClasses f ↔ a.IsRelativelyGloballyGenerated f :=
  Iff.rfl

/-- **Relative global generation is preserved by pullback.** If `a` is relatively globally
generated for `f : X ⟶ S`, then for every morphism `g : Y ⟶ X` the pullback of `a` is relatively
globally generated for `g ≫ f`. -/
theorem IsRelativelyGloballyGenerated.pullback {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyGloballyGenerated f) (g : Y ⟶ X) :
    (LineBundleClass.pullback g a).IsRelativelyGloballyGenerated (g ≫ f) where
  isGloballyGenerated_pullback V hV := by
    have h' := (h.isGloballyGenerated_pullback V hV).pullback (g ∣_ (f ⁻¹ᵁ V))
    rw [pullback_comp, morphismRestrict_ι, ← pullback_comp] at h'
    -- `(g ≫ f) ⁻¹ᵁ V` is `g ⁻¹ᵁ f ⁻¹ᵁ V` by definition (`Scheme.Hom.comp_preimage`)
    exact h'

/-- **Pullbacks from the base are relatively globally generated**: for every class `b` on `S`,
`f^* b` is relatively globally generated for `f`, since `b` is globally generated on every affine
open of `S`. -/
theorem isRelativelyGloballyGenerated_pullback (f : X ⟶ S) (b : LineBundleClass S) :
    (pullback f b).IsRelativelyGloballyGenerated f where
  isGloballyGenerated_pullback V hV := by
    have : IsAffine V := hV
    rw [pullback_comp, ← morphismRestrict_ι, ← pullback_comp]
    exact (isGloballyGenerated_of_isAffine _).pullback _

/-- **Every class is relatively globally generated for an affine morphism**, for instance the
identity: the preimage of an affine open is affine, and every class on an affine scheme is globally
generated. -/
theorem isRelativelyGloballyGenerated_of_isAffineHom (f : X ⟶ S) [IsAffineHom f]
    (a : LineBundleClass X) : a.IsRelativelyGloballyGenerated f where
  isGloballyGenerated_pullback V hV :=
    have : IsAffine (f ⁻¹ᵁ V) := hV.preimage f
    isGloballyGenerated_of_isAffine _

/-- **Over an affine base, relative global generation is global generation.** -/
theorem isRelativelyGloballyGenerated_iff_isGloballyGenerated [IsAffine S] (f : X ⟶ S)
    (a : LineBundleClass X) : a.IsRelativelyGloballyGenerated f ↔ a.IsGloballyGenerated := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRelativelyGloballyGenerated f⟩
  have : IsIso (f ⁻¹ᵁ ⊤).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact (isGloballyGenerated_pullback_iff_of_isIso _ (a := a)).mp
    (h.isGloballyGenerated_pullback ⊤ (isAffineOpen_top S))

/-! ### Locality on the base -/

/-- Over an open `U` of the base, the preimage under `f ∣_ U` of an open `V` of `U` is the preimage
under `f` of the image of `V`; so the restriction of `a` to `f⁻¹ U`, further restricted to
`(f ∣_ U)⁻¹ V`, is globally generated exactly when `a` is globally generated on `f⁻¹ (U.ι V)`. -/
private theorem isGloballyGenerated_pullback_morphismRestrict_preimage_ι_iff {f : X ⟶ S}
    {a : LineBundleClass X} (U : S.Opens) (V : U.toScheme.Opens) :
    (pullback ((f ∣_ U) ⁻¹ᵁ V).ι (pullback (f ⁻¹ᵁ U).ι a)).IsGloballyGenerated ↔
      (pullback (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι a).IsGloballyGenerated := by
  rw [isGloballyGenerated_pullback_ι_pullback_ι_iff, image_morphismRestrict_preimage]

/-- **Relative global generation restricts to open subschemes of the base.** If `a` is relatively
globally generated for `f`, then for every open `U` of `S` the restriction of `a` to `f⁻¹ U` is
relatively globally generated for `f ∣_ U : f⁻¹ U ⟶ U`. -/
theorem IsRelativelyGloballyGenerated.morphismRestrict {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyGloballyGenerated f) (U : S.Opens) :
    (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsRelativelyGloballyGenerated (f ∣_ U) where
  isGloballyGenerated_pullback V hV :=
    (isGloballyGenerated_pullback_morphismRestrict_preimage_ι_iff U V).mpr
      (h.isGloballyGenerated_pullback _ (hV.image_of_isOpenImmersion U.ι))

/-- **Relative global generation can be checked on one affine open cover of the base**, for a
quasi-compact quasi-separated morphism. If the affine opens `V i` cover `S`, then `a` is
relatively globally generated for `f` exactly when its restriction to every `f⁻¹ (V i)` is
globally generated. -/
theorem isRelativelyGloballyGenerated_iff_of_iSup_eq_top_of_isAffineOpen {f : X ⟶ S}
    [QuasiCompact f] [QuasiSeparated f] {a : LineBundleClass X} {ι : Type*} (V : ι → S.Opens)
    (hV : ⨆ i, V i = ⊤) (hVa : ∀ i, IsAffineOpen (V i)) :
    a.IsRelativelyGloballyGenerated f ↔ ∀ i, (pullback (f ⁻¹ᵁ V i).ι a).IsGloballyGenerated := by
  refine ⟨fun h i ↦ h.isGloballyGenerated_pullback (V i) (hVa i), fun h ↦ ⟨fun W hW ↦ ?_⟩⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  refine of_affine_open_cover (P := fun W ↦ (pullback (f ⁻¹ᵁ W.val).ι (mk L)).IsGloballyGenerated)
    (fun i ↦ ⟨V i, hVa i⟩) hV ⟨W, hW⟩ (fun U r hU ↦ ?_) (fun U s hs hU ↦ ?_) h
  · -- Global generation passes to the smaller open `f⁻¹ D(r) ⊆ f⁻¹ U`.
    exact hU.pullback_ι_of_le (f.preimage_mono (S.basicOpen_le r))
  · -- Over the qcqs open `f⁻¹ U`, a section over `f⁻¹ D(r) = X_{f^* r}` generating `L` at `x`
    -- extends to a section over `f⁻¹ U` generating `L` at `x`.
    rw [isGloballyGenerated_pullback_ι_iff rfl]
    intro x hx
    have hcov : f x ∈ ⨆ r : (s : Set Γ(S, U)), S.basicOpen r.val := by
      rw [U.property.iSup_basicOpen_eq_self_iff.mpr hs]
      exact hx
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp hcov
    have hrx := hU ⟨r.val, r.property⟩
    rw [isGloballyGenerated_pullback_ι_iff rfl] at hrx
    obtain ⟨t, ht⟩ := hrx x hr
    have he : f ⁻¹ᵁ (S.affineBasicOpen r.val : S.Opens) = X.basicOpen (f.app U r.val) := by
      rw [Scheme.affineBasicOpen_coe, Scheme.preimage_basicOpen]
    refine L.exists_mem_nonvanishingLocus_of_basicOpen (f.isCompact_preimage U.property.isCompact)
      (f.isQuasiSeparated_preimage U.property.isQuasiSeparated) (f.app U r.val)
      (L.obj.presheaf.map (eqToHom he.symm).op t) ?_
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact ⟨he.le (Scheme.Modules.nonvanishingLocus_le t ht), ht⟩

/-- **Relative global generation is local on the base**, for a quasi-compact quasi-separated
morphism. If the opens `U i` cover `S`, then `a` is relatively globally generated for `f` exactly
when, for every `i`, its restriction to `f⁻¹ (U i)` is relatively globally generated for
`f ∣_ U i : f⁻¹ (U i) ⟶ U i`. -/
theorem isRelativelyGloballyGenerated_iff_of_iSup_eq_top {f : X ⟶ S} [QuasiCompact f]
    [QuasiSeparated f] {a : LineBundleClass X} {ι : Type*} (U : ι → S.Opens)
    (hU : ⨆ i, U i = ⊤) :
    a.IsRelativelyGloballyGenerated f ↔
      ∀ i, (pullback (f ⁻¹ᵁ U i).ι a).IsRelativelyGloballyGenerated (f ∣_ U i) := by
  refine ⟨fun h i ↦ h.morphismRestrict (U i), fun h ↦ ?_⟩
  -- The images in `S` of the affine opens of the `U i` form an affine open cover of `S`.
  let V : (Σ i, (U i).toScheme.affineOpens) → S.Opens := fun p ↦ (U p.1).ι ''ᵁ p.2
  have hV : ⨆ p, V p = ⊤ := by
    simp only [V, iSup_sigma]
    calc
      _ = ⨆ i, U i := iSup_congr fun i ↦ by
        rw [← (U i).ι.image_iSup (fun W : (U i).toScheme.affineOpens ↦ W.val),
          iSup_affineOpens_eq_top, Scheme.Opens.ι_image_top]
      _ = ⊤ := hU
  exact (isRelativelyGloballyGenerated_iff_of_iSup_eq_top_of_isAffineOpen V hV
    fun p ↦ p.2.property.image_of_isOpenImmersion _).mpr fun p ↦
      (isGloballyGenerated_pullback_morphismRestrict_preimage_ι_iff _ _).mp
        ((h p.1).isGloballyGenerated_pullback p.2 p.2.property)

end TauCeti.AlgebraicGeometry.LineBundleClass
