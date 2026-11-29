/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Filtration
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf.Artinian
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf.Limit
import TauCeti.RingTheory.Length

/-!
# Global functions and infinitesimal neighbourhoods

Infinitesimal neighbourhoods in the base detect vanishing of global functions on a locally
Noetherian source, by Krull intersection on the source stalks. Over a locally Noetherian base
the neighbourhoods are Artinian, so the constant-functions calculation on residue fibres
gives the corresponding calculation on all these neighbourhoods.

A proper flat morphism with a section and geometrically reduced, geometrically connected
fibres over a locally Noetherian scheme therefore satisfies
`O_T ≅ (f_T)_* O_{X_T}` for every base change. The proof passes from the calculation on
Noetherian test schemes to arbitrary test schemes using filtered limits on affine opens.

## References

* [The Stacks Project, Lemma 36.32.5](https://stacks.math.columbia.edu/tag/0E62), on universal
  global functions from residue-fibre tests.
* [The Stacks Project, Lemma 36.32.6](https://stacks.math.columbia.edu/tag/0E0L), for geometrically
  reduced and geometrically connected fibres.
-/

public section

open CategoryTheory Limits IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}}

/-- A global function on a locally Noetherian scheme over `S` vanishes if its restrictions over
all infinitesimal neighbourhoods of points of `S` vanish. The neighbourhood of order `n + 1` at a
point `s` is the spectrum of the quotient of the stalk by the `(n + 1)`-st power of its maximal
ideal. -/
theorem appTop_eq_zero_of_forall_infinitesimal [IsLocallyNoetherian X] (f : X ⟶ S)
    (a : Γ(X, ⊤))
    (h : ∀ (s : S) (n : ℕ),
      (pullback.fst f
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (maximalIdeal (S.presheaf.stalk s) ^ (n + 1)))) ≫ S.fromSpecStalk s)).appTop a = 0) :
    a = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf ⊤
  intro x hx
  rw [map_zero]
  let R := S.presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  let I : Ideal A := (maximalIdeal R).map (f.stalkMap x).hom
  have hI : I ≠ ⊤ := (IsLocalRing.map_maximalIdeal_lt_top (f.stalkMap x).hom).ne
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing I hI, Ideal.mem_iInf]
  intro n
  cases n with
  | zero => simp
  | succ n =>
    let J : Ideal R := maximalIdeal R ^ (n + 1)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk J)
    let b := Spec.map q ≫ S.fromSpecStalk (f x)
    rw [← Ideal.map_pow]
    let K := J.map (f.stalkMap x).hom
    let p : A ⟶ CommRingCat.of (A ⧸ K) := CommRingCat.ofHom (Ideal.Quotient.mk K)
    let φ : CommRingCat.of (R ⧸ J) ⟶ CommRingCat.of (A ⧸ K) :=
      CommRingCat.ofHom (Ideal.quotientMap K (f.stalkMap x).hom Ideal.le_comap_map)
    have hφ : q ≫ φ = f.stalkMap x ≫ p := by
      ext r
      rfl
    let v := Spec.map p ≫ X.fromSpecStalk x
    have hv : v ≫ f = Spec.map φ ≫ b := by
      simp only [v, b, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk f,
        ← Spec.map_comp_assoc, hφ]
    let w := pullback.lift v (Spec.map φ) hv
    have hw : w ≫ pullback.fst f b = v := pullback.lift_fst _ _ _
    have hzero : v.appTop a = 0 := by
      rw [← hw, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h (f x) n, map_zero]
    have hstalk : (X.fromSpecStalk x).appTop ≫ (Scheme.ΓSpecIso A).hom =
        X.presheaf.germ ⊤ x hx := by simp [Scheme.fromSpecStalk_appTop]
    have hp : v.appTop ≫ (Scheme.ΓSpecIso _).hom = X.presheaf.germ ⊤ x hx ≫ p := by
      simpa only [v, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
        using congrArg (· ≫ p) hstalk
    have hg := congrArg (fun g : Γ(X, ⊤) ⟶ _ ↦ g a) hp
    rw [CommRingCat.comp_apply, hzero, map_zero, CommRingCat.comp_apply] at hg
    exact Ideal.Quotient.eq_zero_iff_mem.mp hg.symm

/-- A morphism with a section and locally Noetherian source has only constant global functions
if this holds over every infinitesimal neighbourhood in its base. -/
theorem isIso_appTop_of_forall_infinitesimal [IsLocallyNoetherian X] (f : X ⟶ S)
    {e : S ⟶ X} (he : e ≫ f = 𝟙 S)
    (h : ∀ (s : S) (n : ℕ),
      IsIso (pullback.snd f
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (maximalIdeal (S.presheaf.stalk s) ^ (n + 1)))) ≫ S.fromSpecStalk s)).appTop) :
    IsIso f.appTop := by
  have he' : f.appTop ≫ e.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, he, Scheme.Hom.id_appTop]
  have hleft : Function.LeftInverse e.appTop f.appTop := fun a ↦ by
    simpa only [CommRingCat.comp_apply, CommRingCat.id_apply] using
      congrArg (fun g : Γ(S, ⊤) ⟶ Γ(S, ⊤) ↦ g a) he'
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hleft.injective, fun a ↦ ?_⟩
  refine ⟨e.appTop a, sub_eq_zero.mp (f.appTop_eq_zero_of_forall_infinitesimal _ fun s n ↦ ?_)⟩
  let b := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (maximalIdeal (S.presheaf.stalk s) ^ (n + 1)))) ≫ S.fromSpecStalk s
  let e' : _ ⟶ pullback f b := pullback.lift (b ≫ e) (𝟙 _) (by simp [he])
  have hc : (pullback.snd f b).appTop ≫ e'.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, pullback.lift_snd, Scheme.Hom.id_appTop]
  have : IsIso (pullback.snd f b).appTop := h s n
  obtain ⟨c, hca⟩ := (ConcreteCategory.bijective_of_isIso (pullback.snd f b).appTop).2
    ((pullback.fst f b).appTop a)
  have hbc : b.appTop (e.appTop a) = c := by
    have hcomp : e' ≫ pullback.fst f b = b ≫ e := pullback.lift_fst _ _ _
    calc
      b.appTop (e.appTop a) = e'.appTop ((pullback.fst f b).appTop a) := by
        simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hcomp]
      _ = c := by rw [← hca, ← CommRingCat.comp_apply, hc, CommRingCat.id_apply]
  have hfa : (pullback.fst f b).appTop (f.appTop (e.appTop a)) =
      (pullback.snd f b).appTop (b.appTop (e.appTop a)) := by
    simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition_assoc]
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr (hfa.trans (by rw [hbc, hca])))

/-- A proper flat morphism with a section and geometrically reduced and geometrically connected
fibres over a locally Noetherian base induces an isomorphism on global functions. -/
theorem isIso_appTop_of_isLocallyNoetherian_of_section [IsLocallyNoetherian S] (f : X ⟶ S)
    [IsProper f] [Flat f] [GeometricallyReduced f] [GeometricallyConnected f]
    {e : S ⟶ X} (he : e ≫ f = 𝟙 S) :
    IsIso f.appTop := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  apply f.isIso_appTop_of_forall_infinitesimal he
  intro s n
  let R : Type u := S.presheaf.stalk s
  let I : Ideal R := maximalIdeal R ^ (n + 1)
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (Ideal.pow_le_self (Nat.succ_ne_zero n))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (R ⧸ I) := TauCeti.isArtinianRing_quotient_maximalIdeal_pow (n + 1)
  let b : Spec (.of (R ⧸ I)) ⟶ S :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ S.fromSpecStalk s
  let p := pullback.snd f b
  let e' : _ ⟶ pullback f b := pullback.lift (b ≫ e) (𝟙 _) (by simp [he])
  let k := ResidueField (R ⧸ I)
  let ξ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue (R ⧸ I)))
  let Y := pullback p ξ
  let : Y.Over (Spec (.of k)) := ⟨pullback.snd p ξ⟩
  have : UniversallyClosed (Y ↘ Spec (.of k)) :=
    inferInstanceAs (UniversallyClosed (pullback.snd (pullback.snd f b) ξ))
  have : QuasiSeparated (Y ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiSeparated (pullback.snd (pullback.snd f b) ξ))
  have : GeometricallyReduced (Y ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyReduced (pullback.snd (pullback.snd f b) ξ))
  have : GeometricallyConnected (Y ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected (pullback.snd (pullback.snd f b) ξ))
  have : IsIso (pullback.snd p ξ).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr
    (Y.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected k)
  exact p.isIso_appTop_of_artinian_of_isIso_residueField e' (pullback.lift_snd _ _ _)

variable {T : Scheme.{u}}

/-- A proper flat morphism with a section and geometrically reduced and geometrically connected
fibres over a locally Noetherian base has only base functions after any base change.
The test scheme `T` can be non-Noetherian. -/
theorem isIso_app_pullback_snd_of_isLocallyNoetherian_of_section [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyReduced f] [GeometricallyConnected f]
    {e : S ⟶ X} (he : e ≫ f = 𝟙 S) (b : T ⟶ S) (W : T.Opens) :
    IsIso ((pullback.snd f b).app W) := by
  let p := pullback.snd f b
  let ι := {UV : T.affineOpens × S.affineOpens // (UV.1 : T.Opens) ≤ b ⁻¹ᵁ UV.2}
  refine p.isIso_app_of_isBasis (B := fun i : ι ↦ i.val.1)
    b.isBasis_range_affineOpens_le_preimage (fun ⟨⟨U,V⟩,hUV⟩ ↦ ?_) W
  suffices hU : IsIso (p ∣_ U.val).appTop by
    have h := arrowResLEAppIso p U.val (p ⁻¹ᵁ U.val) le_rfl
    rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at h
    exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff h).mp hU
  have hPreimage : p ⁻¹ᵁ U.val =
      pullback.fst f b ⁻¹ᵁ (f ⁻¹ᵁ V.val) ⊓ p ⁻¹ᵁ U.val := by
    symm
    rw [inf_eq_right, ← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
    exact p.preimage_mono hUV
  have H := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback f b) hUV le_rfl hPreimage
  rw [Scheme.Hom.resLE_eq_morphismRestrict p, Scheme.Hom.resLE_eq_morphismRestrict f] at H
  let fV := f ∣_ V.val
  let g := b.resLE V.val U.val hUV
  have : IsAffine V.val.toScheme := V.property
  have : IsAffine U.val.toScheme := U.property
  have hV := (isPullback_morphismRestrict f V.val).flip
  let eV : V.val.toScheme ⟶ (f ⁻¹ᵁ V.val).toScheme :=
    hV.lift (V.val.ι ≫ e) (𝟙 _) (by simp [he])
  have heV : eV ≫ fV = 𝟙 _ := hV.lift_snd _ _ _
  have : IsIso (pullback.snd fV g).appTop := by
    apply fV.isIso_appTop_pullback_snd_of_noetherian_tests _ g
    intro Y _ _ j
    let eY : Y ⟶ pullback fV j := pullback.lift (j ≫ eV) (𝟙 _) (by simp [heV])
    exact (pullback.snd fV j).isIso_appTop_of_isLocallyNoetherian_of_section
      (e := eY) (pullback.lift_snd _ _ _)
  have : IsIso H.isoPullback.hom.appTop :=
    inferInstanceAs (IsIso (H.isoPullback.hom.app ⊤))
  rw [← H.isoPullback_hom_snd, Scheme.Hom.comp_appTop]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
