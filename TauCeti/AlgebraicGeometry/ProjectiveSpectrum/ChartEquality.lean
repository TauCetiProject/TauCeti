/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Equality

/-!
# Equality of projective morphisms on a degree-one chart

On a standard chart whose denominator has degree one, two systems of homogeneous
coordinates define the same scheme morphism exactly when their degree-`n` coordinates
are related by the `n`th power of one unit. This detects equality on nonreduced value
rings as well as on fields, and supplies the chart criterion for fibers of projective
orbit morphisms.

The chart morphisms use `HomogeneousLocalization.Away.lift` and `Proj.awayι`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace AlgebraicGeometry.Proj

universe u

variable {A B σ : Type u} [CommRing A] [CommRing B] [SetLike σ A]
  [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]

variable {X : Scheme.{u}}

/-- If one homogeneous coordinate is a unit, the projective morphism factors through
its standard affine chart via the degree-zero coordinate map. -/
theorem fromOfGlobalSections_eq_toSpecΓ_awayLift (f : A →+* Γ(X, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    {t : A} {d : ℕ} (hd : 0 < d) (ht : t ∈ 𝒜 d) (hu : IsUnit (f t)) :
    fromOfGlobalSections 𝒜 f hf =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 f hu)) ≫ awayι 𝒜 t ht hd := by
  let U := X.basicOpen (f t)
  have hU : U = ⊤ := X.basicOpen_of_isUnit hu
  have : IsIso U.ι := by rw [hU, ← Scheme.topIso_hom]; infer_instance
  rw [← cancel_epi U.ι]
  have hchart := congrArg (fun e ↦ e ≫ (basicOpen 𝒜 t).ι)
    (fromOfGlobalSections_resLE 𝒜 f hf hd ht)
  rw [Scheme.Hom.resLE_comp_ι,
    TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq] at hchart
  rw [hchart]
  simp only [Category.assoc, basicOpenIsoSpec_inv_ι]
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc]
  simp only [← Spec.map_comp_assoc]
  congr 2
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_homogeneousLocalizationAwayLift]

/-- Homogeneous coordinates in a ring with an invertible chart denominator give the
corresponding projective morphism from its spectrum. -/
theorem fromOfGlobalSections_Spec_eq_awayLift (f : A →+* B)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    {t : A} {d : ℕ} (hd : 0 < d) (ht : t ∈ 𝒜 d) (hu : IsUnit (f t)) :
    fromOfGlobalSections 𝒜 ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f)
        (by rw [← Ideal.map_map, hf, Ideal.map_top]) =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 f hu)) ≫ awayι 𝒜 t ht hd := by
  rw [fromOfGlobalSections_eq_toSpecΓ_awayLift _ _ hd ht
    (hu.map (Scheme.ΓSpecIso (.of B)).inv.hom),
    ← RingHom.comp_homogeneousLocalizationAwayLift (Scheme.ΓSpecIso (.of B)).inv.hom f hu,
    CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc, CommRingCat.ofHom_hom]
  rw [← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv_assoc]

/-- Two morphisms read on the same degree-one projective chart agree exactly when all
homogeneous coordinates differ by powers of a common unit in the value ring. -/
theorem SpecMap_awayLift_awayι_eq_iff (f g : A →+* B) {t : A} (ht : t ∈ 𝒜 1)
    (hf : IsUnit (f t)) (hg : IsUnit (g t)) :
    Spec.map (CommRingCat.ofHom (Away.lift 𝒜 f hf)) ≫ awayι 𝒜 t ht one_pos =
        Spec.map (CommRingCat.ofHom (Away.lift 𝒜 g hg)) ≫ awayι 𝒜 t ht one_pos ↔
      ∃ c : Bˣ, ∀ n, ∀ a ∈ 𝒜 n, g a = c ^ n * f a := by
  rw [cancel_mono]
  rw [← Away.lift_eq_iff_exists_unit f g ht hf hg]
  constructor
  · intro h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  · intro h
    rw [h]

/-- On an open mapped into a standard affine chart, a morphism to `Proj` factors through that
chart by the pullback of the chart ring. -/
@[reassoc]
theorem toSpecΓ_SpecMap_awayToSection_appLE_awayι (g : X ⟶ Proj 𝒜) {t : A} {d : ℕ}
    (ht : t ∈ 𝒜 d) (hd : 0 < d) {V : X.Opens} (hV : V ≤ g ⁻¹ᵁ basicOpen 𝒜 t) :
    V.toSpecΓ ≫ Spec.map (awayToSection 𝒜 t ≫ g.appLE (basicOpen 𝒜 t) V hV) ≫
      awayι 𝒜 t ht hd = V.ι ≫ g := by
  rw [Spec.map_comp, ← Category.assoc V.toSpecΓ, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    ← basicOpenToSpec, ← basicOpenIsoSpec_hom 𝒜 _ ht hd, awayι, Category.assoc,
    Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry.Proj

universe u

section Transition

open CategoryTheory.Limits

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} (hd : 0 < d) {f g : A}
  (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) {Z : Scheme.{u}}
  (p : Z ⟶ Spec (.of (Away 𝒜 f))) (q : Z ⟶ Spec (.of (Away 𝒜 g)))
  (h : p ≫ awayι 𝒜 f hf hd = q ≫ awayι 𝒜 g hg hd)

include h

/-- Two chart lifts of the same projective morphism pull back a
homogeneous coordinate with the usual change of denominator. -/
theorem appTop_awayMk_eq_mul (a : A) (ha : a ∈ 𝒜 (1 • d)) :
    ((Scheme.ΓSpecIso _).inv ≫ q.appTop).hom (Away.mk 𝒜 hg 1 a ha) =
      ((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom (Away.mk 𝒜 hf 1 a ha) *
        ((Scheme.ΓSpecIso _).inv ≫ q.appTop).hom
          (Away.mk 𝒜 hg 1 f (by simpa using hf)) := by
  let w : Z ⟶ Spec (.of (Away 𝒜 (f * g))) :=
    pullback.lift p q h ≫ (pullbackAwayιIso 𝒜 hf hd hg hd rfl).hom
  have key : ∀ {B : CommRingCat.{u}} (r : B ⟶ .of (Away 𝒜 (f * g)))
      (s : Z ⟶ Spec B), w ≫ Spec.map r = s → ∀ b,
      ((Scheme.ΓSpecIso B).inv ≫ s.appTop).hom b =
        ((Scheme.ΓSpecIso _).inv ≫ w.appTop).hom (r.hom b) := by
    rintro B r s rfl b
    have e : (Scheme.ΓSpecIso B).inv ≫ (w ≫ Spec.map r).appTop =
        r ≫ (Scheme.ΓSpecIso _).inv ≫ w.appTop := by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rw [e]
    rfl
  have hp := key (CommRingCat.ofHom (awayMap 𝒜 hg rfl)) p (by
    -- Expand only the chosen overlap lift to use its projection identity.
    rw [show w = _ from rfl, Category.assoc,
      pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst])
  have hq := key (CommRingCat.ofHom (awayMap 𝒜 hf (mul_comm f g))) q (by
    -- Expand only the chosen overlap lift to use its projection identity.
    rw [show w = _ from rfl, Category.assoc,
      pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd])
  rw [hq _, hq _, hp _, ← map_mul]
  exact congrArg _ (HomogeneousLocalization.awayMap_mk_one_eq_mul 𝒜 hf hg ha)

/-- The ratio of two chart denominators is invertible wherever
both charts describe the same projective morphism. -/
theorem isUnit_appTop_awayMk :
    IsUnit (((Scheme.ΓSpecIso _).inv ≫ q.appTop).hom
      (Away.mk 𝒜 hg 1 f (by simpa using hf))) := by
  have he : ((Scheme.ΓSpecIso _).inv ≫ q.appTop).hom
        (Away.mk 𝒜 hg 1 f (by simpa using hf)) *
      ((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom
        (Away.mk 𝒜 hf 1 g (by simpa using hg)) = 1 := by
    rw [mul_comm, ← appTop_awayMk_eq_mul 𝒜 hd hf hg p q h g (by simpa using hg)]
    simp
  exact ⟨⟨_, _, he, by rw [mul_comm]; exact he⟩, rfl⟩

end Transition

end AlgebraicGeometry.Proj
