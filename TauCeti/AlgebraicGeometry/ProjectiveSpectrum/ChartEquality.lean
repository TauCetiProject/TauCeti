/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Equality
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.DegreeOne
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Equality of projective morphisms on a degree-one chart

On a standard chart whose denominator has degree one, two systems of homogeneous
coordinates define the same scheme morphism exactly when their degree-`n` coordinates
are related by the `n`th power of one unit. This detects equality on nonreduced value
rings as well as on fields, and supplies the chart criterion for fibers of projective
orbit morphisms.

Two morphisms over the coefficient scheme also agree if they agree on generators
of the chart rings on a common cover by inverse images of standard charts. When the
graded algebra is generated in degree one, the coordinate ratios generate each
standard chart ring over the coefficients, so their pullbacks suffice.

The chart morphisms use `HomogeneousLocalization.Away.lift` and `Proj.awayι`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0): the generalized
  affine extensionality proof adapts the argument from
  `QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/Basic.lean` and the chart
  comparison `specMap_coordinateChart` from
  `QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/CoordinateChange.lean`.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry.Proj

universe u

variable {A B : Type u} {σ : Type*} [CommRing A] [CommRing B] [SetLike σ A]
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

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Morphisms over the coefficient scheme agree when their maps on sections agree on
algebra generators of the standard chart rings on a common open cover. -/
theorem ext_of_appLE_away_generators {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {X : Scheme.{u}} {I : Type*}
    (f g : X ⟶ Proj 𝒜) (hbase : f ≫ Proj.toSpecCoeff 𝒜 = g ≫ Proj.toSpecCoeff 𝒜)
    (t : I → A) (d : I → ℕ) (ht : ∀ i, t i ∈ 𝒜 (d i)) (hd : ∀ i, 0 < d i)
    (V : I → X.Opens) (hV : ⨆ i, V i = ⊤)
    (hf : ∀ i, V i ≤ f ⁻¹ᵁ Proj.basicOpen 𝒜 (t i))
    (hg : ∀ i, V i ≤ g ⁻¹ᵁ Proj.basicOpen 𝒜 (t i))
    (s : ∀ i, Set (Away 𝒜 (t i))) (hs : ∀ i, Algebra.adjoin R (s i) = ⊤)
    (h : ∀ i, Set.EqOn
      (fun x ↦ f.appLE _ (V i) (hf i) (Proj.awayToSection 𝒜 (t i) x))
      (fun x ↦ g.appLE _ (V i) (hg i) (Proj.awayToSection 𝒜 (t i) x)) (s i)) : f = g := by
  refine (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hV)).hom_ext f g fun index ↦ ?_
  let i : I := index
  let r (k : X ⟶ Proj 𝒜) (hk : V i ≤ k ⁻¹ᵁ Proj.basicOpen 𝒜 (t i)) :
      CommRingCat.of (Away 𝒜 (t i)) ⟶ Γ(X, V i) :=
    Proj.awayToSection 𝒜 (t i) ≫ k.appLE _ (V i) hk
  have hr (k : X ⟶ Proj 𝒜) (hk : V i ≤ k ⁻¹ᵁ Proj.basicOpen 𝒜 (t i)) :
      (V i).toSpecΓ ≫ Spec.map (r k hk) ≫ Proj.awayι 𝒜 (t i) (ht i) (hd i) =
        (V i).ι ≫ k :=
    Proj.toSpecΓ_SpecMap_awayToSection_appLE_awayι k (ht i) (hd i) hk
  let c : CommRingCat.of R ⟶ .of (Away 𝒜 (t i)) := CommRingCat.ofHom (algebraMap R _)
  have ha : Proj.awayι 𝒜 (t i) (ht i) (hd i) ≫ Proj.toSpecCoeff 𝒜 = Spec.map c :=
    Proj.awayι_toSpecCoeff 𝒜 (ht i) (hd i)
  have hc : c ≫ r f (hf i) = c ≫ r g (hg i) := by
    have : IsIso (V i).toSpecΓ.appTop := by
      rw [Scheme.Opens.toSpecΓ_appTop]
      infer_instance
    refine Spec.map_injective ((V i).toSpecΓ.eq_of_comp_eq_of_mono_appTop ?_)
    simp only [Spec.map_comp, ← ha, reassoc_of% (hr f (hf i)), reassoc_of% (hr g (hg i)), hbase]
  let : Algebra R Γ(X, V i) := (c ≫ r f (hf i)).hom.toAlgebra
  let f' : Away 𝒜 (t i) →ₐ[R] Γ(X, V i) :=
    { toRingHom := (r f (hf i)).hom, commutes' := fun _ ↦ rfl }
  let g' : Away 𝒜 (t i) →ₐ[R] Γ(X, V i) :=
    { toRingHom := (r g (hg i)).hom, commutes' := fun x ↦
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) x).symm }
  have he : f' = g' := AlgHom.ext_of_adjoin_eq_top (hs i) (h i)
  have he' : r f (hf i) = r g (hg i) :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom he)
  exact (hr f (hf i)).symm.trans (he' ▸ hr g (hg i))

/-- For a graded algebra generated in degree one, morphisms over the coefficient scheme
agree if they pull back every degree-one ratio equally on a common standard-chart cover. -/
theorem ext_of_appLE_degreeOneRatios {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {X : Scheme.{u}} {I : Type*}
    (s : I → 𝒜 1) (hgen : Algebra.adjoin R (Set.range fun i ↦ (s i : A)) = ⊤)
    (f g : X ⟶ Proj 𝒜)
    (hbase : f ≫ Proj.toSpecCoeff 𝒜 = g ≫ Proj.toSpecCoeff 𝒜)
    (V : I → X.Opens) (hV : ⨆ i, V i = ⊤)
    (hf : ∀ i, V i ≤ f ⁻¹ᵁ Proj.basicOpen 𝒜 (s i : A))
    (hg : ∀ i, V i ≤ g ⁻¹ᵁ Proj.basicOpen 𝒜 (s i : A))
    (h : ∀ i j, f.appLE _ (V i) (hf i)
        (Proj.awayToSection 𝒜 (s i : A) (Away.mk 𝒜 (s i).property 1 (s j) (by simp))) =
      g.appLE _ (V i) (hg i)
        (Proj.awayToSection 𝒜 (s i : A) (Away.mk 𝒜 (s i).property 1 (s j) (by simp)))) :
    f = g :=
  ext_of_appLE_away_generators f g hbase (fun i ↦ (s i : A)) (fun _ ↦ 1)
    (fun i ↦ (s i).property) (fun _ ↦ one_pos) V hV hf hg
    (fun i ↦ Set.range fun j ↦ Away.mk 𝒜 (s i).property 1 (s j) (by simp))
    (Away.adjoin_range_mk_one_eq_top s hgen) (fun i ↦ Set.eqOn_range.mpr (funext (h i)))

end AlgebraicGeometry.Scheme.Hom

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

/-- The transition ratios between two projective charts are reciprocal. -/
theorem appTop_awayMk_mul_appTop_awayMk_eq_one :
    ((Scheme.ΓSpecIso _).inv ≫ q.appTop).hom
        (Away.mk 𝒜 hg 1 f (by simpa using hf)) *
      ((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom
        (Away.mk 𝒜 hf 1 g (by simpa using hg)) = 1 := by
  rw [mul_comm, ← appTop_awayMk_eq_mul 𝒜 hd hf hg p q h g (by simpa using hg)]
  simp

/-- The ratio of two chart denominators is invertible wherever
both charts describe the same projective morphism. -/
theorem isUnit_appTop_awayMk :
    IsUnit (((Scheme.ΓSpecIso _).inv ≫ q.appTop).hom
      (Away.mk 𝒜 hg 1 f (by simpa using hf))) := by
  exact IsUnit.of_mul_eq_one _ (appTop_awayMk_mul_appTop_awayMk_eq_one 𝒜 hd hf hg p q h)

end Transition

end AlgebraicGeometry.Proj
