/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Points of `Proj` through standard charts, and compatibilities of `Proj.map`

For a graded ring `A`, a ring homomorphism `φ : A →+* R` and a homogeneous element `f` of positive
degree with `φ f` a unit, the composite

`Spec R ⟶ Spec A_{(f)} ⟶ Proj A`

of `Spec` of `HomogeneousLocalization.Away.lift φ` with the standard chart `Proj.awayι` is the
`R`-point of `Proj A` with "homogeneous coordinates" `φ`. This file proves that it does not
depend on the chart: any other homogeneous `g` of positive degree with `φ g` a unit gives the same
morphism. Pullback of a section on `D₊(f)` along `Proj.awayι` is computed by the inverse
global-sections isomorphism for `Spec`. Pullback along `g ≫ Proj.awayι` then evaluates the
fraction via `g.appTop`. The file also proves that `Proj.map` of a graded ring homomorphism lies
over the induced map on
`Spec` of the degree-zero parts, and packages `Proj.map` of a graded ring isomorphism as an
isomorphism of schemes. It computes the locus where a function `g / fⁿ` on a standard
chart `D₊(f)` is invertible: it is `D₊(fg)`, so the restriction of sections from `D₊(f)` to
`D₊(fg)` is a localization at `g / fⁿ`. Finally, it identifies the inverse image under
`Proj A ⟶ Spec A₀` of the basic open of a degree-zero element `r` with the standard open `D₊(r)`,
so that the structure map to `Spec A₀` can be studied through homogeneous prime ideals, and shows
that on `D₊(f)`, and hence at every point, the functions pulled back from `Spec A₀` are the
fractions `a / 1`. It also
proves the homogeneous Nullstellensatz for elements of the irrelevant ideal, with two consequences
used to compute the sections of the twisting sheaves over standard opens: a homogeneous element
vanishing in the localizations at all points of `D₊(g)` is killed by a power of `g`, and compatible
homogeneous fractions covering `D₊(f)` glue to a single fraction over a power of `f`. These two
are graded versions of the injectivity and gluing steps of Mathlib's computation of the sections
of the structure sheaf of `Spec` over basic opens
(`AlgebraicGeometry.StructureSheaf.toBasicOpenₗ_injective` and
`AlgebraicGeometry.StructureSheaf.toBasicOpenₗ_surjective` in
`Mathlib/AlgebraicGeometry/StructureSheaf.lean`), whose arguments they adapt.

## Main definitions

* `AlgebraicGeometry.Proj.mapIso`: the isomorphism `Proj ℬ ≅ Proj 𝒜` induced by mutually inverse
  graded ring homomorphisms.
* `AlgebraicGeometry.Proj.isoOfAlgEquiv`: the isomorphism `Proj A ≅ Proj B` induced by an
  `R`-algebra isomorphism `A ≃ₐ[R] B` preserving degrees, over `Spec R`
  (`AlgebraicGeometry.Proj.isoOfAlgEquiv_hom_toSpecCoeff`).

## Main results

* `AlgebraicGeometry.Proj.map_congr`: `Proj.map f` depends only on `f`.
* `AlgebraicGeometry.Proj.map_asHomogeneousIdeal`: the point map contracts homogeneous primes.
* `AlgebraicGeometry.Proj.preimage_map_zeroLocus`: inverse images of zero loci are defined by
  the images of their equations.
* `AlgebraicGeometry.Proj.SpecMap_awayLift_awayι_eq`: the point of `Proj A` defined by `φ` on the
  chart `D₊(f)` agrees with the one defined on the chart `D₊(g)`.
* `AlgebraicGeometry.Proj.SpecMap_awayLift_awayι_comp_map`: `Proj.map f` sends the point defined
  by `φ` on the chart `D₊(f s)` to the point defined by `φ ∘ f` on the chart `D₊(s)`.
* `AlgebraicGeometry.Proj.exists_awayι_comp_map`: for `t = f s`, `Proj.map f` maps the chart at `t`
  to the chart at `s` by the ring map sending `a / sⁿ` to `f a / tⁿ`.
* `AlgebraicGeometry.Proj.pullback_fst_awayι_comp_eq_snd_comp`: morphisms out of two standard
  charts agree on their overlap if they agree on the chart of the product.
* `AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen`: the chart morphism maps into
  its defining standard open.
* `AlgebraicGeometry.Proj.awayToSection_comp_awayι_appLE` identifies pullback on a standard chart
  with `(Scheme.ΓSpecIso _).inv`, and `AlgebraicGeometry.Proj.comp_awayι_appLE_awayToSection`
  computes pullback along `g ≫ Proj.awayι` using `g.appTop`.
* `AlgebraicGeometry.Proj.toSpecΓ_SpecMap_awayToSection_appLE_awayι`: on an open mapped into
  a standard chart, the morphism factors through its affine spectrum by pulling back the chart ring.
* `AlgebraicGeometry.Proj.fromSpec_eq_SpecMap_awayToSection_awayι`: the inclusion of an affine open
  `W ≤ D₊(t)` factors through the chart at `t` by the ring map restricting a fraction `a / tⁿ` to
  `W`. For `W = D₊(t)` there is no restriction (`AlgebraicGeometry.Proj.fromSpec_basicOpen`).
* `AlgebraicGeometry.Proj.map_toSpecZero`: `Proj.map f` lies over `Spec` of the degree-zero part
  of `f`.
* `AlgebraicGeometry.Proj.basicOpen_eq_bot_iff_isNilpotent`: for `f` homogeneous of positive degree,
  `D₊(f)` is empty exactly when `f` is nilpotent.
* `AlgebraicGeometry.Proj.awayι_eq_awayι`: the chart `Spec A_{(f)} ⟶ Proj A` does not depend on the
  degree in which `f` is regarded as homogeneous.
* `AlgebraicGeometry.Proj.le_basicOpen_pow`: `D₊(f) ≤ D₊(fⁿ)` for every `n : ℕ`.
* `AlgebraicGeometry.Proj.basicOpen_awayToSection_mk`: on the chart `D₊(f)`, the function `g / fⁿ`
  is invertible exactly on `D₊(fg)`; its values in the localizations are given by
  `AlgebraicGeometry.Proj.val_awayToSection_mk_apply`.
* `AlgebraicGeometry.Proj.map_awayToSection_mk_eq_map_awayToSection_mk`: the functions `g / fⁿ`
  and `g' / f'ⁿ'` agree on `D₊(f) ⊓ D₊(f')` when `fⁿ g' = f'ⁿ' g`. If `A` is a domain,
  `AlgebraicGeometry.Proj.map_awayToSection_mk_eq_iff` is the equivalence, on any nonempty open.
* `AlgebraicGeometry.Proj.exists_awayToSection_mk_eq`: finitely many sections on `D₊(f)` are
  fractions with a common denominator `fᴺ`.
* `AlgebraicGeometry.Proj.toSpecZero_preimage_basicOpen`: the inverse image of the basic open
  `D(r)` of a degree-zero element under `Proj A ⟶ Spec A₀` is the standard open `D₊(r)`.
* `AlgebraicGeometry.Proj.toSpecZero_appLE_basicOpen`: on `D₊(f)`, the functions pulled back
  along `Proj A ⟶ Spec A₀` are the fractions `a / 1`; globally, their values in the localizations
  are given by `AlgebraicGeometry.Proj.val_toSpecZero_appTop_apply`.
* `AlgebraicGeometry.Proj.toSpecCoeff`: the structural morphism `Proj A ⟶ Spec R` to the
  coefficient ring, with `AlgebraicGeometry.Proj.val_toSpecCoeff_appTop_apply`,
  `AlgebraicGeometry.Proj.val_appLE_apply`, `AlgebraicGeometry.Proj.awayι_toSpecCoeff`,
  `AlgebraicGeometry.Proj.toSpecCoeff_appLE_basicOpen` (on `D₊(f)` the coefficient `r` is the
  fraction `r / 1`), and `AlgebraicGeometry.Proj.map_toSpecCoeff`.
* `AlgebraicGeometry.Proj.toSpecCoeff_appTop_eq_zero_iff`: vanishing of a coefficient can be
  tested on any basic-open cover by homogeneous elements of positive degree.
* `AlgebraicGeometry.Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top`: if `A` is generated in degree
  one over `A₀`, the standard opens of degree-one elements cover `Proj A`.
* `ProjectiveSpectrum.exists_le_mem_notMem`: a projective point misses homogeneous elements of
  arbitrarily large degree.
* `AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen_of_mem`: under the morphism
  `X ⟶ Proj A` with global coordinates `f`, the inverse image of `D₊(s)`, for `s` homogeneous of
  any degree, is the locus where the global function `f s` is invertible.
* `ProjectiveSpectrum.ext_of_mem_pos`: positive-degree homogeneous elements determine a
  projective point, allowing comparison through its positive-degree coordinate opens.
* `ProjectiveSpectrum.mem_radical_of_zeroLocus_subset`: the homogeneous Nullstellensatz, for
  elements of the irrelevant ideal.
* `ProjectiveSpectrum.exists_pow_mul_eq_zero`: a homogeneous element which is locally zero on
  `D₊(g)` is killed by a power of `g`.
* `ProjectiveSpectrum.exists_mul_eq_pow_mul`: compatible homogeneous fractions whose standard opens
  cover `D₊(f)` glue to a single fraction with a power of `f` as denominator.
* `ProjectiveSpectrum.comap_extendOfIsLocalization` and
  `ProjectiveSpectrum.extendOfIsLocalization_comap`: if a graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ`
  exhibits `B` as a localization of `A` at `M`, the points of `Proj ℬ` are, through `f⁻¹`, the
  points of `Proj 𝒜` disjoint from `M`; the point over `x` is the extension of the homogeneous
  prime ideal of `x` (`ProjectiveSpectrum.extendOfIsLocalization`).
-/

public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.Proj

universe u

variable {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The whole affine chart maps into its standard open in projective spectrum. -/
theorem top_le_awayι_preimage_basicOpen {t : A} {d : ℕ}
    (ht : t ∈ 𝒜 d) (hd : 0 < d) : ⊤ ≤ awayι 𝒜 t ht hd ⁻¹ᵁ basicOpen 𝒜 t := by
  rw [← opensRange_awayι 𝒜 t ht hd]
  exact (Scheme.Hom.preimage_opensRange _).ge

/-- Pulling the sections of a standard projective chart back to its affine spectrum is the
canonical map from the chart ring to the global functions of its spectrum. -/
@[reassoc]
theorem awayToSection_comp_awayι_appLE {t : A} {d : ℕ} (ht : t ∈ 𝒜 d) (hd : 0 < d) :
    awayToSection 𝒜 t ≫ (awayι 𝒜 t ht hd).appLE (basicOpen 𝒜 t) ⊤
        (top_le_awayι_preimage_basicOpen ht hd) =
      (Scheme.ΓSpecIso _).inv := by
  have hchart : (basicOpenIsoSpec 𝒜 t ht hd).hom.appTop =
      (Scheme.ΓSpecIso _).hom ≫ awayToSection 𝒜 t ≫ (basicOpen 𝒜 t).topIso.inv := by
    rw [basicOpenIsoSpec_hom]
    exact basicOpenToSpec_app_top 𝒜 t
  have hι : (basicOpenIsoSpec 𝒜 t ht hd).hom ≫ awayι 𝒜 t ht hd = (basicOpen 𝒜 t).ι := by
    rw [← basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have hiso : IsIso ((basicOpenIsoSpec 𝒜 t ht hd).hom.appTop) :=
    (Scheme.Γ.mapIso (basicOpenIsoSpec 𝒜 t ht hd).op).isIso_hom
  have hpre := top_le_awayι_preimage_basicOpen ht hd
  have hmaps : (awayι 𝒜 t ht hd).appLE (basicOpen 𝒜 t) ⊤ hpre ≫
        (basicOpenIsoSpec 𝒜 t ht hd).hom.appTop = (basicOpen 𝒜 t).topIso.inv := by
    calc
      _ = ((basicOpenIsoSpec 𝒜 t ht hd).hom ≫ awayι 𝒜 t ht hd).appLE
          (basicOpen 𝒜 t) ⊤
          (le_top.trans ((TopologicalSpace.Opens.map (basicOpenIsoSpec 𝒜 t ht hd).hom.base).map
            (homOfLE hpre)).le) :=
        Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤ hpre le_top
      _ = (basicOpen 𝒜 t).topIso.inv := by
        have htop : ⊤ ≤ (basicOpen 𝒜 t).ι ⁻¹ᵁ basicOpen 𝒜 t :=
          (Scheme.Opens.ι_preimage_self _).ge
        refine (Scheme.Hom.congr_appLE _ hι _ _ _ htop).trans ?_
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        exact congrArg (Proj 𝒜).presheaf.map (Subsingleton.elim _ _)
  apply (cancel_mono ((basicOpenIsoSpec 𝒜 t ht hd).hom.appTop)).mp
  rw [Category.assoc, hmaps]
  rw [hchart, Iso.inv_hom_id_assoc]

/-- On an open mapped into a standard affine chart, a morphism to `Proj` factors through that
chart by the pullback of the chart ring. -/
@[reassoc]
theorem toSpecΓ_SpecMap_awayToSection_appLE_awayι {X : Scheme.{u}} (g : X ⟶ Proj 𝒜) {t : A} {d : ℕ}
    (ht : t ∈ 𝒜 d) (hd : 0 < d) {V : X.Opens} (hV : V ≤ g ⁻¹ᵁ basicOpen 𝒜 t) :
    V.toSpecΓ ≫ Spec.map (awayToSection 𝒜 t ≫ g.appLE (basicOpen 𝒜 t) V hV) ≫
      awayι 𝒜 t ht hd = V.ι ≫ g := by
  rw [Spec.map_comp, ← Category.assoc V.toSpecΓ, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    ← basicOpenToSpec, ← basicOpenIsoSpec_hom 𝒜 _ ht hd, awayι, Category.assoc,
    Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]

/-- An affine open `W` contained in the standard open `D₊(t)` maps to `Proj 𝒜` through the chart
`Spec 𝒜_(t)`, by the ring map that restricts a fraction `a / tⁿ` to `W`. -/
theorem fromSpec_eq_SpecMap_awayToSection_awayι {t : A} {d : ℕ} (ht : t ∈ 𝒜 d) (hd : 0 < d)
    {W : (Proj 𝒜).Opens} (hW : IsAffineOpen W) (h : W ≤ basicOpen 𝒜 t) :
    hW.fromSpec = Spec.map (awayToSection 𝒜 t ≫ (Proj 𝒜).presheaf.map (homOfLE h).op) ≫
      awayι 𝒜 t ht hd := by
  have : IsIso W.toSpecΓ := by rw [← hW.isoSpec_hom]; infer_instance
  rw [← cancel_epi W.toSpecΓ, hW.toSpecΓ_fromSpec]
  -- `toSpecΓ_SpecMap_awayToSection_appLE_awayι` for the identity of `Proj 𝒜`
  have := toSpecΓ_SpecMap_awayToSection_appLE_awayι (𝟙 (Proj 𝒜)) ht hd (V := W) h
  rw [Category.comp_id, Scheme.Hom.id_appLE] at this
  exact this.symm

/-- The standard open `D₊(t)` maps to `Proj 𝒜` through the chart `Spec 𝒜_(t)`, by the ring map
from `𝒜_(t)` to the sections over `D₊(t)`. -/
theorem fromSpec_basicOpen {t : A} {d : ℕ} (ht : t ∈ 𝒜 d) (hd : 0 < d)
    (hU : IsAffineOpen (basicOpen 𝒜 t)) :
    hU.fromSpec = Spec.map (awayToSection 𝒜 t) ≫ awayι 𝒜 t ht hd := by
  have hid : (Proj 𝒜).presheaf.map (homOfLE (le_refl (basicOpen 𝒜 t))).op = 𝟙 _ :=
    (Proj 𝒜).presheaf.map_id _
  rw [fromSpec_eq_SpecMap_awayToSection_awayι ht hd hU le_rfl, hid, Category.comp_id]

/-- Pullback through a projective affine chart evaluates its localized coordinate sections
by the morphism to the spectrum of the chart ring. -/
theorem comp_awayι_appLE_awayToSection {Y : Scheme.{u}} {t : A} {d : ℕ}
    (ht : t ∈ 𝒜 d) (hd : 0 < d) (g : Y ⟶ Spec (.of (Away 𝒜 t)))
    (h : ⊤ ≤ (g ≫ awayι 𝒜 t ht hd) ⁻¹ᵁ basicOpen 𝒜 t) (a : Away 𝒜 t) :
    (g ≫ awayι 𝒜 t ht hd).appLE (basicOpen 𝒜 t) ⊤ h (awayToSection 𝒜 t a) =
      ((Scheme.ΓSpecIso _).inv ≫ g.appTop) a := by
  have hg : g.appLE ⊤ ⊤ le_top = g.appTop := by
    exact g.appLE_eq_app
  have hpre := top_le_awayι_preimage_basicOpen ht hd
  have hcomp := Scheme.Hom.appLE_comp_appLE g (awayι 𝒜 t ht hd)
    (basicOpen 𝒜 t) ⊤ ⊤ hpre le_top
  have hmaps : (g ≫ awayι 𝒜 t ht hd).appLE (basicOpen 𝒜 t) ⊤ h =
      (awayι 𝒜 t ht hd).appLE (basicOpen 𝒜 t) ⊤ hpre ≫ g.appTop := by
    rw [← hg]
    exact hcomp.symm
  rw [hmaps, ← ConcreteCategory.comp_apply, ← Category.assoc,
    awayToSection_comp_awayι_appLE]

/-- The `R`-point of `Proj A` with homogeneous coordinates `φ : A →+* R`, read on the standard
chart `D₊(f)`, does not depend on the homogeneous element `f` of positive degree with `φ f` a
unit: both charts give the point read on `D₊(fg)`. -/
theorem SpecMap_awayLift_awayι_eq {R : Type u} [CommRing R] (φ : A →+* R) {f g : A} {m m' : ℕ}
    (f_deg : f ∈ 𝒜 m) (hm : 0 < m) (g_deg : g ∈ 𝒜 m') (hm' : 0 < m') (hf : IsUnit (φ f))
    (hg : IsUnit (φ g)) :
    Spec.map (CommRingCat.ofHom (Away.lift 𝒜 φ hf)) ≫ awayι 𝒜 f f_deg hm =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 φ hg)) ≫ awayι 𝒜 g g_deg hm' := by
  have hfg : IsUnit (φ (f * g)) := by rw [map_mul]; exact hf.mul hg
  rw [← Away.lift_comp_awayMap φ g_deg rfl hfg hf,
    ← Away.lift_comp_awayMap φ f_deg (mul_comm f g) hfg hg, CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    SpecMap_awayMap_awayι, SpecMap_awayMap_awayι]
  -- the two charts `D₊(fg)` differ only in the order of the degree `m + m'` of `fg`
  congr 2
  exact add_comm m m'

/-- The `R`-point of `Proj ℬ` with homogeneous coordinates `φ : B →+* R`, read on the standard
chart `D₊(t)` for `t = f s`, followed by `Proj.map f`, is the point of `Proj 𝒜` with homogeneous
coordinates `φ ∘ f`, read on the standard chart `D₊(s)`. -/
theorem SpecMap_awayLift_awayι_comp_map {R : Type u} [CommRing R] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) {s : A} {d : ℕ}
    (hs : s ∈ 𝒜 d) (hd : 0 < d) {t : B} (ht : t ∈ ℬ d) (hst : f s = t) (φ : B →+* R)
    (hφt : IsUnit (φ t)) (hφs : IsUnit ((φ.comp f.toRingHom) s)) :
    Spec.map (CommRingCat.ofHom (Away.lift ℬ φ hφt)) ≫ awayι ℬ t ht hd ≫ map f hf =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (φ.comp f.toRingHom) hφs)) ≫ awayι 𝒜 s hs hd := by
  subst hst
  rw [awayι_comp_map _ _ hd _ hs, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    Away.lift_comp_map]

/-- The standard chart of `Proj ℬ` at `t = f s` followed by `Proj.map f` factors through the chart
at `s` by the map sending `a / sⁿ` to `f a / tⁿ`. This is `Proj.awayι_comp_map` for an element `t`
that is only propositionally equal to `f s`. -/
theorem exists_awayι_comp_map (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) {s : A} {t : B}
    {d : ℕ} (hd : 0 < d) (hs : s ∈ 𝒜 d) (ht : t ∈ ℬ d) (hst : f s = t) :
    ∃ θ : Away 𝒜 s →+* Away ℬ t,
      awayι ℬ t ht hd ≫ map f hf = Spec.map (CommRingCat.ofHom θ) ≫ awayι 𝒜 s hs hd ∧
        ∀ (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)),
          θ (Away.mk 𝒜 hs n a ha) = Away.mk ℬ ht n (f a) (f.map_mem ha) := by
  subst hst
  exact ⟨Away.map f s, awayι_comp_map f hf hd s hs, fun n a ha ↦ Away.map_mk f s hs n a ha⟩

section PointMap

open _root_.ProjectiveSpectrum HomogeneousIdeal

/-- The point map on projective spectra pulls homogeneous primes back along the graded map. -/
@[simp]
theorem map_asHomogeneousIdeal (f : 𝒜 →+*ᵍ ℬ)
    (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) (y : ProjectiveSpectrum ℬ) :
    (Proj.map f hf y : ProjectiveSpectrum 𝒜).asHomogeneousIdeal =
      y.asHomogeneousIdeal.comap f :=
  -- Mathlib's `Proj.map` uses `ProjectiveSpectrum.comap f hf` as its base map,
  -- whose `toFun` is `ProjectiveSpectrum.comapFun f hf`.
  ProjectiveSpectrum.comapFun_asHomogeneousIdeal f hf y

/-- The inverse image of a projective zero locus is cut out by the images of its equations. -/
theorem preimage_map_zeroLocus (f : 𝒜 →+*ᵍ ℬ)
    (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) (I : Ideal A) :
    Proj.map f hf ⁻¹' (zeroLocus 𝒜 I) = zeroLocus ℬ (I.map f.toRingHom) := by
  refine Set.ext fun (y : ProjectiveSpectrum ℬ) ↦ ?_
  refine (mem_zeroLocus 𝒜 (Proj.map f hf y) I).trans ?_
  rw [map_asHomogeneousIdeal f hf y]
  refine Iff.trans ?_ (mem_zeroLocus ℬ y _).symm
  exact (Ideal.map_le_iff_le_comap (f := f.toRingHom) (I := I)
    (K := y.asHomogeneousIdeal.toIdeal)).symm

end PointMap

/-- `Proj.map f` lies over `Spec` of the ring homomorphism `𝒜 0 →+* ℬ 0` induced by `f` on the
degree-zero parts. -/
@[reassoc (attr := simp)]
theorem map_toSpecZero (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤
    (HomogeneousIdeal.irrelevant 𝒜).map f) :
    map f hf ≫ toSpecZero 𝒜 =
      toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  refine (mapAffineOpenCover f hf).openCover.hom_ext _ _ fun ⟨i, x, hx⟩ ↦ ?_
  -- the chart of `mapAffineOpenCover` at `⟨i, x⟩` is `awayι ℬ (f x)`, by definition
  have hpos : 0 < (i : ℕ) := i.property
  have key : awayι ℬ (f x) (f.map_mem hx) hpos ≫ map f hf ≫ toSpecZero 𝒜 =
      awayι ℬ (f x) (f.map_mem hx) hpos ≫ toSpecZero ℬ ≫
        Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
    rw [awayι_comp_map_assoc f hf hpos x hx, awayι_toSpecZero, awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have h𝒜 : fromZeroRingHom 𝒜 (.powers x) a = Away.mk 𝒜 hx 0 a (by simp) := by
      ext
      exact (Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])).symm
    rw [h𝒜, Away.map_mk]
    exact Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])
  exact key

/-- `Proj.map f` depends only on the graded ring homomorphism `f`, and not on the proof that the
irrelevant ideal of the target is contained in the ideal generated by the image of the irrelevant
ideal of the source. -/
theorem map_congr {f g : 𝒜 →+*ᵍ ℬ} (hfg : f = g)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) :
    map f hf = map g hg := by
  subst hfg
  rfl

/-- Mutually inverse graded ring homomorphisms `f : 𝒜 →+*ᵍ ℬ` and `g : ℬ →+*ᵍ 𝒜` induce mutually
inverse morphisms `Proj.map f` and `Proj.map g`. -/
noncomputable def mapIso (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : Function.RightInverse g f)
    (hgf : Function.LeftInverse g f) : Proj ℬ ≅ Proj 𝒜 where
  hom := map f (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective)
  inv := map g (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective)
  hom_inv_id := by
    rw [← map_comp]
    convert map_id (𝒜 := ℬ)
    exact GradedRingHom.ext hfg
  inv_hom_id := by
    rw [← map_comp]
    convert map_id (𝒜 := 𝒜)
    exact GradedRingHom.ext hgf

@[simp]
theorem mapIso_hom (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : Function.RightInverse g f)
    (hgf : Function.LeftInverse g f) :
    (mapIso f g hfg hgf).hom =
      map f (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) :=
  (rfl)

@[simp]
theorem mapIso_inv (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : Function.RightInverse g f)
    (hgf : Function.LeftInverse g f) :
    (mapIso f g hfg hgf).inv =
      map g (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective) :=
  (rfl)

variable (𝒜) in
/-- **Degree-zero basic opens.** The inverse image under `Proj A ⟶ Spec A₀` of the basic open
`D(r)` of a degree-zero element `r` is the standard open `D₊(r)` of `Proj A`: the points `x` with
`r ∉ x`. -/
@[simp]
theorem toSpecZero_preimage_basicOpen (r : 𝒜 0) :
    toSpecZero 𝒜 ⁻¹ᵁ PrimeSpectrum.basicOpen r = basicOpen 𝒜 (r : A) := by
  ext x
  -- `x` lies in some standard chart `D₊(f)` with `f` homogeneous of positive degree.
  obtain ⟨i, hi, f, f_deg, hfx⟩ : ∃ i > 0, ∃ f ∈ 𝒜 i, f ∉ x.asHomogeneousIdeal := by
    by_contra! h
    exact x.not_irrelevant_le (toIdeal_le_toIdeal_iff.mp
      ((HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr h))
  obtain ⟨z, rfl⟩ : x ∈ (awayι 𝒜 f f_deg hi).opensRange := by rwa [opensRange_awayι]
  have h₁ : awayι 𝒜 f f_deg hi z ∈ toSpecZero 𝒜 ⁻¹ᵁ PrimeSpectrum.basicOpen r ↔
      z ∈ (PrimeSpectrum.basicOpen (fromZeroRingHom 𝒜 _ r) : (Spec (.of (Away 𝒜 f))).Opens) := by
    have h := Scheme.Hom.comp_preimage (awayι 𝒜 f f_deg hi) (toSpecZero 𝒜)
      (PrimeSpectrum.basicOpen r)
    rw [awayι_toSpecZero, SpecMap_preimage_basicOpen] at h
    rw [← Scheme.Hom.mem_preimage, ← h, CommRingCat.ofHom_apply]
    -- the sides differ only in typing `D(r / 1)` as an open of `Spec` or of the prime spectrum
    rfl
  -- On `D₊(f)`, the standard open `D₊(r) = D₊(r f)` is cut out by `(r f)ⁱ / fⁱ = (r / 1)ⁱ`.
  have hrf : (r : A) * f ∈ 𝒜 i := by simpa using SetLike.mul_mem_graded r.property f_deg
  have helem : Away.isLocalizationElem f_deg hrf = fromZeroRingHom 𝒜 _ r ^ i := by
    apply val_injective
    -- `fromZeroRingHom` sends `r` to the fraction `r / 1`
    have hr : (fromZeroRingHom 𝒜 (Submonoid.powers f) r).val = Localization.mk (r : A) 1 := by
      simp only [fromZeroRingHom]
      exact val_mk _
    rw [Away.val_mk, val_pow, hr, Localization.mk_pow, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp [mul_pow, mul_comm]⟩
  have h₂ : awayι 𝒜 f f_deg hi z ∈ basicOpen 𝒜 (r : A) ↔
      z ∈ (PrimeSpectrum.basicOpen (fromZeroRingHom 𝒜 _ r) : (Spec (.of (Away 𝒜 f))).Opens) := by
    have hzf : awayι 𝒜 f f_deg hi z ∈ basicOpen 𝒜 f := opensRange_awayι 𝒜 f f_deg hi ▸ ⟨z, rfl⟩
    rw [← PrimeSpectrum.basicOpen_pow _ i hi, ← helem,
      ← awayι_preimage_basicOpen 𝒜 f_deg hi hrf hi]
    exact ⟨fun h ↦ (basicOpen_mul 𝒜 _ _).ge ⟨h, hzf⟩, fun h ↦ ((basicOpen_mul 𝒜 _ _).le h).1⟩
  exact h₁.trans h₂.symm

variable (𝒜) in
/-- **Constants on a standard chart.** On the chart `D₊(f)`, for `f` homogeneous of positive degree,
the functions pulled back from `Spec A₀` along `Proj A ⟶ Spec A₀` are the fractions `a / 1` of
degree-zero elements `a`. -/
theorem toSpecZero_appLE_basicOpen {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m) :
    (toSpecZero 𝒜).appLE ⊤ (basicOpen 𝒜 f) le_top =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (fromZeroRingHom 𝒜 _) ≫ awayToSection 𝒜 f := by
  -- compose with the isomorphism `Γ(Proj A, D₊(f)) ≅ Γ(D₊(f), ⊤)` given by the inclusion
  rw [← cancel_mono ((basicOpen 𝒜 f).ι.appLE (basicOpen 𝒜 f) ⊤ (basicOpen 𝒜 f).ι_preimage_self.ge)]
  refine (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans ?_
  -- on `D₊(f) ≅ Spec A_(f)`, the structure map is `Spec` of `A₀ → A_(f)`
  have hι : (basicOpen 𝒜 f).ι ≫ toSpecZero 𝒜 = (basicOpenIsoSpec 𝒜 f f_deg hm).hom ≫
      Spec.map (CommRingCat.ofHom (fromZeroRingHom 𝒜 _)) := by
    rw [← awayι_toSpecZero 𝒜 f f_deg hm, ← basicOpenIsoSpec_inv_ι]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  -- The proof of `⊤ ≤ ⊤` carried by the restriction map has type `⊤ ≤ f ⁻¹ᵁ ⊤` only up to
  -- unfolding `Scheme.Hom.preimage`, so `Scheme.Hom.appLE_eq_app` is applied by unification
  -- rather than by `rw`; the middle term is fixed to `appTop`, whose codomain is `Γ(_, ⊤)`
  -- rather than `Γ(_, f ⁻¹ᵁ ⊤)`.
  refine Eq.trans (b := Scheme.Hom.appTop _) (Scheme.Hom.appLE_eq_app _) ?_
  -- The `show` reads `basicOpenToSpec_app_top`, stated for `app ⊤`, through the abbreviation
  -- `appTop`.
  rw [hι, Scheme.Hom.comp_appTop, basicOpenIsoSpec_hom,
    show (basicOpenToSpec 𝒜 f).appTop = _ from basicOpenToSpec_app_top 𝒜 f, ← Category.assoc,
    Scheme.ΓSpecIso_naturality]
  simp only [Category.assoc, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
  -- both sides restrict along the inclusion `D₊(f) ≤ ι '' ⊤`, and inclusions of opens are unique
  rfl

/-- **Constants are the fractions `a / 1`.** The global function on `Proj A` pulled back from the
degree-zero element `a` of `A₀` along `Proj A ⟶ Spec A₀` takes the value `a / 1` in the
localization at every point. -/
theorem val_toSpecZero_appTop_apply (a : 𝒜 0) (x : (⊤ : (Proj 𝒜).Opens)) :
    (((toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso _).inv a)).val x).val = Localization.mk (a : A) 1
        := by
  -- `x` lies in a standard chart `D₊(f)`, on which the function is `a / 1`
  obtain ⟨m, hm, f, f_deg, hfx⟩ : ∃ m > 0, ∃ f ∈ 𝒜 m, f ∉ x.val.asHomogeneousIdeal := by
    by_contra! h
    exact x.val.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr h)
  have h := ConcreteCategory.congr_hom (toSpecZero_appLE_basicOpen 𝒜 f_deg hm)
    ((Scheme.ΓSpecIso _).inv a)
  -- restriction to `D₊(f)` keeps the value at `x`
  have e : (((toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso _).inv a)).val x).val = _ :=
    congrArg (fun s : Γ(Proj 𝒜, basicOpen 𝒜 f) ↦ (s.val ⟨x.val, hfx⟩).val) h
  refine e.trans ?_
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  -- `awayToSection` sends `a / 1` to the function whose value at each point is the fraction
  -- `a / 1`, by definition of `fromZeroRingHom` and `awayToSection`
  rfl

variable (𝒜) in
/-- **Generation in degree one.** If `A` is generated by `A₁` as an `A₀`-algebra, the standard
opens `D₊(f)` of the elements `f ∈ A₁` cover `Proj A`. -/
theorem iSup_basicOpen_eq_top_of_adjoin_eq_top (h : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤) :
    ⨆ f : 𝒜 1, basicOpen 𝒜 (f : A) = ⊤ :=
  iSup_basicOpen_eq_top' 𝒜 _ (fun f ↦ ⟨1, f.property⟩) (by rwa [Subtype.range_coe_subtype])

section

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

variable (𝒜) in
/-- The standard open `D₊(f)` is contained in `D₊(fⁿ)` for every `n : ℕ` (including `n = 0`,
where `D₊(1) = ⊤`). -/
theorem le_basicOpen_pow (f : A) (n : ℕ) :
    basicOpen 𝒜 f ≤ basicOpen 𝒜 (f ^ n) :=
  fun x hx hpow ↦ hx (x.isPrime.mem_of_pow_mem n hpow)

/-- For `f` homogeneous of positive degree, the standard open `D₊(f)` is empty exactly when `f` is
nilpotent. -/
theorem basicOpen_eq_bot_iff_isNilpotent {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    basicOpen 𝒜 f = ⊥ ↔ IsNilpotent f := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ eq_bot_iff.mpr ?_⟩
  · have : IsEmpty (Spec (.of (Away 𝒜 f))) := by
      rw [← opensRange_awayι 𝒜 f hf hm] at h
      exact ⟨fun x ↦ TopologicalSpace.Opens.mem_bot.mp (h.le ⟨x, rfl⟩)⟩
    have : Subsingleton (Away 𝒜 f) := PrimeSpectrum.isEmpty_iff_subsingleton.mp this
    have h1 : (0 : Localization.Away f) = 1 := by
      rw [← val_zero (𝒜 := 𝒜), Subsingleton.elim (0 : Away 𝒜 f) 1, val_one]
    exact (IsLocalization.subsingleton_iff (M := .powers f)).mp (subsingleton_of_zero_eq_one h1)
  · simpa [hn] using le_basicOpen_pow 𝒜 f n

variable (𝒜) in
/-- The standard chart `Spec A_{(f)} ⟶ Proj A` does not depend on the degree in which `f` is
regarded as homogeneous. (Only `f = 0` is homogeneous of two different degrees.) -/
theorem awayι_eq_awayι {f : A} {m n : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (hf' : f ∈ 𝒜 n) (hn : 0 < n) :
    awayι 𝒜 f hf hm = awayι 𝒜 f hf' hn := by
  rw [← basicOpenIsoSpec_inv_ι, ← basicOpenIsoSpec_inv_ι, Iso.inv_comp_eq, basicOpenIsoSpec_hom,
    ← basicOpenIsoSpec_hom 𝒜 f hf' hn, Iso.hom_inv_id_assoc]

/-- Two morphisms out of the standard charts `D₊(f)` and `D₊(g)` of `Proj A` agree on the overlap
`D₊(f) ×_{Proj A} D₊(g)` as soon as they agree on the chart `D₊(fg)`, embedded in both through the
localization maps `A_{(f)} → A_{(fg)}` and `A_{(g)} → A_{(fg)}`. This is the compatibility
condition for gluing morphisms along standard charts. -/
theorem pullback_fst_awayι_comp_eq_snd_comp {Y : Scheme.{u}} {f g : A} {m m' : ℕ}
    (f_deg : f ∈ 𝒜 m) (hm : 0 < m) (g_deg : g ∈ 𝒜 m') (hm' : 0 < m')
    {u : Spec (.of (Away 𝒜 f)) ⟶ Y} {v : Spec (.of (Away 𝒜 g)) ⟶ Y}
    (h : Spec.map (CommRingCat.ofHom (awayMap 𝒜 g_deg rfl)) ≫ u =
      Spec.map (CommRingCat.ofHom (awayMap 𝒜 f_deg (mul_comm f g))) ≫ v) :
    Limits.pullback.fst (awayι 𝒜 f f_deg hm) (awayι 𝒜 g g_deg hm') ≫ u =
      Limits.pullback.snd _ _ ≫ v := by
  rwa [← cancel_epi (pullbackAwayιIso 𝒜 f_deg hm g_deg hm' rfl).inv,
    pullbackAwayιIso_inv_fst_assoc, pullbackAwayιIso_inv_snd_assoc]

/-- On the standard chart `D₊(f)`, the function `g / fⁿ` takes the value `g / fⁿ` in the
localization at each point. -/
theorem val_awayToSection_mk_apply {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ) (g : A)
    (hg : g ∈ 𝒜 (n • d)) (x : basicOpen 𝒜 f) :
    ((awayToSection 𝒜 f (Away.mk 𝒜 hf n g hg)).val x).val =
      Localization.mk g ⟨f ^ n, fun h ↦ x.property (x.val.isPrime.mem_of_pow_mem n h)⟩ :=
  (rfl)

/-- On `D₊(f) ⊓ D₊(f')`, the functions `g / fⁿ` and `g' / f'ⁿ'` agree when
`fⁿ g' = f'ⁿ' g`. -/
theorem map_awayToSection_mk_eq_map_awayToSection_mk {f f' : A} {d d' : ℕ} (hf : f ∈ 𝒜 d)
    (hf' : f' ∈ 𝒜 d') (n n' : ℕ) (g g' : A) (hg : g ∈ 𝒜 (n • d)) (hg' : g' ∈ 𝒜 (n' • d'))
    (h : f ^ n * g' = f' ^ n' * g) :
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : basicOpen 𝒜 f ⊓ basicOpen 𝒜 f' ≤ _)).op
        (awayToSection 𝒜 f (Away.mk 𝒜 hf n g hg)) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : basicOpen 𝒜 f ⊓ basicOpen 𝒜 f' ≤ _)).op
        (awayToSection 𝒜 f' (Away.mk 𝒜 hf' n' g' hg')) := by
  refine Proj.ext _ _ _ (funext fun x ↦ val_injective _ ?_)
  refine (val_awayToSection_mk_apply _ _ _ _ ⟨x.val, x.property.1⟩).trans
    ((Localization.mk_eq_mk_iff.mpr ?_).trans
      (val_awayToSection_mk_apply _ _ _ _ ⟨x.val, x.property.2⟩).symm)
  exact Localization.r_iff_exists.mpr ⟨1, by simp [h, mul_comm]⟩

/-- **Change of denominator** for functions on `Proj`: on an open contained in `D₊(f)` and in
`D₊(g)`, the function `p / g` times `g / fⁿ` is `p / fⁿ`. -/
theorem map_awayToSection_mk_mul_map_awayToSection_mk {f g p : A} {d e n : ℕ} (hf : f ∈ 𝒜 d)
    (hg : g ∈ 𝒜 e) (hgn : g ∈ 𝒜 (n • d)) (hp : p ∈ 𝒜 (1 • e)) (hpn : p ∈ 𝒜 (n • d))
    {U : (Proj 𝒜).Opens} (hUf : U ≤ basicOpen 𝒜 f) (hUg : U ≤ basicOpen 𝒜 g) :
    (Proj 𝒜).presheaf.map (homOfLE hUg).op (awayToSection 𝒜 g (Away.mk 𝒜 hg 1 p hp)) *
        (Proj 𝒜).presheaf.map (homOfLE hUf).op (awayToSection 𝒜 f (Away.mk 𝒜 hf n g hgn)) =
      (Proj 𝒜).presheaf.map (homOfLE hUf).op (awayToSection 𝒜 f (Away.mk 𝒜 hf n p hpn)) := by
  refine Proj.ext _ _ _ (funext fun x ↦ val_injective _ ?_)
  -- Restriction and multiplication of functions on `Proj` are pointwise.
  refine (val_mul _ _).trans ((congrArg₂ (· * ·)
    (val_awayToSection_mk_apply hg 1 p hp ⟨x.val, hUg x.property⟩)
    (val_awayToSection_mk_apply hf n g hgn ⟨x.val, hUf x.property⟩)).trans
    (.trans ?_ (val_awayToSection_mk_apply hf n p hpn ⟨x.val, hUf x.property⟩).symm))
  rw [Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp; ring⟩)

/-- **Change of denominator, pulled back**: for a morphism `φ` to `Proj` and an open `V` mapping
into `D₊(f)` and `D₊(g)`, the pullbacks of `p / g` and `g / fⁿ` multiply to the pullback of
`p / fⁿ`. -/
theorem appLE_awayToSection_mk_mul_appLE_awayToSection_mk {X : Scheme.{u}} (φ : X ⟶ Proj 𝒜)
    {f g p : A} {d e n : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hgn : g ∈ 𝒜 (n • d))
    (hp : p ∈ 𝒜 (1 • e)) (hpn : p ∈ 𝒜 (n • d)) {V : X.Opens}
    (hVf : V ≤ φ ⁻¹ᵁ basicOpen 𝒜 f) (hVg : V ≤ φ ⁻¹ᵁ basicOpen 𝒜 g) :
    φ.appLE _ V hVg (awayToSection 𝒜 g (Away.mk 𝒜 hg 1 p hp)) *
        φ.appLE _ V hVf (awayToSection 𝒜 f (Away.mk 𝒜 hf n g hgn)) =
      φ.appLE _ V hVf (awayToSection 𝒜 f (Away.mk 𝒜 hf n p hpn)) := by
  have hV : V ≤ φ ⁻¹ᵁ (basicOpen 𝒜 f ⊓ basicOpen 𝒜 g) := le_inf hVf hVg
  have h := congrArg (φ.appLE (basicOpen 𝒜 f ⊓ basicOpen 𝒜 g) V hV)
    (map_awayToSection_mk_mul_map_awayToSection_mk hf hg hgn hp hpn inf_le_left inf_le_right)
  rw [← φ.map_appLE hV (homOfLE inf_le_right).op, ← φ.map_appLE hV (homOfLE inf_le_left).op]
  simpa only [map_mul, CommRingCat.comp_apply] using h

/-- **Equality of fractions on a nonempty open.** On a nonempty open contained in `D₊(f)` and in
`D₊(f')`, the functions `g / fⁿ` and `g' / f'ⁿ'` on `Proj` of a graded domain agree if and only if
`fⁿ g' = f'ⁿ' g`. -/
theorem map_awayToSection_mk_eq_iff [IsDomain A] {f f' : A} {d d' : ℕ} (hf : f ∈ 𝒜 d)
    (hf' : f' ∈ 𝒜 d') (n n' : ℕ) (g g' : A) (hg : g ∈ 𝒜 (n • d)) (hg' : g' ∈ 𝒜 (n' • d'))
    {V : (Proj 𝒜).Opens} [Nonempty V] (hV : V ≤ basicOpen 𝒜 f) (hV' : V ≤ basicOpen 𝒜 f') :
    (Proj 𝒜).presheaf.map (homOfLE hV).op (awayToSection 𝒜 f (Away.mk 𝒜 hf n g hg)) =
        (Proj 𝒜).presheaf.map (homOfLE hV').op (awayToSection 𝒜 f' (Away.mk 𝒜 hf' n' g' hg')) ↔
      f ^ n * g' = f' ^ n' * g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty V›
    have hx := congrArg (fun s : Γ(Proj 𝒜, V) ↦ (s.val x).val) h
    replace hx := (val_awayToSection_mk_apply hf n g hg ⟨x.val, hV x.property⟩).symm.trans
      (hx.trans (val_awayToSection_mk_apply hf' n' g' hg' ⟨x.val, hV' x.property⟩))
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp hx)
    exact (mul_left_cancel₀ (fun h0 ↦ c.property (by rw [h0]; exact Ideal.zero_mem _)) hc).symm
  · have := congrArg ((Proj 𝒜).presheaf.map (homOfLE (le_inf hV hV')).op)
      (map_awayToSection_mk_eq_map_awayToSection_mk hf hf' n n' g g' hg hg' h)
    simpa only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] using this

/-- On the standard open of a homogeneous element of positive degree, finitely many sections have a
common denominator: they are `cⱼ / fᴺ` with `N` positive. -/
theorem exists_awayToSection_mk_eq {ι : Type*} [Finite ι] {f : A} {d : ℕ} (hf : f ∈ 𝒜 d)
    (hd : 0 < d) (s : ι → Γ(Proj 𝒜, basicOpen 𝒜 f)) :
    ∃ N ≠ 0, ∃ c : ι → 𝒜 (N • d), ∀ j, s j =
      awayToSection 𝒜 f (Away.mk 𝒜 hf N (c j) (c j).property) := by
  cases nonempty_fintype ι
  have hs (j : ι) : ∃ n c, ∃ hc : c ∈ 𝒜 (n • d), s j = awayToSection 𝒜 f (Away.mk 𝒜 hf n c hc) := by
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (basicOpenIsoAway 𝒜 f hf hd).hom).2 (s j)
    obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective 𝒜 hf y
    exact ⟨n, c, hc, hy.symm⟩
  choose n c hc hs using hs
  let N := Finset.univ.sup n + 1
  have hN (j : ι) : N - n j + n j = N :=
    Nat.sub_add_cancel ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.le_succ _))
  refine ⟨N, Nat.succ_ne_zero _, fun j ↦ ⟨f ^ (N - n j) * c j, ?_⟩, fun j ↦ ?_⟩
  · have := SetLike.mul_mem_graded (SetLike.pow_mem_graded (N - n j) hf) (hc j)
    rwa [← add_smul, hN] at this
  · rw [hs]
    congr 1
    refine val_injective _ ?_
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [← mul_assoc, ← pow_add, add_comm (n j), hN]

/-- On the standard chart `D₊(f)`, the function `g / fⁿ` is invertible exactly on `D₊(fg)`. -/
theorem basicOpen_awayToSection_mk {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ) (g : A)
    (hg : g ∈ 𝒜 (n • d)) :
    (Proj 𝒜).basicOpen (awayToSection 𝒜 f (Away.mk 𝒜 hf n g hg)) = basicOpen 𝒜 (f * g) := by
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe, basicOpen_mul, TopologicalSpace.Opens.mem_inf]
  by_cases hp : p ∈ basicOpen 𝒜 f
  · -- the germ of `g / fⁿ` at `p` is `g / fⁿ` in the homogeneous localization at `p`
    rw [Scheme.mem_basicOpen _ _ _ hp]
    have h := ConcreteCategory.congr_hom (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 f p hp)
      (Away.mk 𝒜 hf n g hg)
    -- `erw`: the germ map of the scheme `Proj 𝒜` is that of its structure sheaf only up to
    -- unfolding the scheme structure
    erw [h]
    refine (MulEquiv.isUnit_map (Proj.stalkIso' 𝒜 p).symm.toMulEquiv
      (x := mapId 𝒜 (Submonoid.powers_le.mpr hp) (Away.mk 𝒜 hf n g hg))).trans ?_
    rw [← isUnit_iff_isUnit_val]
    -- `erw`: the homogeneous prime of `p` is read through the same identification
    erw [Away.mk, map_mk, val_mk, Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
    exact ⟨fun h ↦ ⟨hp, h⟩, And.right⟩
  · simp only [hp, false_and, iff_false]
    exact fun h ↦ hp ((Proj 𝒜).basicOpen_le _ h)

end

section Coeff

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The structural morphism to the spectrum of the coefficient ring of a graded algebra. -/
noncomputable def toSpecCoeff : Proj 𝒜 ⟶ Spec (.of R) :=
  toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))

/-- The coefficient structure map factors through the degree-zero spectrum. -/
theorem toSpecCoeff_def :
    toSpecCoeff 𝒜 = toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0))) := (rfl)

/-- A morphism defined by global homogeneous coordinates preserves its coefficient map. -/
@[reassoc]
theorem fromOfGlobalSections_toSpecCoeff {X : Scheme.{u}} (f : A →+* Γ(X, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) :
    fromOfGlobalSections 𝒜 f hf ≫ toSpecCoeff 𝒜 =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (f.comp (algebraMap R A))) := by
  rw [toSpecCoeff_def, ← Category.assoc, fromOfGlobalSections_toSpecZero,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3

/-- **Coefficients are the fractions `r / 1`.** The global function on `Proj A` pulled back from
`r ∈ R` along `Proj A ⟶ Spec R` takes the value `r / 1` in the localization at every point. -/
theorem val_toSpecCoeff_appTop_apply (r : R) (x : (⊤ : (Proj 𝒜).Opens)) :
    (((toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv r)).val x).val =
      Localization.mk (algebraMap R A r) 1 := by
  rw [toSpecCoeff_def, Scheme.Hom.comp_appTop, ← ConcreteCategory.comp_apply, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  exact (val_toSpecZero_appTop_apply (algebraMap R (𝒜 0) r) x).trans
    (congrArg (Localization.mk · 1) (SetLike.GradeZero.coe_algebraMap 𝒜 r))

/-- A function `r` on an affine open `U` of a scheme `X`, pulled back along a morphism
`g = Proj ℬ ⟶ Spec Γ(X, U) ⟶ X` to an open `V ≤ g⁻¹ U`, takes the value `r / 1` at every
point. -/
theorem val_appLE_apply {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {B : Type u}
    [CommRing B] [Algebra Γ(X, U) B] (ℬ : ℕ → Submodule Γ(X, U) B) [GradedAlgebra ℬ]
    (g : Proj ℬ ⟶ X) (hg : g = toSpecCoeff ℬ ≫ hU.fromSpec) {V : (Proj ℬ).Opens}
    (e : V ≤ g ⁻¹ᵁ U) (r : Γ(X, U)) (x : V) :
    ((g.appLE U V e r).val x).val = Localization.mk (algebraMap Γ(X, U) B r) 1 := by
  subst hg
  rw [Scheme.Hom.comp_appLE, hU.fromSpec_app_self, Category.assoc]
  -- `toSpecCoeff ℬ` lands in `Spec (.of Γ(X, U))`, which is `Spec Γ(X, U)` only up to
  -- unfolding `CommRingCat.of`, so the rewrite must see through it
  erw [Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE, ← Category.assoc, ConcreteCategory.comp_apply]
  -- restriction of functions on `Proj ℬ` keeps their values
  exact val_toSpecCoeff_appTop_apply ℬ r ⟨x.val, trivial⟩

/-- The coefficient morphism on a standard affine chart is the chart's coefficient map. -/
@[reassoc (attr := simp)]
theorem awayι_toSpecCoeff {f : A} {n : ℕ} (hf : f ∈ 𝒜 n) (hn : 0 < n) :
    awayι 𝒜 f hf hn ≫ toSpecCoeff 𝒜 =
      Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 f))) := by
  rw [toSpecCoeff, awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← algebraMap_eq_comp]

/-- **Coefficients on a standard chart.** On the chart `D₊(f)`, for `f` homogeneous of positive
degree, the function pulled back from `r ∈ R` along `Proj A ⟶ Spec R` is the fraction `r / 1`. -/
theorem toSpecCoeff_appLE_basicOpen {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m) (r : R) :
    (toSpecCoeff 𝒜).appLE ⊤ (basicOpen 𝒜 f) le_top ((Scheme.ΓSpecIso (.of R)).inv r) =
      awayToSection 𝒜 f (algebraMap R (Away 𝒜 f) r) := by
  -- `toSpecCoeff` factors through `Spec A₀`, on whose global functions `r` is `r / 1`
  have hcomp : (toSpecCoeff 𝒜).appLE ⊤ (basicOpen 𝒜 f) le_top =
      (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))).appTop ≫
        (toSpecZero 𝒜).appLE ⊤ (basicOpen 𝒜 f) le_top :=
    Scheme.Hom.comp_appLE (toSpecZero 𝒜) _ ⊤ (basicOpen 𝒜 f) le_top
  rw [hcomp, ← ConcreteCategory.comp_apply, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, toSpecZero_appLE_basicOpen 𝒜 f_deg hm, Iso.inv_hom_id_assoc]
  -- the scalars of `Away 𝒜 f` are by definition those of `A₀` followed by the fractions `a / 1`
  rfl

/-- A coefficient vanishes on Proj precisely when it vanishes in the degree-zero
localizations of the members of any basic-open cover by homogeneous elements of positive degree. -/
theorem toSpecCoeff_appTop_eq_zero_iff {ι : Type*} (x : ι → A) {d : ι → ℕ}
    (hx : ∀ i, x i ∈ 𝒜 (d i)) (hd : ∀ i, 0 < d i)
    (hcover : ⨆ i, basicOpen 𝒜 (x i) = ⊤) (r : R) :
    (toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv r) = 0 ↔
      ∀ i, algebraMap R (Away 𝒜 (x i)) r = 0 := by
  have hlocal (i : ι) :
      (Proj 𝒜).presheaf.map (homOfLE (show basicOpen 𝒜 (x i) ≤ ⊤ from le_top)).op
        ((toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = 0 ↔
        algebraMap R (Away 𝒜 (x i)) r = 0 := by
    have happ : (toSpecCoeff 𝒜).appTop =
        (toSpecCoeff 𝒜).appLE ⊤ ⊤ (toSpecCoeff 𝒜).preimage_top.ge :=
      (toSpecCoeff 𝒜).app_eq_appLE
    rw [← CommRingCat.comp_apply, happ, Scheme.Hom.appLE_map]
    rw [toSpecCoeff_appLE_basicOpen 𝒜 (hx i) (hd i),
      ← basicOpenIsoAway_hom 𝒜 _ (hx i) (hd i)]
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective
  constructor
  · intro h i
    exact (hlocal i).mp (by rw [h, map_zero])
  · intro h
    refine (Proj 𝒜).sheaf.eq_of_locally_eq' (fun i ↦ basicOpen 𝒜 (x i)) ⊤
      (fun _ ↦ homOfLE le_top) hcover.ge _ 0 fun i ↦ ?_
    rw [map_zero]
    exact (hlocal i).mpr (h i)

/-- `Proj.map f` lies over the coefficient ring when `f` preserves the scalars in degree zero. -/
@[reassoc]
theorem map_toSpecCoeff {B : Type u} [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B}
    [GradedAlgebra ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hR : ∀ r : R, f.gradedZeroRingHom (algebraMap R (𝒜 0) r) = algebraMap R (ℬ 0) r) :
    map f hf ≫ toSpecCoeff 𝒜 = toSpecCoeff ℬ := by
  rw [toSpecCoeff, map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, toSpecCoeff]
  congr 3
  exact RingHom.ext hR

section AlgEquiv

variable {𝒜} {B : Type u} [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ]
  (e : A ≃ₐ[R] B) (he : ∀ k x, e x ∈ ℬ k ↔ x ∈ 𝒜 k)

/-- **The projective spectra of isomorphic graded algebras.** An `R`-algebra isomorphism
`e : A ≃ₐ[R] B` sending the degree `k` part of `A` onto that of `B` induces `Proj A ≅ Proj B`,
over `Spec R` (`isoOfAlgEquiv_hom_toSpecCoeff`). -/
noncomputable def isoOfAlgEquiv : Proj 𝒜 ≅ Proj ℬ :=
  mapIso ⟨e.symm, fun {k y} hy ↦ (he k (e.symm y)).mp (by rwa [AlgEquiv.apply_symm_apply])⟩
    ⟨e, fun {k x} hx ↦ (he k x).mpr hx⟩ e.symm_apply_apply e.apply_symm_apply

/-- The isomorphism `Proj A ≅ Proj B` induced by `e` is `Proj.map` of `e.symm`, as a graded ring
homomorphism. -/
theorem isoOfAlgEquiv_hom :
    (isoOfAlgEquiv e he).hom =
      map ⟨e.symm, fun {k y} hy ↦ (he k (e.symm y)).mp (by rwa [AlgEquiv.apply_symm_apply])⟩
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ e.symm.surjective) :=
  (rfl)

/-- The inverse isomorphism `Proj B ≅ Proj A` is `Proj.map` of `e`, as a graded ring
homomorphism. -/
theorem isoOfAlgEquiv_inv :
    (isoOfAlgEquiv e he).inv =
      map ⟨e, fun {k x} hx ↦ (he k x).mpr hx⟩
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ e.surjective) :=
  (rfl)

/-- The isomorphism `Proj A ≅ Proj B` induced by a graded isomorphism `A ≃ₐ[R] B` lies over
`Spec R`. -/
@[reassoc (attr := simp)]
theorem isoOfAlgEquiv_hom_toSpecCoeff :
    (isoOfAlgEquiv e he).hom ≫ toSpecCoeff ℬ = toSpecCoeff 𝒜 :=
  -- On degree zero the map is `e.symm`, which fixes the scalars.
  map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (e.symm.commutes r)

/-- The inverse isomorphism `Proj B ≅ Proj A` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem isoOfAlgEquiv_inv_toSpecCoeff :
    (isoOfAlgEquiv e he).inv ≫ toSpecCoeff 𝒜 = toSpecCoeff ℬ := by
  rw [Iso.inv_comp_eq, isoOfAlgEquiv_hom_toSpecCoeff]

end AlgEquiv

end Coeff

end AlgebraicGeometry.Proj

namespace ProjectiveSpectrum

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- A relevant homogeneous prime ideal misses homogeneous elements of arbitrarily large degree: it
misses a homogeneous element of positive degree, and hence all of its powers. -/
theorem exists_le_mem_notMem (x : ProjectiveSpectrum 𝒜) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∃ s ∈ 𝒜 i, s ∉ x.asHomogeneousIdeal := by
  obtain ⟨d, hd, f, hf, hfx⟩ : ∃ d > 0, ∃ f ∈ 𝒜 d, f ∉ x.asHomogeneousIdeal := by
    by_contra! h
    exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr h)
  exact ⟨N * d, Nat.le_mul_of_pos_right N hd, f ^ N, by simpa using SetLike.pow_mem_graded N hf,
    fun h ↦ hfx (x.isPrime.mem_of_pow_mem N h)⟩

/-- Relevant homogeneous prime ideals are determined by their positive-degree elements. -/
theorem ext_of_mem_pos {x y : ProjectiveSpectrum 𝒜}
    (h : ∀ n > 0, ∀ s ∈ 𝒜 n,
      s ∈ x.asHomogeneousIdeal ↔ s ∈ y.asHomogeneousIdeal) : x = y := by
  have hex : ∃ n > 0, ∃ t ∈ 𝒜 n, t ∉ x.asHomogeneousIdeal := by
    by_contra! ht
    exact x.not_irrelevant_le ((toIdeal_le_toIdeal_iff).mp
      ((HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr ht))
  obtain ⟨n, hn, t, ht, htx⟩ := hex
  have hty : t ∉ y.asHomogeneousIdeal := fun hy ↦ htx ((h n hn t ht).mpr hy)
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro i s hs
  rcases i with _ | i
  · have hst : s * t ∈ 𝒜 n := by
      simpa using SetLike.mul_mem_graded hs ht
    have heq := h n hn (s * t) hst
    have htx' : t ∉ x.asHomogeneousIdeal.toIdeal := HomogeneousIdeal.mem_iff.not.mpr htx
    have hty' : t ∉ y.asHomogeneousIdeal.toIdeal := HomogeneousIdeal.mem_iff.not.mpr hty
    simpa only [← HomogeneousIdeal.mem_iff, x.isPrime.mul_mem_iff_mem_or_mem,
      y.isPrime.mul_mem_iff_mem_or_mem, htx', hty', or_false] using heq
  · exact h (i + 1) (Nat.succ_pos i) s hs

/-- **Homogeneous Nullstellensatz on `Proj`.** If an element `f` of the irrelevant ideal lies in
every point of `Proj A` containing a homogeneous ideal `I`, then `f` lies in the radical of `I`. -/
theorem mem_radical_of_zeroLocus_subset {I : Ideal A} (hI : I.IsHomogeneous 𝒜) {f : A}
    (hf : f ∈ HomogeneousIdeal.irrelevant 𝒜) (h : zeroLocus 𝒜 I ⊆ zeroLocus 𝒜 {f}) :
    f ∈ I.radical := by
  rw [Ideal.IsHomogeneous.radical_eq hI, Submodule.mem_sInf]
  rintro J ⟨hJ, hIJ, hJp⟩
  by_contra hfJ
  -- otherwise `J` is a relevant homogeneous prime containing `I` but not `f`
  have hx : (⟨⟨J, hJ⟩, hJp, fun hle ↦ hfJ (hle hf)⟩ : ProjectiveSpectrum 𝒜) ∈ zeroLocus 𝒜 {f} :=
    h hIJ
  exact hfJ (hx (Set.mem_singleton f))

/-- Let `g` be an element of the irrelevant ideal, for instance homogeneous of positive degree,
and `a` homogeneous. If at every point `x` of `D₊(g)` the element `a` is annihilated by some element
outside `x`, then `a` is annihilated by a power of `g`. -/
theorem exists_pow_mul_eq_zero {g a : A} {k : ℕ} (hg : g ∈ HomogeneousIdeal.irrelevant 𝒜)
    (ha : a ∈ 𝒜 k)
    (h : ∀ x : ProjectiveSpectrum 𝒜, g ∉ x.asHomogeneousIdeal →
      ∃ c ∉ x.asHomogeneousIdeal, c * a = 0) :
    ∃ N, g ^ N * a = 0 := by
  classical
  -- the homogeneous core `I` of the annihilator of `a` is a homogeneous ideal annihilating `a`
  let I := (Submodule.span A {a}).annihilator.homogeneousCore 𝒜
  suffices g ∈ I.toIdeal.radical from this.imp fun N hN ↦
    (Submodule.mem_annihilator_span_singleton _ _).1 (Ideal.toIdeal_homogeneousCore_le 𝒜 _ hN)
  refine mem_radical_of_zeroLocus_subset I.isHomogeneous hg fun x hx ↦ ?_
  rw [mem_zeroLocus, Set.singleton_subset_iff]
  by_contra hgx
  obtain ⟨c, hcx, hc⟩ := h x hgx
  -- some homogeneous component `cᵢ` of `c` lies outside `x`, and `cᵢ * a = 0` lies in `I`
  obtain ⟨i, hi⟩ : ∃ i, (DirectSum.decompose 𝒜 c i : A) ∉ x.asHomogeneousIdeal := by
    by_contra! H
    exact hcx ((x.asHomogeneousIdeal.isHomogeneous.mem_iff 𝒜).2 H)
  refine hi (hx (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i, SetLike.coe_mem _⟩
    ((Submodule.mem_annihilator_span_singleton _ _).2 ?_)))
  simpa [hc] using (DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (a := c) (i := i) ha).symm

/-- **Gluing homogeneous fractions.** Let `f` be homogeneous of positive degree `d`, and let
`r x / g x` be a family of fractions of homogeneous elements of degrees `deg r x = deg g x + n`
whose standard opens `D₊(g x)` cover `D₊(f)`, and which are compatible in the strong sense
`g x * r z = g z * r x`. Then there is a single fraction `R / fᵏ`, with `R` homogeneous of degree
`k * d + n`, such that `g x * R = fᵏ * r x` for every `x`. -/
theorem exists_mul_eq_pow_mul {n : ℤ} {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) {ι : Type*}
    {i j : ι → ℕ} (h : ∀ x, (j x : ℤ) = i x + n) {r g : ι → A}
    (hr : ∀ x, r x ∈ 𝒜 (j x)) (hg : ∀ x, g x ∈ 𝒜 (i x))
    (hcover : ∀ y : ProjectiveSpectrum 𝒜, f ∉ y.asHomogeneousIdeal →
      ∃ x, g x ∉ y.asHomogeneousIdeal)
    (hcompat : ∀ x z, g x * r z = g z * r x) :
    ∃ (k J : ℕ) (_ : (J : ℤ) = (k * d : ℕ) + n) (R : A), R ∈ 𝒜 J ∧ ∀ x, g x * R = f ^ k * r x := by
  -- `f` lies in the radical of the ideal generated by the `g x`
  obtain ⟨K, hK⟩ : f ∈ (Ideal.span (Set.range g)).radical := by
    refine mem_radical_of_zeroLocus_subset (Ideal.homogeneous_span _ _ ?_)
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hf) fun y hy ↦ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, hg x⟩
    rw [mem_zeroLocus, Set.singleton_subset_iff]
    by_contra hfy
    obtain ⟨x, hx⟩ := hcover y hfy
    exact hx (hy (Ideal.subset_span ⟨x, rfl⟩))
  -- raise the exponent so that the numerator has nonnegative degree `k * d + n`
  set k := K + n.natAbs
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (show f ^ k ∈ _ from pow_add f K n.natAbs ▸ Ideal.mul_mem_right _ _ hK)
  have hkd : k ≤ k * d := Nat.le_mul_of_pos_right k hd
  set J := ((k * d : ℕ) + n).toNat
  have hJ : (J : ℤ) = (k * d : ℕ) + n := by omega
  -- the numerator is the degree-`J` part of `∑ z, c z * r z`
  refine ⟨k, J, hJ, _, SetLike.coe_mem (DirectSum.decompose 𝒜 (c.sum fun z a ↦ a * r z) J),
    fun x ↦ ?_⟩
  have hmem : f ^ k * r x ∈ 𝒜 (J + i x) := by
    convert SetLike.mul_mem_graded (SetLike.pow_mem_graded k hf) (hr x) using 2
    have := h x
    simp only [smul_eq_mul]
    omega
  have hsum : (c.sum fun z a ↦ a * r z) * g x = f ^ k * r x := by
    calc (c.sum fun z a ↦ a * r z) * g x = ∑ z ∈ c.support, c z * g z * r x := by
          rw [Finsupp.sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ ↦ by
            rw [mul_assoc, mul_comm (r z), hcompat x z, ← mul_assoc]
      _ = f ^ k * r x := by
          rw [← hc, Finsupp.sum, Finset.sum_mul]
          simp only [smul_eq_mul]
  rw [mul_comm (g x), ← DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (hg x), hsum,
    DirectSum.decompose_of_mem_same 𝒜 hmem]

section Localization

open HomogeneousIdeal

variable {A B σ τ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {f : 𝒜 →+*ᵍ ℬ} {M : Submonoid A} (hloc : letI := f.toRingHom.toAlgebra; IsLocalization M B)

/-- For `f : 𝒜 →+*ᵍ ℬ` exhibiting `B` as a localization of `A` at `M`, the point of `Proj ℬ`
over a point `x` of `Proj 𝒜` disjoint from `M`: its homogeneous prime ideal is the extension of
that of `x`. -/
def extendOfIsLocalization (x : ProjectiveSpectrum 𝒜)
    (hx : Disjoint (M : Set A) x.asHomogeneousIdeal.toIdeal) : ProjectiveSpectrum ℬ where
  asHomogeneousIdeal := x.asHomogeneousIdeal.map f
  isPrime :=
    letI := f.toRingHom.toAlgebra
    IsLocalization.isPrime_of_isPrime_disjoint M B _ x.isPrime hx
  not_irrelevant_le h := by
    let := f.toRingHom.toAlgebra
    obtain ⟨i, hi, s, hs, hsx⟩ := x.exists_le_mem_notMem 1
    refine hsx ?_
    rw [← HomogeneousIdeal.mem_iff,
      ← IsLocalization.under_map_of_isPrime_disjoint M B x.isPrime hx]
    exact h (mem_irrelevant_of_mem ℬ (by omega : 0 < i) (Graded.map_mem f hs))

/-- The homogeneous prime ideal of the point over `x` is the extension of that of `x`. -/
theorem extendOfIsLocalization_asHomogeneousIdeal (x : ProjectiveSpectrum 𝒜)
    (hx : Disjoint (M : Set A) x.asHomogeneousIdeal.toIdeal) :
    (x.extendOfIsLocalization hloc hx).asHomogeneousIdeal = x.asHomogeneousIdeal.map f :=
  (rfl)

include hloc in
/-- The point of `Proj ℬ` over `x` contains `f a` exactly when `x` contains `a`. -/
@[simp]
theorem map_mem_extendOfIsLocalization_iff (x : ProjectiveSpectrum 𝒜)
    (hx : Disjoint (M : Set A) x.asHomogeneousIdeal.toIdeal) (a : A) :
    f a ∈ (x.extendOfIsLocalization hloc hx).asHomogeneousIdeal ↔ a ∈ x.asHomogeneousIdeal := by
  let := f.toRingHom.toAlgebra
  -- `f a ∈ x B` says that `a` lies in the contraction of the extension `x B`, which is `x`
  exact Iff.of_eq
    (congrArg (a ∈ ·) (IsLocalization.under_map_of_isPrime_disjoint M B x.isPrime hx))

variable (hf : ℬ₊ ≤ 𝒜₊.map f)
include hloc

/-- The point of `Proj ℬ` over `x` lies over `x`. -/
@[simp]
theorem comap_extendOfIsLocalization (x : ProjectiveSpectrum 𝒜)
    (hx : Disjoint (M : Set A) x.asHomogeneousIdeal.toIdeal) :
    AlgebraicGeometry.ProjectiveSpectrum.comap f hf (x.extendOfIsLocalization hloc hx) = x :=
  ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective
    (Ideal.ext (map_mem_extendOfIsLocalization_iff hloc x hx)))

/-- The points of `Proj 𝒜` under points of `Proj ℬ` are disjoint from `M`, whose image consists of
units. -/
theorem disjoint_comap_of_isLocalization (y : ProjectiveSpectrum ℬ) :
    Disjoint (M : Set A)
      (AlgebraicGeometry.ProjectiveSpectrum.comap f hf y).asHomogeneousIdeal.toIdeal := by
  let := f.toRingHom.toAlgebra
  exact Set.disjoint_left.mpr fun m hm hmy ↦
    y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmy (IsLocalization.map_units B ⟨m, hm⟩))

/-- Every point of `Proj ℬ` is the point over its image in `Proj 𝒜`. -/
@[simp]
theorem extendOfIsLocalization_comap (y : ProjectiveSpectrum ℬ) :
    (AlgebraicGeometry.ProjectiveSpectrum.comap f hf y).extendOfIsLocalization hloc
      (ProjectiveSpectrum.disjoint_comap_of_isLocalization hloc hf y) = y := by
  let := f.toRingHom.toAlgebra
  exact ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective
    (IsLocalization.map_under M B y.asHomogeneousIdeal.toIdeal))

end Localization

end ProjectiveSpectrum

namespace AlgebraicGeometry.Proj

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- **Preimages of standard open sets under global coordinates.** For a homogeneous element `s` of
any degree, the preimage of `D₊(s)` under the morphism `X ⟶ Proj A` with global coordinates `f` is
the basic open subset of `X` defined by `f s`. Mathlib's
`AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen` is the case of positive degree. -/
theorem fromOfGlobalSections_preimage_basicOpen_of_mem {X : Scheme.{u}} (f : A →+* Γ(X, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) {n : ℕ} {s : A} (hs : s ∈ 𝒜 n) :
    fromOfGlobalSections 𝒜 f hf ⁻¹ᵁ basicOpen 𝒜 s = X.basicOpen (f s) := by
  ext x
  -- Multiply by a homogeneous `t` of positive degree that does not vanish at the image of `x`.
  obtain ⟨d, hd, t, ht, hxt⟩ :=
    ProjectiveSpectrum.exists_le_mem_notMem (fromOfGlobalSections 𝒜 f hf x) 1
  have hxt' : x ∈ fromOfGlobalSections 𝒜 f hf ⁻¹ᵁ basicOpen 𝒜 t := hxt
  have h := fromOfGlobalSections_preimage_basicOpen 𝒜 f hf (by omega : 0 < d + n)
    (SetLike.mul_mem_graded ht hs)
  rw [basicOpen_mul, Scheme.Hom.preimage_inf, map_mul, Scheme.basicOpen_mul,
    ← fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hd ht] at h
  simpa [hxt'] using congrArg (x ∈ ·) h

end AlgebraicGeometry.Proj
