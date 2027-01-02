/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
public import TauCeti.AlgebraicGeometry.PuncturedSpectrum
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Regular.Flat
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.IntegralClosure.GoingDown
import TauCeti.RingTheory.Localization.DimensionOne
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.QuasiFinite.Height

/-!
# Sections of `Spec B` over the preimage of a punctured spectrum

Let `A` be a local ring with maximal ideal `𝔪`, let `B` be an `A`-algebra, and let `W` be an open
subset of `Spec B` containing every prime of `B` not lying over `𝔪`; for instance the preimage of
the punctured spectrum `Spec A ∖ {𝔪}`. This file gives conditions under which restriction
`Γ(Spec B, 𝒪) → Γ(W, 𝒪)` is bijective, so that `B` is recovered from the sections over `W`:

* `B` is flat over a Noetherian `A` of depth at least two. A weakly regular pair in `𝔪` stays
  weakly regular on `B`, and its basic opens lie in `W`.
* `B` is integral over `A`, Noetherian, and of depth at least two at each maximal ideal. The
  primes outside `W` lie over `𝔪`, hence are maximal, so this is the algebraic Hartogs principle
  for `Spec B`.
* `A` is a Noetherian integrally closed local domain of dimension at least two and `B` is a finite
  torsion-free `A`-algebra whose localizations at maximal ideals are normal domains. By going
  down, these localizations have the dimension of `A`, so they have depth at least two by the
  `(S₂)` property of normal local domains.

These results are the section-recovery input used by Stacks, Lemmas 58.20.2 (0BLK) and 58.20.3
(0BM9); no statement here mentions étale covers. When `A` has depth at least two, the first case
recovers a finite étale `A`-algebra as the ring of sections of its spectrum over the preimage of
the punctured spectrum, as needed for 0BLK. The last case is the corresponding step of a corrected
form of 0BM9: Stacks omits the hypothesis that `B` is torsion-free over `A`, without which 0BM9 is
false (for `B = A × A/𝔪` the sections over the preimage of the punctured spectrum are just `A`),
so the theorem assumes `Module.IsTorsionFree A B`.

For an affine scheme over the punctured spectrum of a Noetherian local ring of depth at least
two, the morphism on spectra of global sections restricts to the original scheme. This is
`TauCeti.AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_isPushout` once the global sections of the
punctured base are identified with the local ring.

In the flat and in the finite normal case, the same bijectivity says that the base change of
`Spec B` to the punctured spectrum of `A` has `B` as its ring of global functions.

In dimension at most one the sections are larger: if `𝔪` contains a non-zero-divisor, the punctured
spectrum of `A` is a basic open `D(t)`, and its ring of functions is the total ring of fractions
of `A`.

## Main results

* `TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_of_flat`: the flat case.
* `TauCeti.IsLocalRing.isQuasiAffine_puncturedSpectrum`: the punctured spectrum of a Noetherian
  local ring is quasi-affine.
* `TauCeti.IsLocalRing.isIso_appTop_ι_puncturedSpectrum`: the case `B = A`, as an isomorphism
  from the functions on `Spec A` to those on its punctured spectrum.
* `TauCeti.IsLocalRing.isPullback_puncturedSpectrum_toSpecΓ`: reconstruction of an affine
  scheme over the puncture by restricting the spectrum of its sections.
* `TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_of_isIntegral`: the integral case,
  an affine form of Stacks, Lemma 58.20.1 (0BM8).
* `TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_of_isIntegrallyClosed`: the finite
  normal case.
* `TauCeti.IsLocalRing.isIso_appTop_pullback_fst_puncturedSpectrum`: the finite normal case,
  as recovery of `B` from the base change of `Spec B` to the punctured spectrum.
* `TauCeti.IsLocalRing.isIso_appTop_pullback_fst_puncturedSpectrum_of_flat` and
  `TauCeti.IsLocalRing.algEquivAppTopPullbackPuncturedSpectrum`: the flat case, in the same form
  and as an isomorphism of `A`-algebras.
* `TauCeti.IsLocalRing.isFractionRing_of_eq_puncturedSpectrum`: in dimension at most one, the
  functions on the punctured spectrum form the total ring of fractions.

## References

* [Stacks Project, Lemma 58.20.1](https://stacks.math.columbia.edu/tag/0BM8).
* [Stacks Project, Lemma 58.20.2](https://stacks.math.columbia.edu/tag/0BLK).
* [Stacks Project, Lemma 58.20.3](https://stacks.math.columbia.edu/tag/0BM9).
* [Stacks Project, Lemma 31.5.11](https://stacks.math.columbia.edu/tag/0E9I).
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace IsLocalRing RingTheory.Sequence
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.StructureSheaf

namespace TauCeti.AlgebraicGeometry.Spec

variable {A : Type*} {B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Let `B` be a flat algebra over a Noetherian local ring `A` of depth at least two, and `W` an
open subset of `Spec B` containing every prime not lying over the maximal ideal of `A`. Then
restriction of sections of `Spec B` from `Spec B` to `W` is bijective. -/
theorem presheaf_map_leTop_bijective_of_flat [IsLocalRing A] [IsNoetherianRing A]
    [Module.Flat A B] (hdepth : 2 ≤ depth (ModuleCat.of A A)) (W : (Spec (.of B)).Opens)
    (hW : ∀ p : PrimeSpectrum B, p.asIdeal.under A ≠ maximalIdeal A → p ∈ W) :
    Function.Bijective ((Spec (.of B)).presheaf.map W.leTop.op) := by
  -- The maximal ideal of `A` contains a weakly regular pair.
  obtain ⟨rs, hlen, hmem, hab⟩ :=
    exists_isWeaklyRegular_of_le_depth (ModuleCat.of A A) (n := 2) hdepth
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
  -- It stays weakly regular on `B`, and its basic opens lie in `W`.
  have hD (r : A) (hr : r ∈ maximalIdeal A) :
      PrimeSpectrum.basicOpen (algebraMap A B r) ≤ W := fun p hp ↦
    hW p fun h ↦ hp <| Ideal.mem_comap.mp <| by rwa [← Ideal.under_def, h]
  rw [Spec.presheaf_map_leTop_bijective_iff]
  exact StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular hab.of_flat (hD a (hmem a (by simp)))
    (hD b (hmem b (by simp)))

/-- Let `B` be a Noetherian integral algebra over a local ring `A` such that every localization of
`B` at a maximal ideal has depth at least two, and `W` an open subset of `Spec B` containing every
prime not lying over the maximal ideal of `A`. Then restriction of sections of `Spec B` from
`Spec B` to `W` is bijective. -/
@[stacks 0BM8 "affine form"]
theorem presheaf_map_leTop_bijective_of_isIntegral [IsLocalRing A] [Algebra.IsIntegral A B]
    [IsNoetherianRing B]
    (hdepth : ∀ (𝔮 : Ideal B) [𝔮.IsMaximal],
      2 ≤ depth (ModuleCat.of (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔮)))
    (W : (Spec (.of B)).Opens)
    (hW : ∀ p : PrimeSpectrum B, p.asIdeal.under A ≠ maximalIdeal A → p ∈ W) :
    Function.Bijective ((Spec (.of B)).presheaf.map W.leTop.op) := by
  rw [Spec.presheaf_map_leTop_bijective_iff]
  refine StructureSheaf.toOpenₗ_bijective_of_two_le_depth W fun p hp ↦ ?_
  -- A prime outside `W` lies over the maximal ideal of `A`, so it is maximal.
  have : p.asIdeal.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) _
    (by rw [not_not.mp (mt (hW p) hp)]; infer_instance)
  rw [depth_eq_of_linearEquiv (LocalizedModule.equivLocalization p.asIdeal.primeCompl)]
  exact hdepth p.asIdeal

/-- Let `A` be a Noetherian integrally closed local domain of dimension at least two and `B` a
finite torsion-free `A`-algebra whose localizations at maximal ideals are normal domains. If `W`
is an open subset of `Spec B` containing every prime not lying over the maximal ideal of `A`, then
restriction of sections of `Spec B` from `Spec B` to `W` is bijective. -/
theorem presheaf_map_leTop_bijective_of_isIntegrallyClosed [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Module.Finite A B] [Module.IsTorsionFree A B]
    (hdim : 2 ≤ ringKrullDim A)
    (hnormal : ∀ (𝔮 : Ideal B) [𝔮.IsMaximal],
      IsDomain (Localization.AtPrime 𝔮) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔮))
    (W : (Spec (.of B)).Opens)
    (hW : ∀ p : PrimeSpectrum B, p.asIdeal.under A ≠ maximalIdeal A → p ∈ W) :
    Function.Bijective ((Spec (.of B)).presheaf.map W.leTop.op) := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  refine presheaf_map_leTop_bijective_of_isIntegral (fun 𝔮 _ ↦ ?_) W hW
  obtain ⟨_, _⟩ := hnormal 𝔮
  -- By going down, `B_𝔮` has the dimension of `A`.
  have := Algebra.HasGoingDown.trans A B (Localization.AtPrime 𝔮)
  refine two_le_depth_of_isIntegrallyClosed ?_
  rw [Ideal.ringKrullDim_localization_atPrime_eq_height_under A,
    eq_maximalIdeal (inferInstance : (𝔮.under A).IsMaximal),
    maximalIdeal_height_eq_ringKrullDim]
  exact hdim

end TauCeti.AlgebraicGeometry.Spec

namespace TauCeti.IsLocalRing

open CategoryTheory.Limits

/-- Let `A` be a local ring of dimension at most one whose maximal ideal contains a
non-zero-divisor. If an open subscheme `U` of `Spec A` is the punctured spectrum, its ring of
functions is the total ring of fractions of `A`, as an `A`-algebra through restriction from
`Spec A`. -/
theorem isFractionRing_of_eq_puncturedSpectrum {A : Type u} [CommRing A] [IsLocalRing A]
    (hdim : ringKrullDim A ≤ 1) (h : ∃ t ∈ maximalIdeal A, t ∈ nonZeroDivisors A)
    {U : (Spec (.of A)).Opens} (hU : U = puncturedSpectrum A) :
    letI := ((Scheme.ΓSpecIso (.of A)).inv ≫ U.ι.appTop).hom.toAlgebra
    IsFractionRing A Γ(U.toScheme, ⊤) := by
  let := ((Scheme.ΓSpecIso (.of A)).inv ≫ U.ι.appTop).hom.toAlgebra
  obtain ⟨t, htm, ht⟩ := h
  have := TauCeti.AlgebraicGeometry.Spec.isLocalization_away_of_eq_basicOpen
    (hU.trans (puncturedSpectrum_eq_basicOpen A
      (radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hdim htm ht)))
  exact (Submonoid.isLocalization_iff_isFractionRing_of_ringKrullDim_le_one (.powers t) hdim
    (Submonoid.powers_le.mpr ht) ⟨t, Submonoid.mem_powers t, (mem_maximalIdeal t).mp htm⟩ _).mp this

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- The punctured spectrum of a Noetherian local ring is a quasi-affine scheme. -/
instance isQuasiAffine_puncturedSpectrum : (puncturedSpectrum A).toScheme.IsQuasiAffine :=
  .of_isImmersion (puncturedSpectrum A).ι

/-- **Algebraic Hartogs on the punctured spectrum.** For a Noetherian local ring of depth at least
two, restriction of global functions from `Spec A` to its punctured spectrum is an isomorphism. -/
theorem isIso_appTop_ι_puncturedSpectrum (hdepth : 2 ≤ depth (ModuleCat.of A A)) :
    IsIso (puncturedSpectrum A).ι.appTop := by
  rw [Scheme.Opens.ι_appTop]
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    (TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_of_flat
      (A := A) (B := A) hdepth _ fun p hp ↦ ?_)
  rw [Scheme.Opens.ι_image_top]
  apply (mem_puncturedSpectrum_iff A p).mpr
  intro he
  apply hp
  simpa [Ideal.under_def, IsLocalRing.closedPoint] using congrArg PrimeSpectrum.asIdeal he

/-- An affine scheme over the punctured spectrum of a local ring of depth at least two
is the restriction of the spectrum of its global sections. The bottom map is induced by
the canonical `A`-algebra structure on those sections. -/
theorem isPullback_puncturedSpectrum_toSpecΓ
    (hdepth : 2 ≤ depth (ModuleCat.of A A)) {V : Scheme.{u}}
    (f : V ⟶ (puncturedSpectrum A).toScheme) [IsAffineHom f] :
    IsPullback f V.toSpecΓ (puncturedSpectrum A).ι
      (Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫
        (f ≫ (puncturedSpectrum A).ι).appTop)) := by
  let U := puncturedSpectrum A
  have : IsIso U.ι.appTop := isIso_appTop_ι_puncturedSpectrum A hdepth
  -- Restriction to `U` is an isomorphism on functions, so `Γ(V, ⊤)` is its own base change.
  have H : IsPushout ((Scheme.ΓSpecIso (.of A)).inv ≫ U.ι.appTop)
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (f ≫ U.ι).appTop) f.appTop (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, Scheme.Hom.comp_appTop, Category.assoc]⟩
  simpa only [Spec.map_id, Category.comp_id] using
    TauCeti.AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_isPushout f H

omit [IsNoetherianRing A] in
/-- If restriction of functions from `Spec B` to the preimage of the punctured spectrum of `A` is
bijective, then so is restriction from `Spec B` to its base change to the punctured spectrum. -/
private theorem isIso_appTop_pullback_fst_puncturedSpectrum_of_bijective {B : Type u}
    [CommRing B] [Algebra A B]
    (hΓ : Function.Bijective ((Spec (.of B)).presheaf.map
      (Spec.map (CommRingCat.ofHom (algebraMap A B)) ⁻¹ᵁ puncturedSpectrum A).leTop.op)) :
    IsIso (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι).appTop := by
  set U := puncturedSpectrum A
  set g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  -- The base change identifies functions on the preimage of `U` with the global functions of the
  -- base change.
  have := (IsPullback.of_hasPullback g U.ι).isIso_appLE
  have : IsIso ((Spec (.of B)).presheaf.map (g ⁻¹ᵁ U).leTop.op) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hΓ
  have h : IsIso ((Spec (.of B)).presheaf.map (g ⁻¹ᵁ U).leTop.op ≫
      (pullback.fst g U.ι).appLE (g ⁻¹ᵁ U) ⊤
        (IsPullback.of_hasPullback g U.ι).toCommSq.top_le_preimage_preimage) := inferInstance
  rw [Scheme.Hom.map_appLE] at h
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact (Scheme.Hom.appLE_congr _ _ rfl (Scheme.Hom.preimage_top _) fun φ ↦ IsIso φ).mpr h

/-- Let `A` be a Noetherian integrally closed local domain of dimension at least two, and `B` a
finite torsion-free `A`-algebra whose localizations at maximal ideals are integrally closed
domains. Then the projection from the restriction of `Spec B` to the punctured spectrum onto
`Spec B` is an isomorphism on global functions. -/
theorem isIso_appTop_pullback_fst_puncturedSpectrum [IsDomain A] [IsIntegrallyClosed A]
    (hdim : 2 ≤ ringKrullDim A) {B : Type u} [CommRing B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B]
    (hnormal : ∀ (𝔮 : Ideal B) [𝔮.IsMaximal],
      IsDomain (Localization.AtPrime 𝔮) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔮)) :
    IsIso (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι).appTop :=
  isIso_appTop_pullback_fst_puncturedSpectrum_of_bijective A <|
    TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_of_isIntegrallyClosed
      (A := A) (B := B) hdim hnormal _ fun _ hp ↦
        (mem_puncturedSpectrum_iff A _).mpr fun he ↦ hp (congrArg PrimeSpectrum.asIdeal he)

/-- Let `A` be a Noetherian local ring of depth at least two and `B` a flat `A`-algebra. Then the
projection from the restriction of `Spec B` to the punctured spectrum onto `Spec B` is an
isomorphism on global functions. -/
theorem isIso_appTop_pullback_fst_puncturedSpectrum_of_flat
    (hdepth : 2 ≤ depth (ModuleCat.of A A)) {B : Type u} [CommRing B] [Algebra A B]
    [Module.Flat A B] :
    IsIso (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι).appTop :=
  isIso_appTop_pullback_fst_puncturedSpectrum_of_bijective A <|
    TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_of_flat (A := A) (B := B)
      hdepth _ fun _ hp ↦
        (mem_puncturedSpectrum_iff A _).mpr fun he ↦ hp (congrArg PrimeSpectrum.asIdeal he)

omit [IsNoetherianRing A] in
/-- The functions on the restriction `W` of `Spec B` to the punctured spectrum of `A` form an
`A`-algebra through the projection to the punctured spectrum. This structure map factors as
`A → B ≅ Γ(Spec B, 𝒪) → Γ(W, 𝒪)`. -/
theorem ΓSpecIso_inv_comp_appTop_pullback_snd_comp_ι (B : Type u) [CommRing B] [Algebra A B] :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι ≫ (puncturedSpectrum A).ι).appTop =
      CommRingCat.ofHom (algebraMap A B) ≫ (Scheme.ΓSpecIso (.of B)).inv ≫
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (puncturedSpectrum A).ι).appTop := by
  rw [← pullback.condition, Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

/-- Let `A` be a Noetherian local ring of depth at least two and `B` a flat `A`-algebra. The ring of
functions on the restriction of `Spec B` to the punctured spectrum of `A`, an `A`-algebra through
the projection to the punctured spectrum, is isomorphic to `B` as an `A`-algebra, by restriction of
functions from `Spec B`. The definition allows any `A`-algebra structure on the ring of functions
that agrees with this one. -/
noncomputable def algEquivAppTopPullbackPuncturedSpectrum
    (hdepth : 2 ≤ depth (ModuleCat.of A A)) (B : Type u) [CommRing B] [Algebra A B]
    [Module.Flat A B]
    [Algebra A Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι, ⊤)]
    (hφ : algebraMap A Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι, ⊤) = ((Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.snd (Spec.map
        (CommRingCat.ofHom (algebraMap A B))) (puncturedSpectrum A).ι ≫
          (puncturedSpectrum A).ι).appTop).hom) :
    B ≃ₐ[A] Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι, ⊤) :=
  haveI := isIso_appTop_pullback_fst_puncturedSpectrum_of_flat A hdepth (B := B)
  AlgEquiv.ofCommutes (e := ((Scheme.ΓSpecIso (.of B)).symm ≪≫
      asIso (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (puncturedSpectrum A).ι).appTop).commRingCatIsoToRingEquiv)
    fun x ↦ congr($(ΓSpecIso_inv_comp_appTop_pullback_snd_comp_ι A B).hom x).symm.trans
      congr($(hφ) x).symm

/-- The isomorphism `algEquivAppTopPullbackPuncturedSpectrum` sends `b` to its restriction. -/
@[simp]
theorem algEquivAppTopPullbackPuncturedSpectrum_apply
    (hdepth : 2 ≤ depth (ModuleCat.of A A)) (B : Type u) [CommRing B] [Algebra A B]
    [Module.Flat A B]
    [Algebra A Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι, ⊤)]
    (hφ : algebraMap A Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (puncturedSpectrum A).ι, ⊤) = ((Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.snd (Spec.map
        (CommRingCat.ofHom (algebraMap A B))) (puncturedSpectrum A).ι ≫
          (puncturedSpectrum A).ι).appTop).hom) (b : B) :
    algEquivAppTopPullbackPuncturedSpectrum A hdepth B hφ b =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (puncturedSpectrum A).ι).appTop ((Scheme.ΓSpecIso (.of B)).inv b) :=
  (rfl)

end TauCeti.IsLocalRing
