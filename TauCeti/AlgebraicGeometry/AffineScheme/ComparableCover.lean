/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Idempotents
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Order.Disjointed
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Closed-immersion loci and single-affine covers on comparable rings

For a scheme `X`, we establish the two geometric inputs for the functor of points of a proper
scheme on rings with idempotent divisibility-comparability (such as test rings):

* **Closed-immersion loci and separatedness**: pulling back a closed immersion `i : Z ⟶ X` along
  `a : Spec S ⟶ X` cuts out the factorization locus by an ideal `I` of `S` (finitely generated if
  `i` is locally of finite presentation); applying this to the diagonal of a separated scheme `X`
  cuts out the equalizer of two `A`-valued points by an ideal of `A`.
* **Single-affine covers**: for any quasi-compact scheme `X`, the disjoint union of a finite affine
  open cover yields a single affine scheme `Spec T` with a locally-of-finite-type morphism
  `a : Spec T ⟶ X` through which every morphism `Spec O ⟶ X` factors whenever any two elements of
  `O` become comparable for divisibility after partitioning by an idempotent.

## Main results

* `TauCeti.exists_dvd_idempotent_of_notMem`: in a ring with idempotent divisibility-comparability,
  every element outside a maximal ideal `m` divides an idempotent outside `m`.
* `TauCeti.exists_ideal_le_ker_iff_factors`: the locus where `a : Spec S ⟶ X` factors through a
  closed immersion `i : Z ⟶ X` is cut out by an ideal `I` of `S`.
* `TauCeti.exists_ideal_le_ker_iff_points_eq`: for a separated scheme `X`, the locus where two
  `A`-valued points agree is cut out by an ideal of `A`.
* `TauCeti.exists_locallyOfFiniteType_forall_factors`: a quasi-compact scheme `X` admits a
  locally-of-finite-type `a : Spec T ⟶ X` through which every `O`-valued point factors for every
  ring `O` with idempotent divisibility-comparability.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean`
(`New.Variety.exists_ideal_le_ker_iff_factors`, `exists_ideal_le_ker_iff_points_eq`, and
`New.Variety.exists_locallyOfFiniteType_forall_factors`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Ideal

namespace TauCeti

/-- In a commutative ring `O` where any two elements `a, b` admit an idempotent `e` with
`a ∣ e * b` and `b ∣ (1 - e) * a`, every element `g` outside a maximal ideal `m` divides an
idempotent `e ∉ m`. -/
theorem exists_dvd_idempotent_of_notMem {O : Type*} [CommRing O]
    (hcomp : ∀ a b : O, ∃ e : O, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a)
    {m : Ideal O} (hm : m.IsMaximal) {g : O} (hg : g ∉ m) :
    ∃ e : O, e ∉ m ∧ IsIdempotentElem e ∧ g ∣ e := by
  have hsup : span {g} ⊔ m = ⊤ := by
    by_contra h
    exact hg ((hm.eq_of_le h le_sup_right).symm ▸ (le_sup_left : span {g} ≤ _) (subset_span rfl))
  obtain ⟨x, hx, a, ha, hxa⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : (1 : O) ∈ _)
  obtain ⟨r, rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨e, he, hge, hae⟩ := hcomp g a
  refine ⟨e, fun hem ↦ ?_, he, ?_⟩
  · have h1e : 1 - e ∈ m :=
      (hm.isPrime.mem_or_mem (m.mem_of_dvd hae ha)).resolve_right hg
    have h1 : (1 : O) ∈ m := by simpa using m.add_mem hem h1e
    exact hm.ne_top (eq_top_of_isUnit_mem m h1 isUnit_one)
  · have heq : e = g * (r * e) + e * a := by
      calc e = e * 1 := (mul_one e).symm
        _ = e * (g * r + a) := by rw [hxa]
        _ = g * (r * e) + e * a := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right g _) hge

/-- For a closed immersion `i : Z ⟶ X` and `a : Spec S ⟶ X`, there is an ideal `I` of `S`
(finitely generated if `i` is locally of finite presentation) such that `Spec γ ≫ a` factors
through `i` iff `I ≤ RingHom.ker γ`. -/
theorem exists_ideal_le_ker_iff_factors {S : Type*} [CommRing S] {X Z : Scheme} (i : Z ⟶ X)
    [IsClosedImmersion i] (a : Spec (CommRingCat.of S) ⟶ X) :
    ∃ I : Ideal S,
      (LocallyOfFinitePresentation i → I.FG) ∧
      ∀ ⦃B : Type _⦄ [CommRing B] (γ : S →+* B),
        I ≤ RingHom.ker γ ↔
          ∃ l : Spec (CommRingCat.of B) ⟶ Z, l ≫ i = Spec.map (CommRingCat.ofHom γ) ≫ a := by
  obtain ⟨I, e, he⟩ :
      ∃ (I : Ideal S) (e : pullback i a ≅ Spec (CommRingCat.of (S ⧸ I))),
        pullback.snd i a = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
    (IsClosedImmersion.Spec_iff (f := pullback.snd i a)).mp inferInstance
  refine ⟨I, fun _ ↦ ?_, fun B _ γ ↦ ⟨fun hI ↦ ?_, fun ⟨l, hl⟩ x hx ↦ ?_⟩⟩
  · have h_scheme :
        LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
      rw [← e.inv_comp_eq.mpr he]
      infer_instance
    have : Algebra.FinitePresentation S (S ⧸ I) := HasRingHomProperty.Spec_iff.mp h_scheme
    simpa using Algebra.FinitePresentation.ker_fG_of_surjective
      (Ideal.Quotient.mkₐ S I) Ideal.Quotient.mk_surjective
  · refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I γ fun _ h ↦
      RingHom.mem_ker.mp (hI h))) ≫ e.inv ≫ pullback.fst i a, ?_⟩
    rw [Category.assoc, Category.assoc, pullback.condition, he, Category.assoc,
      e.inv_hom_id_assoc, ← Spec.map_comp_assoc]
    rfl
  · let u : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (S ⧸ I)) :=
      pullback.lift l (Spec.map (CommRingCat.ofHom γ)) hl ≫ e.hom
    have hu : u ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom γ) := by
      rw [Category.assoc, ← he, pullback.lift_snd]
    have h_factor : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage u =
        CommRingCat.ofHom γ := Spec.map_inj.mp (by simpa using hu)
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hx] using
      (ConcreteCategory.congr_hom h_factor x).symm

/-- For two `A`-valued points of a separated scheme `X`, there is an ideal `I` of `A` such that
the points agree after `f : A ⟶ B` iff `I ≤ RingHom.ker f.hom`. -/
theorem exists_ideal_le_ker_iff_points_eq {X : Scheme} [X.IsSeparated] {A : CommRingCat}
    (x y : Spec A ⟶ X) :
    ∃ I : Ideal A, ∀ (B : CommRingCat) (f : A ⟶ B),
      Spec.map f ≫ x = Spec.map f ≫ y ↔ I ≤ RingHom.ker f.hom := by
  obtain ⟨I, -, hI⟩ := exists_ideal_le_ker_iff_factors (diag X) (prod.lift x y)
  refine ⟨I, fun B f ↦ Iff.trans ⟨?_, ?_⟩ (hI f.hom).symm⟩
  · intro hxy
    exact ⟨Spec.map f ≫ x, by ext <;> simp [hxy]⟩
  · rintro ⟨l, hl⟩
    have h1 := congrArg (· ≫ prod.fst) hl
    have h2 := congrArg (· ≫ prod.snd) hl
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, diag, Category.comp_id] at h1 h2
    exact h1.symm.trans h2

/-- Every quasi-compact scheme `X` admits a locally-of-finite-type morphism `a : Spec T ⟶ X`
through which every morphism `Spec O ⟶ X` factors whenever any two elements of `O` become
comparable for divisibility after partitioning by an idempotent. -/
theorem exists_locallyOfFiniteType_forall_factors (X : Scheme) [CompactSpace X] :
    ∃ (T : CommRingCat) (a : Spec T ⟶ X),
      LocallyOfFiniteType a ∧
      ∀ O : CommRingCat,
        (∀ a b : O, ∃ e : O, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a) →
          ∀ z : Spec O ⟶ X, ∃ u : T ⟶ O, Spec.map u ≫ a = z := by
  let 𝒰 : X.OpenCover := X.affineCover.finiteSubcover
  have : LocallyOfFiniteType (Sigma.desc 𝒰.f) :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc inferInstance
  refine ⟨_, inv (Scheme.toSpecΓ _) ≫ Sigma.desc 𝒰.f, locallyOfFiniteType_comp ..,
    fun O hcomp z ↦ ?_⟩
  have h_local (x : Spec O) :
      ∃ (C : TopologicalSpace.Clopens (Spec O)) (i : 𝒰.I₀),
        x ∈ C ∧ ∀ y ∈ C, z y ∈ Set.range (𝒰.f i) := by
    obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
    obtain ⟨j, hj⟩ : ∃ j : 𝒰.I₀, z ⟨m, hm.isPrime⟩ ∈ Set.range (𝒰.f j) := ⟨_, 𝒰.covers _⟩
    obtain ⟨_, ⟨g, rfl⟩, hg, hg_sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
      (z ⁻¹ᵁ Scheme.Hom.opensRange (𝒰.f j)).isOpen ⟨m, hm.isPrime⟩ hj
    obtain ⟨e, hem, he, hge⟩ := exists_dvd_idempotent_of_notMem hcomp hm hg
    refine ⟨PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩, j, fun hex ↦ hem (hxm hex),
      fun y hy ↦ hg_sub fun hgy ↦ hy (Ideal.mem_of_dvd _ hge hgy)⟩
  choose C i mem_C hC using h_local
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (C x : Set (Spec O)))
    (fun x ↦ (C x).isOpen.mem_nhds (mem_C x))
  obtain ⟨D, hD_le, hD_sup, hD_disj⟩ := Fintype.exists_disjointed_le fun x : t ↦ C x
  have hD_cover : ⨆ x : t, Scheme.Hom.opensRange (Scheme.Opens.ι (D x).toOpens) = ⊤ := by
    simp_all [TopologicalSpace.Clopens.ext_iff, Set.iUnion_subtype]
  obtain ⟨c⟩ : Nonempty (IsColimit (Cofan.mk (Spec O) fun x : t ↦ Scheme.Opens.ι (D x).toOpens)) :=
    nonempty_isColimit_cofanMk_of _ hD_cover
      (hD_disj.mono (by simp [← TopologicalSpace.Opens.coe_disjoint]))
  let piece (x : t) : Scheme.Opens.toScheme (D x).toOpens ⟶ 𝒰.X (i x) :=
    IsOpenImmersion.lift (𝒰.f (i x)) (Scheme.Opens.ι (D x).toOpens ≫ z)
      (Set.range_subset_iff.mpr fun y ↦ hC x y.val (hD_le x y.property))
  let glued : Spec O ⟶ ∐ 𝒰.X := Cofan.IsColimit.desc c fun x ↦ piece x ≫ Sigma.ι 𝒰.X (i x)
  have h_glued : glued ≫ Sigma.desc 𝒰.f = z :=
    Cofan.IsColimit.hom_ext c _ _ fun x ↦ by
      rw [reassoc_of% (Cofan.IsColimit.fac c (fun x ↦ piece x ≫ Sigma.ι 𝒰.X (i x)) x)]
      simp [piece]
  exact ⟨Spec.preimage (glued ≫ Scheme.toSpecΓ _), by simpa using h_glued⟩

end TauCeti
