/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Points
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import TauCeti.Algebra.Algebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Flat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Isogeny
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.Subsheaf
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.Smooth.AdicCompletion

/-!
# Closed immersions of loop Grassmannians

Let `G = Spec H` be an affine group over a commutative ring `k`, and `N` the closed subgroup cut out
by a Hopf ideal `I`. The inclusion induces a monomorphism `Gr_N ⟶ Gr_G` of loop Grassmannians. This
file shows that it is a closed immersion when `N` is smooth and `G/N` is affine, in the following
sense. Let `B` be the algebra of functions on `G` invariant under right translation by `N`. The
hypotheses are that `H` is faithfully flat over `B`, and that the canonical map
`H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective, that is, `G × N → G ×_{Spec B} G` is an isomorphism; then
`Spec B` is the quotient `G/N`. The group `G` itself need not be flat over `k`.

The class of a loop `g` of `G` over `R` lies in the image of `Gr_N(R)` exactly when `b(g⁻¹)` has no
polar part for every `b ∈ B`. These are equations in the coefficients of `g`, so the image is
closed. For the proof, let `g` satisfy this condition. Then `g⁻¹` gives an `R⟦t⟧`-point of `G/N`. As
`G → G/N` is smooth and faithfully flat, this point lifts to a positive loop `p` of `G` over a
faithfully flat extension of `R`. The loops `g⁻¹` and `p` have the same image in `G/N`, so `g p` is
a loop of `N`, with the same class in `Gr_G` as `g`.

The hypotheses hold in the following cases.

* `N` is the kernel of a faithfully flat homomorphism `G → Q` and is smooth, over any base ring.
  Then `Gr_N` is the fibre of `Gr_G ⟶ Gr_Q` over the base point. Over a field, this covers all
  smooth normal subgroups.
* `N` is smooth and linearly reductive, over any field, and `G` is of finite type and geometrically
  reduced.
* `N` is reductive, or its geometric identity component is, over a field of characteristic zero, and
  `G` is of finite type.

As `GLₙ` is smooth, a smooth linearly reductive group `G` over a field, and a reductive group `G`
over a field of characteristic zero, has a closed immersion into some `GLₙ` which induces a closed
immersion of `Gr_G` into `Gr_{GLₙ}`, the space of lattices
(`TauCeti.AffineGrassmannian.loopGrassmannianIsoLatticeFunctor`).

The smoothness of `N` is used to lift the `R⟦t⟧`-point of `G/N`. This step fails for the kernel
`α_p` of the Frobenius of `𝔾ₐ` in characteristic `p`: a power series point of `𝔾ₐ/α_p` which lifts
to `𝔾ₐ` is a `p`-th power, so its coefficients in degrees prime to `p` vanish.

## Main results

* `TauCeti.HopfIdeal.loopGrassmannianClass_mem_range_loopGrassmannianMap_mkQuotient_iff`: the loops
  of `G` whose class comes from `Gr_N`.
* `TauCeti.HopfIdeal.isClosedImmersion_loopGrassmannianMap_mkQuotient`,
  `CommHopfAlgCat.Hom.isClosedImmersion_loopGrassmannianMap_of_smooth`: the general criteria.
* `TauCeti.CommHopfAlgCat.IsShortExact.isClosedImmersion_loopGrassmannianMap` and
  `TauCeti.CommHopfAlgCat.IsShortExact.mem_range_loopGrassmannianMap_iff`: smooth kernels.
* `CommHopfAlgCat.Hom.isClosedImmersion_loopGrassmannianMap_of_isLinearlyReductive`,
  `CommHopfAlgCat.Hom.isClosedImmersion_loopGrassmannianMap_of_reductive` and
  `CommHopfAlgCat.Hom.isClosedImmersion_loopGrassmannianMap_of_reductive_identityComponent`:
  linearly reductive subgroups, and reductive subgroups in characteristic zero.
* `TauCeti.HopfIdeal.IsNormal.isClosedImmersion_loopGrassmannianMap_mkQuotient`: smooth normal
  subgroups over a field.
* `CommHopfAlgCat.exists_isClosedImmersion_loopGrassmannianMap_coordinateHopfAlgebra_of_reductive`
  and its variant for smooth linearly reductive groups: the closed immersion into the loop
  Grassmannian of some `GLₙ`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.2,
  Proposition 1.2.6, for a homomorphism `G → GLₙ` with `GLₙ/G` affine. The proof there is stated in
  terms of torsors; here it is carried out on loops.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.FunctorOfPoints TauCeti.HopfAlgebra
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u

noncomputable section

/-- The map induced by a homomorphism of affine groups sends the class of a loop to the class of its
image. This is `CommHopfAlgCat.Hom.loopGrassmannianMap_app_projection_app` for the points over a
`k`-algebra `R`. -/
private theorem CommHopfAlgCat.Hom.loopGrassmannianMap_app_class {k : Type u} [CommRing k]
    {H K : CommHopfAlgCat.{u} k} (φ : H ⟶ K) {R : Type u} [CommRing R] [Algebra k R]
    (g : WithConv (K →ₐ[k] R⸨X⸩)) :
    φ.loopGrassmannianMap.hom.app (op (op (.of k R))) (loopGrassmannianClass g) =
      loopGrassmannianClass (BialgHom.mapDomain φ.hom g) := by
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def]
  -- `exact`, not `rw`: the group `(loopGroup k _).obj R` is `WithConv (_ →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact φ.loopGrassmannianMap_app_projection_app (op (op (.of k R))) g

namespace TauCeti.HopfIdeal

section CommRing

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} {I : HopfIdeal k H}
  {R : Type u} [CommRing R] [Algebra k R]

/-- **Loops which become integral in `G/N` come from `N`, up to a positive loop.** Let `N` be the
closed subgroup of `G = Spec H` cut out by `I`, and suppose that `H` is faithfully flat and formally
smooth over the functions `B` on `G` invariant under right translation by `N`, and that the
canonical map `H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective. Let `g` be a loop of `G` over `R` such that
`b(g⁻¹)` has no polar part for every `b ∈ B`. Then over a faithfully flat extension `S` of `R` there
is a positive loop `p` of `G` such that `g p` is a loop of `N`. -/
theorem exists_faithfullyFlat_mul_mapValue_ofPowerSeriesAlg_mem_quotientPointsSubgroup
    (hflat : I.coinvariants.val.toRingHom.FaithfullyFlat)
    (hsmooth : I.coinvariants.val.toRingHom.FormallySmooth)
    (hcan : Function.Injective I.canonicalMap)
    {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ b ∈ I.coinvariants, ∀ n < 0, (g⁻¹.ofConv b).coeff n = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (f : R →ₐ[k] S),
      f.toRingHom.FaithfullyFlat ∧ ∃ p : WithConv (H →ₐ[k] S⟦X⟧),
        AlgHom.mapValue (HahnSeries.mapAlgHom f) g *
            AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p ∈
          CommHopfAlgCat.quotientPointsSubgroup H I (.of k S⸨X⸩) := by
  have : Module.FaithfullyFlat I.coinvariants H := hflat
  have : Algebra.FormallySmooth I.coinvariants H := hsmooth
  have hinj : Function.Injective (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩) := by
    rw [HahnSeries.coe_ofPowerSeriesAlg]
    exact HahnSeries.ofPowerSeries_injective
  have hrange (b : I.coinvariants) : g⁻¹.ofConv.comp I.coinvariants.val b ∈
      Set.range (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩) := by
    rw [HahnSeries.coe_ofPowerSeriesAlg]
    exact LaurentSeries.mem_range_ofPowerSeries_iff.mpr (hg b b.property)
  -- The restriction of `g⁻¹` to `B` is a point of `G/N` with values in `R⟦t⟧`. Lift it to `G`.
  obtain ⟨S, _, _, f, hf, h, hh⟩ :=
    Algebra.FormallySmooth.exists_faithfullyFlat_powerSeries_lift (A := H)
      ((g⁻¹.ofConv.comp I.coinvariants.val).codRestrictOfInjective _ hinj hrange)
  refine ⟨S, _, _, f, hf, .toConv h, ?_⟩
  have hcomp : (AlgHom.mapValue (HahnSeries.mapAlgHom f) g⁻¹).ofConv.comp I.coinvariants.val =
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) (.toConv h)).ofConv.comp
        I.coinvariants.val := by
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
      WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_assoc, AlgHom.comp_assoc,
      ← AlgHom.codRestrictOfInjective_comp (g⁻¹.ofConv.comp I.coinvariants.val) _ hinj hrange,
      ← AlgHom.comp_assoc, HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg, AlgHom.comp_assoc, ← hh]
    -- The algebra map of `H` over `B` is by definition the inclusion.
    rfl
  have := (inv_mul_mem_quotientPointsSubgroup_iff_comp_val_eq_of_canonicalMap_injective hcan
    (A := .of k S⸨X⸩) (AlgHom.mapValue (HahnSeries.mapAlgHom f) g⁻¹)
    (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) (.toConv h))).mpr hcomp
  rwa [map_inv, inv_inv] at this

/-- The map `Gr_N ⟶ Gr_G` of a closed subgroup is a monomorphism of presheaves. -/
private theorem mono_loopGrassmannianMap_mkQuotient_hom (I : HopfIdeal k H) :
    Mono (CommHopfAlgCat.mkQuotient H I).loopGrassmannianMap.hom :=
  have := (CommHopfAlgCat.mkQuotient H I).mono_loopGrassmannianMap_of_formallyUnramified
    (.of_surjective _ (CommHopfAlgCat.mkQuotient_surjective H I))
    (.of_surjective (CommHopfAlgCat.mkQuotient_surjective H I))
  (sheafToPresheaf _ _).map_mono _

/-- The image of `Gr_N` in `Gr_G`, for a closed subgroup `N` of `G`, is an fpqc sheaf. -/
theorem isSheaf_range_loopGrassmannianMap_mkQuotient (I : HopfIdeal k H) :
    Presieve.IsSheaf (CommAlgCat.fpqcTopology k)
      (Subfunctor.range (CommHopfAlgCat.mkQuotient H I).loopGrassmannianMap.hom).toFunctor :=
  have := mono_loopGrassmannianMap_mkQuotient_hom I
  Subfunctor.isSheaf_range_of_mono
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k (H.quotient I)).property) _

/-- **Loops whose class comes from `Gr_N`.** Let `N` be the closed subgroup of `G = Spec H` cut out
by `I`, and suppose that `H` is faithfully flat and formally smooth over the functions `B` on `G`
invariant under right translation by `N`, and that the canonical map
`H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective. The class of a loop `g` of `G` over `R` lies in the image
of `Gr_N(R)` exactly when `b(g⁻¹)` has no polar part for every `b ∈ B`. -/
theorem loopGrassmannianClass_mem_range_loopGrassmannianMap_mkQuotient_iff
    (hflat : I.coinvariants.val.toRingHom.FaithfullyFlat)
    (hsmooth : I.coinvariants.val.toRingHom.FormallySmooth)
    (hcan : Function.Injective I.canonicalMap)
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    loopGrassmannianClass g ∈
        (Subfunctor.range (CommHopfAlgCat.mkQuotient H I).loopGrassmannianMap.hom).obj
          (op (op (.of k R))) ↔
      ∀ b ∈ I.coinvariants, ∀ n < 0, (g⁻¹.ofConv b).coeff n = 0 := by
  let φ := CommHopfAlgCat.mkQuotient H I
  constructor
  · rintro ⟨w, hw⟩ b hb n hn
    -- Over a faithfully flat extension `w` is the class of a loop `m` of `N`, and `g` is the
    -- product of `m` and a positive loop.
    obtain ⟨S, _, _, f, hf, m, hm⟩ :=
      exists_faithfullyFlat_loopGrassmannianMapValue_eq_loopGrassmannianClass (R := R) w
    have h : loopGrassmannianClass (BialgHom.mapDomain φ.hom m) =
        loopGrassmannianClass (AlgHom.mapValue (HahnSeries.mapAlgHom f) g) := by
      rw [← φ.loopGrassmannianMap_app_class, ← hm,
        ← loopGrassmannianMapValue_loopGrassmannianClass, ← hw, loopGrassmannianMapValue_def,
        loopGrassmannianMapValue_def]
      exact NatTrans.naturality_apply _ _ _
    rw [loopGrassmannianClass_eq_iff, ← mem_range_mapValue_ofPowerSeriesAlg_iff] at h
    obtain ⟨p, hp⟩ := h
    have hval : (AlgHom.mapValue (HahnSeries.mapAlgHom f) g⁻¹).ofConv b =
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p⁻¹).ofConv b := by
      rw [map_inv, eq_mul_of_inv_mul_eq hp.symm, mul_inv_rev, ← map_inv, ← map_inv]
      exact ofConv_mul_apply_of_mem_coinvariants hb (A := .of k S⸨X⸩) _
        (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H I (.of k S⸨X⸩) m⁻¹)
    have h0 := mem_range_mapValue_ofPowerSeriesAlg_iff.mp ⟨p⁻¹, rfl⟩ b n hn
    rw [← hval] at h0
    exact hf.injective (by simpa using h0)
  · intro hg
    obtain ⟨S, _, _, f, hf, p, m, hm⟩ :=
      exists_faithfullyFlat_mul_mapValue_ofPowerSeriesAlg_mem_quotientPointsSubgroup
        hflat hsmooth hcan hg
    refine (loopGrassmannianMapValue_mem_iff_of_faithfullyFlat
      (isSheaf_range_loopGrassmannianMap_mkQuotient I) hf).mp ⟨loopGrassmannianClass m, ?_⟩
    rw [φ.loopGrassmannianMap_app_class, loopGrassmannianMapValue_loopGrassmannianClass, eq_comm,
      loopGrassmannianClass_eq_iff, ← mem_range_mapValue_ofPowerSeriesAlg_iff]
    exact ⟨p, eq_inv_mul_of_mul_eq hm.symm⟩

/-- **Closed subgroups with affine quotient give closed immersions of loop Grassmannians.** Let `N`
be the closed subgroup of `G = Spec H` cut out by `I`, and suppose that `H` is faithfully flat and
formally smooth over the functions `B` on `G` invariant under right translation by `N`, and that the
canonical map `H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective. Then `Gr_N ⟶ Gr_G` is a closed
immersion. -/
theorem isClosedImmersion_loopGrassmannianMap_mkQuotient
    (hflat : I.coinvariants.val.toRingHom.FaithfullyFlat)
    (hsmooth : I.coinvariants.val.toRingHom.FormallySmooth)
    (hcan : Function.Injective I.canonicalMap) :
    IsClosedImmersion (CommHopfAlgCat.mkQuotient H I).loopGrassmannianMap.hom where
  injective A := by
    have := mono_loopGrassmannianMap_mkQuotient_hom I
    exact (mono_iff_injective _).mp inferInstance
  isClosedSubfunctor_range := by
    refine isClosedSubfunctor_of_isSheaf_of_exists_faithfullyFlat
      ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property).isSeparated
      (isSheaf_range_loopGrassmannianMap_mkQuotient I) fun A z ↦ ?_
    -- For the class of a loop `g` the image is cut out by the polar coefficients of `b(g⁻¹)`.
    obtain ⟨S, _, _, f, hf, g, hg⟩ :=
      exists_faithfullyFlat_loopGrassmannianMapValue_eq_loopGrassmannianClass (R := A) z
    refine ⟨.of k S, CommAlgCat.ofHom f, hf,
      Ideal.span {s | ∃ b ∈ I.coinvariants, ∃ n < 0, (g⁻¹.ofConv b).coeff n = s}, fun C ψ ↦ ?_⟩
    rw [loopGrassmannianMapValue_def] at hg
    rw [hg, loopGrassmannian_map_loopGrassmannianClass]
    refine (loopGrassmannianClass_mem_range_loopGrassmannianMap_mkQuotient_iff
      hflat hsmooth hcan).trans ?_
    have hker (J : Ideal S) : (∀ s ∈ J, ψ.hom s = 0) ↔ J ≤ RingHom.ker (ψ.hom : S →+* C) := .rfl
    rw [hker, Ideal.span_le, ← map_inv]
    constructor
    · rintro h _ ⟨b, hb, n, hn, rfl⟩
      simpa using h b hb n hn
    · intro h b hb n hn
      simpa using h ⟨b, hb, n, hn, rfl⟩

end CommRing

end TauCeti.HopfIdeal

namespace CommHopfAlgCat.Hom

/-- If an affine group `G` is faithfully flat over the spectrum of the functions `B` invariant under
a smooth closed subgroup `N`, and the canonical map of `N` is injective, then `G → Spec B` is
formally smooth. -/
private theorem formallySmooth_val_coinvariants {k : Type u} [CommRing k]
    {H K : CommHopfAlgCat.{u} k} [Algebra.Smooth k K] (φ : H ⟶ K)
    (hφ : Function.Surjective φ.hom)
    (hflat : (HopfIdeal.kerOfSurjective φ.hom hφ).coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective (HopfIdeal.kerOfSurjective φ.hom hφ).canonicalMap) :
    (HopfIdeal.kerOfSurjective φ.hom hφ).coinvariants.val.toRingHom.FormallySmooth :=
  ((HopfIdeal.smooth_val_coinvariants_iff hflat hcan).mpr
    (.of_equiv (HopfIdeal.kerLiftBialgEquiv φ.hom hφ).symm.toAlgEquiv)).formallySmooth

/-- The image of the map of loop Grassmannians induced by a closed immersion of affine groups only
depends on the closed subgroup. -/
theorem range_loopGrassmannianMap_of_surjective {k : Type u} [CommRing k]
    {H K : CommHopfAlgCat.{u} k} (φ : H ⟶ K) (hφ : Function.Surjective φ.hom) :
    Subfunctor.range φ.loopGrassmannianMap.hom = Subfunctor.range
      (mkQuotient H (HopfIdeal.kerOfSurjective φ.hom hφ)).loopGrassmannianMap.hom := by
  let e := quotientKerOfSurjectiveIso φ hφ
  have : IsIso e.hom.loopGrassmannianMap := ⟨e.inv.loopGrassmannianMap, by
    rw [← loopGrassmannianMap_comp, e.inv_hom_id, loopGrassmannianMap_id], by
    rw [← loopGrassmannianMap_comp, e.hom_inv_id, loopGrassmannianMap_id]⟩
  have : IsIso e.hom.loopGrassmannianMap.hom := (sheafToPresheaf _ _).map_isIso _
  have he : φ.loopGrassmannianMap.hom = e.hom.loopGrassmannianMap.hom ≫
      (mkQuotient H (HopfIdeal.kerOfSurjective φ.hom hφ)).loopGrassmannianMap.hom := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← loopGrassmannianMap_comp,
      mkQuotient_comp_quotientKerOfSurjectiveIso_hom]
  rw [he, Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top]

/-- **Smooth closed subgroups with affine quotient.** Let `φ : H ⟶ K` be the surjection of
coordinate Hopf algebras given by a closed immersion of affine groups `N → G`, where `N` is smooth.
Suppose that `H` is faithfully flat over the functions `B` on `G` invariant under right translation
by `N`, and that the canonical map `H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective, where `I` is the kernel
of `φ`. Then `Gr_N ⟶ Gr_G` is a closed immersion. -/
theorem isClosedImmersion_loopGrassmannianMap_of_smooth {k : Type u} [CommRing k]
    {H K : CommHopfAlgCat.{u} k} [Algebra.Smooth k K] (φ : H ⟶ K)
    (hφ : Function.Surjective φ.hom)
    (hflat : (HopfIdeal.kerOfSurjective φ.hom hφ).coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective (HopfIdeal.kerOfSurjective φ.hom hφ).canonicalMap) :
    IsClosedImmersion φ.loopGrassmannianMap.hom := by
  have := φ.mono_loopGrassmannianMap_of_formallyUnramified (.of_surjective _ hφ) (.of_surjective hφ)
  refine ⟨Sheaf.injective_app_of_mono _, ?_⟩
  rw [φ.range_loopGrassmannianMap_of_surjective hφ]
  exact (HopfIdeal.isClosedImmersion_loopGrassmannianMap_mkQuotient hflat
    (φ.formallySmooth_val_coinvariants hφ hflat hcan) hcan).isClosedSubfunctor_range

end CommHopfAlgCat.Hom

namespace TauCeti.CommHopfAlgCat.IsShortExact

variable {k : Type u} [CommRing k] {Q G N : CommHopfAlgCat.{u} k}
  [Algebra.Smooth k N] {p : Q ⟶ G} {i : G ⟶ N}

/-- **Smooth kernels give closed immersions of loop Grassmannians.** For a short exact sequence
`1 → N → G → Q → 1` of affine groups over a commutative ring, with `N` smooth, the map
`Gr_N ⟶ Gr_G` is a closed immersion. -/
theorem isClosedImmersion_loopGrassmannianMap (h : IsShortExact p i) :
    IsClosedImmersion i.loopGrassmannianMap.hom :=
  i.isClosedImmersion_loopGrassmannianMap_of_smooth h.surjective h.faithfullyFlat_val_coinvariants
    h.canonicalMap_injective

/-- **The loop Grassmannian of a smooth kernel is the fibre over the base point.** For a short exact
sequence `1 → N → G → Q → 1` of affine groups over a commutative ring, with `N` smooth,
a point of `Gr_G` comes from `Gr_N` exactly when it maps to the base point of `Gr_Q`. -/
theorem mem_range_loopGrassmannianMap_iff (h : IsShortExact p i) {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k G).obj.obj A} :
    z ∈ (Subfunctor.range i.loopGrassmannianMap.hom).obj A ↔
      p.loopGrassmannianMap.hom.app A z = loopGrassmannianBasePoint k Q A := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [← hw, ← NatTrans.comp_app_apply, ← ObjectProperty.FullSubcategory.comp_hom,
      ← CommHopfAlgCat.Hom.loopGrassmannianMap_comp, h.comp_eq_unit_comp_counit,
      CommHopfAlgCat.Hom.loopGrassmannianMap_unit_comp_counit_app]
  have hflat := h.faithfullyFlat_val_coinvariants
  have hcan := h.canonicalMap_injective
  -- Over a faithfully flat extension `z` is the class of a loop `g` whose image in `Q` is positive.
  obtain ⟨S, _, _, f, hf, g, hg⟩ :=
    exists_faithfullyFlat_loopGrassmannianMapValue_eq_loopGrassmannianClass (R := A.unop.unop) z
  have hp : loopGrassmannianClass (BialgHom.mapDomain p.hom g) =
      loopGrassmannianBasePoint k Q (op (op (.of k S))) := by
    rw [← loopGrassmannian_map_basePoint k Q (CommAlgCat.ofHom f).op.op, ← hz]
    refine .trans ?_ (NatTrans.naturality_apply (F := (loopGrassmannian k G).obj)
      (G := (loopGrassmannian k Q).obj) p.loopGrassmannianMap.hom
      (Y := op (op (.of k S))) (CommAlgCat.ofHom f).op.op z)
    rw [← loopGrassmannianMapValue_def, hg, p.loopGrassmannianMap_app_class]
  rw [i.range_loopGrassmannianMap_of_surjective h.surjective,
    ← loopGrassmannianMapValue_mem_iff_of_faithfullyFlat (R := A.unop.unop)
      (HopfIdeal.isSheaf_range_loopGrassmannianMap_mkQuotient _) hf, hg,
    HopfIdeal.loopGrassmannianClass_mem_range_loopGrassmannianMap_mkQuotient_iff hflat
      (i.formallySmooth_val_coinvariants h.surjective hflat hcan) hcan, h.coinvariants_eq_range]
  rw [← loopGrassmannianClass_one, loopGrassmannianClass_eq_iff, mul_one, ← map_inv] at hp
  rintro _ ⟨q, rfl⟩
  simpa using hp q

end TauCeti.CommHopfAlgCat.IsShortExact

namespace TauCeti.HopfIdeal

/-- **Smooth normal subgroups over a field.** The inclusion of a smooth normal closed subgroup `N`
of an affine group `G` over a field induces a closed immersion `Gr_N ⟶ Gr_G`. The group `G` need
not be smooth or of finite type. -/
theorem IsNormal.isClosedImmersion_loopGrassmannianMap_mkQuotient
    {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} {I : HopfIdeal k H} (hI : I.IsNormal)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] :
    IsClosedImmersion (CommHopfAlgCat.mkQuotient H I).loopGrassmannianMap.hom :=
  (CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient hI).isClosedImmersion_loopGrassmannianMap

end TauCeti.HopfIdeal

namespace CommHopfAlgCat

variable {k : Type u} [Field k]

/-- **Smooth linearly reductive subgroups over a field.** Let `φ : H ⟶ K` be the surjection of
coordinate Hopf algebras given by a closed immersion of affine groups `N → G` over a field, where
`G` is geometrically reduced and of finite type, and `N` is smooth and linearly reductive. Then
`Gr_N ⟶ Gr_G` is a closed immersion. -/
theorem Hom.isClosedImmersion_loopGrassmannianMap_of_isLinearlyReductive
    {H K : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H]
    [Algebra.Smooth k K] (φ : H ⟶ K) (hφ : Function.Surjective φ.hom)
    (hK : Coalgebra.IsLinearlyReductive.{u, u, u} k K) :
    IsClosedImmersion φ.loopGrassmannianMap.hom := by
  have : Coalgebra.IsLinearlyReductive.{u, u, u} k
      (H ⧸ (HopfIdeal.kerOfSurjective φ.hom hφ).toIdeal) :=
    (linearlyReductiveCommHopfAlgProperty_iff k _).mp <|
      (linearlyReductiveCommHopfAlgProperty k).prop_of_iso (quotientKerOfSurjectiveIso φ hφ).symm
        ((linearlyReductiveCommHopfAlgProperty_iff k K).mpr hK)
  exact φ.isClosedImmersion_loopGrassmannianMap_of_smooth hφ
    (HopfIdeal.faithfullyFlat_coinvariants_of_isLinearlyReductive _ this)
    (HopfIdeal.canonicalMap_bijective_of_isLinearlyReductive _ this).injective

/-- **Subgroups with reductive identity component, in characteristic zero.** Let `φ : H ⟶ K` be the
surjection of coordinate Hopf algebras given by a closed immersion `N → G` of affine groups of
finite type over a field `k` of characteristic zero, and suppose that the identity component of `N`
over an algebraic closure of `k` is reductive; `N` itself need not be connected. Then
`Gr_N ⟶ Gr_G` is a closed immersion. -/
theorem Hom.isClosedImmersion_loopGrassmannianMap_of_reductive_identityComponent [CharZero k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (φ : H ⟶ K) (hφ : Function.Surjective φ.hom.hom)
    (hK : reductiveCommHopfAlgProperty (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.identityComponent
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) K))) :
    IsClosedImmersion φ.hom.loopGrassmannianMap.hom := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero k H
  have : Algebra.Smooth k K := HopfAlgebra.smooth_of_charZero k K
  exact φ.hom.isClosedImmersion_loopGrassmannianMap_of_isLinearlyReductive hφ
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      ((linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent K).mpr hK))

/-- **Reductive subgroups in characteristic zero.** Let `φ : H ⟶ K` be the surjection of coordinate
Hopf algebras given by a closed immersion `N → G` of affine groups of finite type over a field of
characteristic zero, with `N` reductive. Then `Gr_N ⟶ Gr_G` is a closed immersion. The group `G`
need not be reductive. -/
theorem Hom.isClosedImmersion_loopGrassmannianMap_of_reductive [CharZero k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (φ : H ⟶ K) (hφ : Function.Surjective φ.hom.hom)
    (hK : reductiveCommHopfAlgProperty k K) :
    IsClosedImmersion φ.hom.loopGrassmannianMap.hom := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero k H
  have : Algebra.Smooth k K := HopfAlgebra.smooth_of_charZero k K
  exact φ.hom.isClosedImmersion_loopGrassmannianMap_of_isLinearlyReductive hφ
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp hK.linearlyReductive)

/-- **The loop Grassmannian of a smooth linearly reductive group is closed in that of some `GLₙ`.**
A smooth linearly reductive group `G` over a field has a closed immersion into some `GLₙ` such that
the induced map `Gr_G ⟶ Gr_{GLₙ}` is a closed immersion. -/
theorem exists_isClosedImmersion_loopGrassmannianMap_coordinateHopfAlgebra_of_isLinearlyReductive
    (H : CommHopfAlgCat.{u} k) [Algebra.Smooth k H]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    ∃ (n : ℕ) (φ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H), Function.Surjective φ.hom ∧
      IsClosedImmersion φ.loopGrassmannianMap.hom := by
  obtain ⟨n, φ, hφ⟩ := Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective (k := k) (H := H)
  exact ⟨n, ofHom φ, hφ,
    (ofHom φ).isClosedImmersion_loopGrassmannianMap_of_isLinearlyReductive hφ hH⟩

/-- **The loop Grassmannian of a reductive group is closed in that of some `GLₙ`**, in
characteristic zero. A reductive group `G` over a field of characteristic zero has a closed
immersion into some `GLₙ` such that the induced map `Gr_G ⟶ Gr_{GLₙ}` is a closed immersion. -/
theorem exists_isClosedImmersion_loopGrassmannianMap_coordinateHopfAlgebra_of_reductive [CharZero k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (hH : reductiveCommHopfAlgProperty k H) :
    ∃ (n : ℕ) (φ : GeneralLinear.coordinateHopfAlgebra k n ⟶ H.obj), Function.Surjective φ.hom ∧
      IsClosedImmersion φ.loopGrassmannianMap.hom :=
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero k H
  exists_isClosedImmersion_loopGrassmannianMap_coordinateHopfAlgebra_of_isLinearlyReductive H.obj
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp hH.linearlyReductive)

end CommHopfAlgCat

end
