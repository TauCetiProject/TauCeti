/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.InfinitesimalPoints.ZPow
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Étale multiplication on smooth commutative group schemes over a field

On a smooth commutative group scheme over a field, multiplication by an integer invertible
in the field is étale. A lift along a square-zero thickening can be corrected uniquely by
an infinitesimal point at the identity, where multiplication by the integer is bijective.
The scheme-theoretic torsion, as the fibre over the unit section, is therefore étale.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8, Theorem 8.2, for the abelian variety statement.
* The Stacks Project, Lemma 37.8.10 (02HM), for the infinitesimal criterion for étaleness.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K]

private theorem existsUnique_mulBy_lift (G : CommGrp (Over (Spec (.of K))))
    (B : CommRingCat.{u}) (t : Spec B ⟶ Spec (.of K))
    (I : Ideal B) (hI : I ^ 2 = ⊥) (n : ℤ) (hn : (n : K) ≠ 0) (x y : Over.mk t ⟶ G.X)
    (h : y / x ^ n ∈ infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t) :
    ∃! z : Over.mk t ⟶ G.X,
      z / x ∈ infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t ∧ z ^ n = y := by
  have hunit : IsUnit (n : B) := by
    obtain ⟨t', _⟩ := Spec.map_surjective t
    rw [← map_intCast t'.hom]
    exact (isUnit_iff_ne_zero.mpr hn).map t'.hom
  have hb := bijective_zpow_ker_squareZero G.X t I hI n hunit
  -- Divide the discrepancy between the desired image and the current image in the kernel.
  let d : infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t := ⟨y / x ^ n, h⟩
  obtain ⟨w, hw⟩ : ∃ w, w ^ n = d := hb.2 d
  have hw' : (w : Over.mk t ⟶ G.X) ^ n = y / x ^ n := congrArg Subtype.val hw
  refine ⟨(w : Over.mk t ⟶ G.X) * x, ⟨by simp, ?_⟩, ?_⟩
  · rw [mul_zpow, hw', div_mul_cancel]
  · rintro z ⟨hz, hzy⟩
    let v : infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t := ⟨z / x, hz⟩
    have hv : v ^ n = w ^ n := by
      rw [hw]
      exact Subtype.ext (by simp only [Subgroup.coe_zpow, v, div_zpow, hzy, d])
    exact div_eq_iff_eq_mul.mp (congrArg Subtype.val (hb.1 hv))

private theorem formallyEtale_openImmersion_comp_zpow
    (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom]
    {U : Scheme.{u}} [IsAffine U] (u : U ⟶ G.X.left) [IsOpenImmersion u]
    (n : ℤ) (hn : (n : K) ≠ 0) :
    AlgebraicGeometry.FormallyEtale (u ≫ (𝟙 G.X ^ n : G.X ⟶ G.X).left) := by
  rw [AlgebraicGeometry.formallyEtale_iff_existsUnique_lift_quotient]
  intro B I hI a b h
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let f : G.X ⟶ G.X := 𝟙 G.X ^ n
  let t := b ≫ G.X.hom
  let j : Over.mk (i ≫ t) ⟶ Over.mk t := Over.homMk i
  have hπ : a ≫ u ≫ G.X.hom = i ≫ t := by
    rw [← Over.w f, reassoc_of% h]
  -- Lift the original point through the smooth affine chart first.
  obtain ⟨l, hl, hlπ⟩ := (AlgebraicGeometry.formallySmooth_iff_exists_lift_quotient
    (u ≫ G.X.hom)).mp inferInstance B I hI a t hπ
  let x : Over.mk t ⟶ G.X := Over.homMk (l ≫ u) (by
    simpa only [Category.assoc, Over.mk_hom] using hlπ)
  let y : Over.mk t ⟶ G.X := Over.homMk b
  have hpow (w : Over.mk t ⟶ G.X) : w ≫ f = w ^ n := by
    simp only [f, GrpObj.comp_zpow, Category.comp_id]
  have hx : j ≫ x ^ n = j ≫ y := by
    rw [← hpow]
    apply Over.OverMorphism.ext
    simpa only [j, x, y, i, f, Over.comp_left, Over.homMk_left, ← Category.assoc, hl] using h
  obtain ⟨z, ⟨hz, hzb⟩, huniq⟩ :=
    existsUnique_mulBy_lift G B t I hI n hn x y (div_mem_infinitesimalPoints_iff.2 hx.symm)
  have hi : AlgebraicGeometry.IsFirstOrderThickening i :=
    AlgebraicGeometry.IsFirstOrderThickening.SpecMap_quotient_mk hI
  have hza : i ≫ z.left = a ≫ u := by
    simpa only [j, i, x, Over.comp_left, Over.homMk_left, ← Category.assoc, hl]
      using congrArg Over.Hom.left (div_mem_infinitesimalPoints_iff.1 hz)
  -- The correction has the same reduction, so it still lands in the original chart.
  have hzu : Set.range z.left ⊆ Set.range u := by
    rw [← range_eq_range_of_surjective _ _ i rfl, hza, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  let z' := IsOpenImmersion.lift u z.left hzu
  have hz'u : z' ≫ u = z.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨z', ⟨(cancel_mono u).1 ?_, ?_⟩, ?_⟩
  · rwa [Category.assoc, hz'u]
  · rw [← Category.assoc, hz'u, ← Over.comp_left, hpow, hzb]
    simp only [y, Over.homMk_left]
  · rintro z₀ ⟨hz₀, hz₀f⟩
    let z₁ : Over.mk t ⟶ G.X := Over.homMk (z₀ ≫ u) (by
      rw [Category.assoc, ← Over.w f, reassoc_of% hz₀f]
      simp only [Over.mk_hom, t])
    have hz₁ : j ≫ z₁ = j ≫ x := Over.OverMorphism.ext (by
      simp only [z₁, j, i, x, Over.comp_left, Over.homMk_left, ← Category.assoc, hz₀, hl])
    have hz₁f : z₁ ^ n = y := by
      rw [← hpow]
      exact Over.OverMorphism.ext (by
        simpa only [z₁, y, f, Over.comp_left, Over.homMk_left, Category.assoc] using hz₀f)
    exact (cancel_mono u).1 ((congrArg Over.Hom.left
      (huniq z₁ ⟨div_mem_infinitesimalPoints_iff.2 hz₁, hz₁f⟩)).trans hz'u.symm)

/-- The multiplication-by-`n` endomorphism of a smooth commutative group scheme over a field
is étale when `n` is nonzero in the field. -/
theorem etale_zpow_of_intCast_ne_zero (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom]
    {n : ℤ} (hn : (n : K) ≠ 0) : Etale ((𝟙 G.X ^ n : G.X ⟶ G.X).left) := by
  let f : G.X ⟶ G.X := 𝟙 G.X ^ n
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  refine IsZariskiLocalAtSource.of_openCover (P := @Etale.{u}) G.X.left.affineCover fun k ↦ ?_
  let u := G.X.left.affineCover.f k
  have hfp : LocallyOfFinitePresentation (f.left ≫ G.X.hom) := by
    rw [Over.w f]
    infer_instance
  have := locallyOfFinitePresentation_of_comp f.left G.X.hom
  have := formallyEtale_openImmersion_comp_zpow G u n hn
  exact AlgebraicGeometry.etale_of_formallyEtale (u ≫ f.left)

/-- The scheme-theoretic `n`-torsion of a smooth commutative group scheme over a field
is étale over the field when `n` is invertible there. -/
theorem etale_torsion_hom_of_intCast_ne_zero (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom]
    {n : ℤ} (hn : (n : K) ≠ 0) : Etale (torsion G n).X.hom := by
  rw [torsion_eq_kernel]
  apply Grp.etale_kernel_hom
  rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom]
  exact etale_zpow_of_intCast_ne_zero G hn

end TauCeti.GroupScheme
