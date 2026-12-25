/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution
import TauCeti.Algebra.Module.ProjectiveLattice.Descent
import TauCeti.Algebra.Module.ProjectiveLattice.ValuationRing
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.Quotient

/-!
# The valuative criterion for the Witt vector affine Grassmannian

Let `p` be a prime, `V` a perfect valuation ring with `p = 0` and `K` its field of fractions, which
is again perfect. This file shows that the points over `V` and over `K` agree for

* the functor of Witt vector lattices of `GL_n` (`TauCeti.AffineGrassmannian.wittLatticeFunctor`),
  whose points over a perfect ring `A` are the finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`;
* its subfunctors of lattices with bounded poles and its bounded pieces `Gr_{≤μ}`;
* the Demazure resolutions `D_μ` of the bounded pieces.

These are the existence and uniqueness parts of the valuative criteria of properness and
separatedness. It follows that `D_μ → Gr_{≤μ}` satisfies the relative criterion as well: a point of
`D_μ` over `K` and a point of `Gr_{≤μ}` over `V` with the same image in `Gr_{≤μ}(K)` come from a
unique point of `D_μ` over `V`.

Uniqueness holds along every injective map from a perfect ring. Existence uses that `W(V) ⧸ p = V`
is a valuation ring with field of fractions `W(K) ⧸ p = K`, and that lattices extend in this case
(`TauCeti.ProjectiveLattice.exists_baseChange_eq_of_valuationRing`). The extension lies in
`Gr_{≤μ}(V)` because membership in `Gr_{≤μ}` is reflected along injective maps from a perfect ring,
as `Gr_{≤μ}` is closed.

## Main results

* `TauCeti.AffineGrassmannian.map_mem_boundedWittLatticeSubfunctor_iff`,
  `TauCeti.AffineGrassmannian.map_mem_schubertWittLatticeSubfunctor_iff`: pole bounds and membership
  in `Gr_{≤μ}` are reflected along injective maps from a perfect ring.
* `TauCeti.AffineGrassmannian.wittLatticeFunctor_map_bijective_of_valuationRing`,
  `TauCeti.AffineGrassmannian.boundedWittLatticeSubfunctor_map_bijective_of_valuationRing`,
  `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor_map_bijective_of_valuationRing`,
  `TauCeti.AffineGrassmannian.wittDemazureResolution_map_bijective_of_valuationRing`: the points
  over `V` and `K` agree.
* `TauCeti.AffineGrassmannian.existsUnique_wittDemazureResolutionToSchubert_app_eq`: the relative
  criterion for `D_μ → Gr_{≤μ}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
* [The Stacks Project, Tag 0BX5](https://stacks.math.columbia.edu/tag/0BX5), for the valuative
  criterion of properness.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section Injective

variable {A A' : (isReducedFpAlgebra.{u} p).FullSubcategory} [PerfectRing A.obj p] (f : A ⟶ A')

/-- **Pole bounds are reflected along injective maps.** Let `A → A'` be injective with `A` perfect.
A lattice over `W(A)` has poles of order at most `N` as soon as its base change to `W(A')` does. -/
theorem map_mem_boundedWittLatticeSubfunctor_iff (hf : Function.Injective f.hom.hom) {N : ℕ}
    {Λ : (wittLatticeFunctor p n).obj A} :
    (wittLatticeFunctor p n).map f Λ ∈ (boundedWittLatticeSubfunctor p n N).obj A' ↔
      Λ ∈ (boundedWittLatticeSubfunctor p n N).obj A := by
  rw [mem_boundedWittLatticeSubfunctor, mem_boundedWittLatticeSubfunctor,
    wittLatticeFunctor_map_apply, ← isBoundedBy_awayNatCastBaseChange_iff (WittVector.map f.hom.hom)
      fun _ ↦ (WittVector.natCast_dvd_map_iff (isReducedFpAlgebra_iff.mp A.property).2 hf).mp,
    map_pow, map_natCast]

/-- **Membership in `Gr_{≤μ}` is reflected along injective maps** `A → A'` with `A` perfect. The
ideal cutting out the locus in `Spec A` where a lattice lies in `Gr_{≤μ}` maps to zero in every
perfect field over `A'`, hence in the reduced ring `A'`, so it is zero. -/
theorem map_mem_schubertWittLatticeSubfunctor_iff (hf : Function.Injective f.hom.hom)
    {μ : Fin n → ℕ} {Λ : (wittLatticeFunctor p n).obj A} :
    (wittLatticeFunctor p n).map f Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A' ↔
      Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A := by
  refine ⟨fun h ↦ ?_, fun h ↦ (schubertWittLatticeSubfunctor p n μ).map f h⟩
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff μ Λ
  have hid := hI (𝟙 A)
  rw [(wittLatticeFunctor p n).map_id] at hid
  refine hid.mpr fun a ha ↦ hf ?_
  have hA' := isReducedFpAlgebra_iff.mp A'.property
  have := hA'.1
  rw [map_zero]
  refine eq_zero_of_forall_map_perfectField_eq_zero p hA'.2 fun K _ _ _ φ ↦ ?_
  let g : A' ⟶ ⟨CommRingCat.of K, isReducedFpAlgebra_of_charP⟩ :=
    ObjectProperty.homMk (CommRingCat.ofHom φ)
  have : PerfectRing (CommRingCat.of K) p := ‹PerfectRing K p›
  have hg := (schubertWittLatticeSubfunctor p n μ).map g h
  rw [Set.mem_preimage, ← Functor.map_comp_apply] at hg
  exact (hI (f ≫ g)).mp hg ha

end Injective

section ValuationRing

variable {V K : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [PerfectRing V p] [Field K]
  [Algebra V K] [IsFractionRing V K] (hV : isReducedFpAlgebra p (CommRingCat.of V))
  (hK : isReducedFpAlgebra p (CommRingCat.of K))

/-- The inclusion `V → K` of a domain in its field of fractions, as a map of coefficient rings of
the Witt vector lattice functor. -/
abbrev fractionRingHom : (⟨CommRingCat.of V, hV⟩ : (isReducedFpAlgebra.{u} p).FullSubcategory) ⟶
    ⟨CommRingCat.of K, hK⟩ :=
  ObjectProperty.homMk (CommRingCat.ofHom (algebraMap V K))

omit [IsDomain V] [ValuationRing V] in
include hV in
private theorem perfectRing_of_isFractionRing : PerfectRing K p := by
  have := (IsFractionRing.injective V K).isDomain (algebraMap V K)
  have : CharP V p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (isReducedFpAlgebra_iff.mp hV).2
  exact IsLocalization.perfectRing p (nonZeroDivisors V) K

/-- **The valuative criterion for Witt vector lattices.** For a perfect valuation ring `V` with
field of fractions `K`, every finite projective `W(K)`-lattice in `W(K)[1/p]ⁿ` is the base change of
a unique finite projective `W(V)`-lattice in `W(V)[1/p]ⁿ`. -/
theorem wittLatticeFunctor_map_bijective_of_valuationRing :
    Function.Bijective ((wittLatticeFunctor p n).map (fractionRingHom hV hK)) := by
  have hV0 : (p : V) = 0 := (isReducedFpAlgebra_iff.mp hV).2
  have hK0 : (p : K) = 0 := (isReducedFpAlgebra_iff.mp hK).2
  have : PerfectRing K p := perfectRing_of_isFractionRing hV
  exact awayNatCastBaseChange_bijective_of_valuationRing (WittVector.map (algebraMap V K))
    (WittVector.ker_constantCoeff_of_natCast_eq_zero hV0) (WittVector.constantCoeff_surjective p)
    (WittVector.ker_constantCoeff_of_natCast_eq_zero hK0) (WittVector.constantCoeff_surjective p)
    fun x ↦ WittVector.map_coeff _ x 0

/-- If a subfunctor is reflected by a map on which the functor is bijective, it is bijective on
that map too. -/
private theorem toFunctor_map_bijective {C : Type*} [Category* C] {F : C ⥤ Type u}
    (G : Subfunctor F) {X Y : C} (f : X ⟶ Y) (hf : Function.Bijective (F.map f))
    (hG : ∀ x, F.map f x ∈ G.obj Y ↔ x ∈ G.obj X) : Function.Bijective (G.toFunctor.map f) :=
  ⟨fun x y h ↦ Subtype.ext (hf.1 (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hf.2 y
    exact ⟨⟨x, (hG x).mp hy⟩, rfl⟩⟩

/-- **The valuative criterion for the lattices with bounded poles.** For a perfect valuation ring
`V` with field of fractions `K`, the lattices with poles of order at most `N` over `V` and over `K`
agree. -/
theorem boundedWittLatticeSubfunctor_map_bijective_of_valuationRing (N : ℕ) :
    Function.Bijective
      ((boundedWittLatticeSubfunctor p n N).toFunctor.map (fractionRingHom hV hK)) :=
  have : PerfectRing (CommRingCat.of V) p := ‹PerfectRing V p›
  toFunctor_map_bijective _ _ (wittLatticeFunctor_map_bijective_of_valuationRing hV hK) fun _ ↦
    map_mem_boundedWittLatticeSubfunctor_iff _ (IsFractionRing.injective V K)

/-- **The valuative criterion for the bounded piece `Gr_{≤μ}`**: for a perfect valuation ring `V`
with field of fractions `K`, the map `Gr_{≤μ}(V) → Gr_{≤μ}(K)` is bijective. -/
theorem schubertWittLatticeSubfunctor_map_bijective_of_valuationRing (μ : Fin n → ℕ) :
    Function.Bijective
      ((schubertWittLatticeSubfunctor p n μ).toFunctor.map (fractionRingHom hV hK)) :=
  have : PerfectRing (CommRingCat.of V) p := ‹PerfectRing V p›
  toFunctor_map_bijective _ _ (wittLatticeFunctor_map_bijective_of_valuationRing hV hK) fun _ ↦
    map_mem_schubertWittLatticeSubfunctor_iff _ (IsFractionRing.injective V K)

/-- **The valuative criterion for the Demazure resolution**: for a perfect valuation ring `V` with
field of fractions `K`, the map `D_μ(V) → D_μ(K)` is bijective. -/
theorem wittDemazureResolution_map_bijective_of_valuationRing (μ : Fin n → ℕ) :
    Function.Bijective ((wittDemazureResolution p n μ).map (fractionRingHom hV hK)) := by
  have hV0 : (p : V) = 0 := (isReducedFpAlgebra_iff.mp hV).2
  have hK0 : (p : K) = 0 := (isReducedFpAlgebra_iff.mp hK).2
  have : PerfectRing K p := perfectRing_of_isFractionRing hV
  exact DemazureSublattice.awayNatCastBaseChange_bijective_of_valuationRing
    (WittVector.map (algebraMap V K))
    (WittVector.ker_constantCoeff_of_natCast_eq_zero hV0) (WittVector.constantCoeff_surjective p)
    (WittVector.ker_constantCoeff_of_natCast_eq_zero hK0) (WittVector.constantCoeff_surjective p)
    (fun x ↦ WittVector.map_coeff _ x 0) (awayNatCastBaseChange_standard _)

/-- **The valuative criterion for the map from the Demazure resolution to `Gr_{≤μ}`.** Let `V` be a
perfect valuation ring with field of fractions `K`. A point `Λ` of `Gr_{≤μ}` over `V` and a point
`x` of `D_μ` over `K` with the same image in `Gr_{≤μ}(K)` come from a unique point of `D_μ` over
`V`. -/
theorem existsUnique_wittDemazureResolutionToSchubert_app_eq {μ : Fin n → ℕ}
    (Λ : (schubertWittLatticeSubfunctor p n μ).toFunctor.obj ⟨CommRingCat.of V, hV⟩)
    (x : (wittDemazureResolution p n μ).obj ⟨CommRingCat.of K, hK⟩)
    (h : (wittDemazureResolutionToSchubert p n μ).app _ x =
      (schubertWittLatticeSubfunctor p n μ).toFunctor.map (fractionRingHom hV hK) Λ) :
    ∃! y : (wittDemazureResolution p n μ).obj ⟨CommRingCat.of V, hV⟩,
      (wittDemazureResolutionToSchubert p n μ).app _ y = Λ ∧
        (wittDemazureResolution p n μ).map (fractionRingHom hV hK) y = x := by
  obtain ⟨y, rfl⟩ := (wittDemazureResolution_map_bijective_of_valuationRing hV hK μ).2 x
  refine ⟨y, ⟨(schubertWittLatticeSubfunctor_map_bijective_of_valuationRing hV hK μ).1 ?_, rfl⟩,
    fun z hz ↦ (wittDemazureResolution_map_bijective_of_valuationRing hV hK μ).1 hz.2⟩
  rw [← h, ← NatTrans.naturality_apply]

end ValuationRing

end TauCeti.AffineGrassmannian
