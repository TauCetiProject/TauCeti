/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# Normal crossings divisors

An ideal sheaf `D` on a scheme `X` is a *normal crossings divisor* (`IsNormalCrossings`) if it
becomes a strict normal crossings divisor (`IsStrictNormalCrossings`) after base change along some
surjective étale morphism `f : X' ⟶ X`. Unlike strict normal crossings, components of `D` may cross
themselves: a nodal curve on a smooth surface is normal crossings, even when irreducible.

The global cover is the formulation of de Jong (1996, §2.4) for divisors on Noetherian schemes.
Stacks Project Tag 0CBN defines normal crossings for effective Cartier divisors on locally
Noetherian schemes using an étale neighbourhood of each point of the divisor. A global witness
supplies those neighbourhoods. In Lean, `SNCData` has finitely many components, and
`isNormalCrossings_of_forall_exists_etale` assembles pointwise witnesses when the support is
quasi-compact.

Because strict normal crossings divisors pull back along smooth morphisms, normal crossings
divisors pull back along smooth morphisms and satisfy étale descent
(`IsNormalCrossings.comap`, `IsNormalCrossings.of_etale_of_support_subset_range`). Along a normal
crossings divisor the local rings of `X` are regular. With a finitely generated ideal sheaf, `D`
is an effective Cartier divisor. At every point `x`, its stalk order `D.stalkOrder x` is at most
the local Krull dimension `dim 𝒪_{X,x}` (`IsNormalCrossings.stalkOrder_le_ringKrullDim`).

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings`: `D` pulls back to a strict normal
  crossings divisor along a surjective étale morphism.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings.isNormalCrossings`: every
  strict normal crossings divisor is a normal crossings divisor.
* `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_top`: the empty divisor is normal
  crossings.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.isRegularLocalRing_stalk`: the
  ambient scheme has regular local rings at every point of a normal crossings divisor.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.isEffectiveCartier`: a normal
  crossings divisor with a finitely generated ideal sheaf is effective Cartier.
* `IsNormalCrossings.comap` and `isNormalCrossings_comap_iff_of_etale_of_support_subset_range`:
  smooth pullback and étale descent.
* `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_of_finite_family_of_etale`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_iff_of_finite_family_of_etale`, and
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_of_forall_exists_etale`: detection by a
  finite family of étale morphisms whose images cover the support, and étale locality for
  quasi-compact support.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.stalkOrder_le_ringKrullDim`: the
  multiplicity at any point is at most the Krull dimension of the local ring.

## References

* A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996),
  2.4.
* [Stacks Project, Tag 0CBN](https://stacks.math.columbia.edu/tag/0CBN).
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- An ideal sheaf `D` on `X` is a *normal crossings divisor* if there is a surjective étale
morphism `f : X' ⟶ X` such that `D.comap f` is a strict normal crossings divisor.

This extends de Jong's single-cover formulation for divisors on Noetherian schemes to arbitrary
ideal sheaves. For effective Cartier divisors on locally Noetherian schemes, a global witness
gives the pointwise witnesses of Stacks Project Tag 0CBN. The Lean criterion
`isNormalCrossings_of_forall_exists_etale` assembles local witnesses on quasi-compact support. -/
def IsNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∃ (X' : Scheme.{u}) (f : X' ⟶ X), Etale f ∧ Surjective f ∧ (D.comap f).IsStrictNormalCrossings

theorem isNormalCrossings_iff {D : X.IdealSheafData} :
    D.IsNormalCrossings ↔
      ∃ (X' : Scheme.{u}) (f : X' ⟶ X),
        Etale f ∧ Surjective f ∧ (D.comap f).IsStrictNormalCrossings :=
  Iff.rfl

/-- **Every strict normal crossings divisor is normal crossings.** -/
theorem IsStrictNormalCrossings.isNormalCrossings {D : X.IdealSheafData}
    (hD : D.IsStrictNormalCrossings) : D.IsNormalCrossings :=
  ⟨X, 𝟙 X, inferInstance, inferInstance, by simpa only [comap_id] using hD⟩

/-- **The empty divisor is normal crossings.** -/
@[simp]
theorem isNormalCrossings_top : (⊤ : X.IdealSheafData).IsNormalCrossings :=
  isStrictNormalCrossings_top.isNormalCrossings

/-- **The ambient scheme is regular along a normal crossings divisor.** -/
theorem IsNormalCrossings.isRegularLocalRing_stalk {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings) {x : X} (hx : x ∈ D.support) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨X', f, _, _, hSNC⟩ := hD
  obtain ⟨x', rfl⟩ := f.surjective x
  have hx' : x' ∈ (D.comap f).support := (support_comap D f).symm ▸ hx
  obtain ⟨C, -, hreg, -⟩ := isStrictNormalCrossings_iff.mp hSNC
  have := hreg x' hx'
  exact f.isRegularLocalRing_stalk_of_flat x'

/-- A normal crossings divisor with a finitely generated ideal sheaf is effective Cartier.
Finite generation is expressed by the local finite presentation of its closed immersion. -/
theorem IsNormalCrossings.isEffectiveCartier {D : X.IdealSheafData}
    [LocallyOfFinitePresentation D.subschemeι]
    (hD : D.IsNormalCrossings) : D.IsEffectiveCartier := by
  obtain ⟨X', f, _, _, hSNC⟩ := hD
  exact .of_comap f hSNC.isEffectiveCartier

/-- **Normal crossings divisors pull back along smooth morphisms.** -/
theorem IsNormalCrossings.comap {D : Y.IdealSheafData} (hD : D.IsNormalCrossings)
    (f : X ⟶ Y) [Smooth f] : (D.comap f).IsNormalCrossings := by
  obtain ⟨Y', g, _, _, hSNC⟩ := hD
  refine ⟨pullback f g, pullback.fst f g, inferInstance, inferInstance, ?_⟩
  rw [← comap_comp, pullback.condition, comap_comp]
  exact hSNC.comap (pullback.snd f g)

section Cover

private theorem isNormalCrossings_of_finite_family_of_etale_of_union_range_eq_univ
    {ι : Type*} [Finite ι] {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)] (hcov : ⋃ i, Set.range (f i) = Set.univ)
    {D : X.IdealSheafData} (hD : ∀ i, (D.comap (f i)).IsNormalCrossings) :
    D.IsNormalCrossings := by
  simp only [isNormalCrossings_iff] at hD
  choose V g hgE hgS hgSNC using hD
  let q : (∐ V) ⟶ X := Sigma.desc fun i ↦ g i ≫ f i
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have hqE : Etale q := IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  have hqS : Surjective q := by
    refine Surjective.sigmaDesc_of_union_range_eq_univ ?_
    have hrange (i : ι) : Set.range (g i ≫ f i) = Set.range (f i) :=
      range_eq_range_of_surjective _ _ (g i) rfl
    simpa only [hrange] using hcov
  refine ⟨∐ V, q, hqE, hqS, isStrictNormalCrossings_sigma V fun i ↦ ?_⟩
  rw [← comap_comp, Sigma.ι_comp_desc, comap_comp]
  exact hgSNC i

/-- Adjoining the complement of the support extends a cover of the support to the scheme. -/
theorem iUnion_range_option_eq_univ {ι : Type*} {V : Option ι → Scheme.{u}}
    (g : ∀ i, V i ⟶ X) {D : X.IdealSheafData}
    (h₀ : Set.range (g none) = (D.support : Set X)ᶜ)
    (hc : (D.support : Set X) ⊆ ⋃ i, Set.range (g (some i))) :
    ⋃ i, Set.range (g i) = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  rw [Set.iUnion_option, h₀, ← Set.compl_union_self (D.support : Set X)]
  exact Set.union_subset_union_right _ hc

/-- A pointwise cover by open images of a compact support has a finite subcover. -/
theorem exists_finset_cover_support {D : X.IdealSheafData} (hcomp : IsCompact (D.support : Set X))
    {U : D.support → Scheme.{u}} (f : ∀ x, U x ⟶ X)
    (hopen : ∀ x, IsOpen (Set.range (f x)))
    (hx : ∀ x : D.support, (x : X) ∈ Set.range (f x)) :
    ∃ s : Finset D.support, (D.support : Set X) ⊆ ⋃ i : s, Set.range (f i.val) := by
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x ↦ Set.range (f x))
    hopen fun x h ↦ Set.mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩
  refine ⟨s, fun x h ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hs h)
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyx⟩
/-- A finite family of étale morphisms whose images cover the support detects normal crossings
divisors. -/
theorem isNormalCrossings_of_finite_family_of_etale {ι : Type*} [Finite ι] {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)] {D : X.IdealSheafData}
    (hcov : (D.support : Set X) ⊆ ⋃ i, Set.range (f i))
    (hD : ∀ i, (D.comap (f i)).IsNormalCrossings) : D.IsNormalCrossings := by
  -- Adjoin the open complement, where the inverse image of the divisor is empty.
  let W : X.Opens := D.support.compl
  let V : Option ι → Scheme.{u} := fun i ↦ i.elim W.toScheme U
  let g : ∀ i, V i ⟶ X
    | none => W.ι
    | some i => f i
  have : ∀ i, Etale (g i) := by
    intro i
    cases i
    · exact (inferInstance : Etale W.ι)
    · exact ‹∀ i, Etale (f i)› _
  refine isNormalCrossings_of_finite_family_of_etale_of_union_range_eq_univ g ?_ ?_
  · exact iUnion_range_option_eq_univ (D := D) g W.range_ι hcov
  · intro i
    cases i with
    | none =>
      have htop : D.comap W.ι = ⊤ :=
        (D.comap_eq_top_iff _).mpr W.ι_preimage_self
      exact htop.symm ▸ isNormalCrossings_top
    | some i => exact hD i

/-- A divisor is normal crossings if and only if each inverse image along a finite family of
étale morphisms whose images cover its support is normal crossings. -/
theorem isNormalCrossings_iff_of_finite_family_of_etale {ι : Type*} [Finite ι]
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    {D : X.IdealSheafData} (hcov : (D.support : Set X) ⊆ ⋃ i, Set.range (f i)) :
    D.IsNormalCrossings ↔ ∀ i, (D.comap (f i)).IsNormalCrossings :=
  ⟨fun h i ↦ h.comap (f i), isNormalCrossings_of_finite_family_of_etale f hcov⟩

/-- Normal crossings descends along an étale morphism whose image contains the support. -/
theorem IsNormalCrossings.of_etale_of_support_subset_range {D : Y.IdealSheafData} (f : X ⟶ Y)
    [Etale f] (hcov : (D.support : Set Y) ⊆ Set.range f)
    (hD : (D.comap f).IsNormalCrossings) : D.IsNormalCrossings :=
  isNormalCrossings_of_finite_family_of_etale (fun _ : Unit ↦ f)
    (fun _ hx ↦ Set.mem_iUnion.mpr ⟨(), hcov hx⟩) (fun _ ↦ hD)

/-- Normal crossings can be checked after pullback along an étale morphism whose image contains
the support. -/
theorem isNormalCrossings_comap_iff_of_etale_of_support_subset_range {D : Y.IdealSheafData}
    (f : X ⟶ Y) [Etale f] (hcov : (D.support : Set Y) ⊆ Set.range f) :
    (D.comap f).IsNormalCrossings ↔ D.IsNormalCrossings :=
  ⟨IsNormalCrossings.of_etale_of_support_subset_range f hcov, fun h ↦ h.comap f⟩

/-- An ideal sheaf with quasi-compact support is normal crossings if it is étale locally normal
crossings around each point of its support. -/
theorem isNormalCrossings_of_forall_exists_etale {D : X.IdealSheafData}
    (hcomp : IsCompact (D.support : Set X))
    (hD : ∀ x : D.support, ∃ (U : Scheme.{u}) (f : U ⟶ X),
      Etale f ∧ (x : X) ∈ Set.range f ∧ (D.comap f).IsNormalCrossings) :
    D.IsNormalCrossings := by
  choose U f hfE hxf hfNC using hD
  obtain ⟨s, hs⟩ := exists_finset_cover_support hcomp f
    (fun x ↦ (f x).isOpenMap.isOpen_range) hxf
  exact isNormalCrossings_of_finite_family_of_etale (ι := s) (fun i ↦ f i.val) hs
    fun i ↦ hfNC i.val

end Cover

section OrderBound

/-- **Multiplicity bound for normal crossings divisors.** At any point `x`, the stalk order of a
normal crossings divisor is at most the Krull dimension of `𝒪_{X,x}`. -/
theorem IsNormalCrossings.stalkOrder_le_ringKrullDim {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings) (x : X) :
    (D.stalkOrder x : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  by_cases hx : x ∈ D.support
  · have : IsRegularLocalRing (X.presheaf.stalk x) := hD.isRegularLocalRing_stalk hx
    obtain ⟨X', f, _, _, hSNC⟩ := hD
    obtain ⟨x', rfl⟩ := f.surjective x
    have hbound := hSNC.stalkOrder_le_ringKrullDim x'
    rw [← f.ringKrullDim_stalk_eq_of_etale x'] at hbound
    exact (WithBot.coe_le_coe.mpr (D.stalkOrder_le_stalkOrder_comap f x')).trans hbound
  · rw [D.stalkOrder_eq_zero_iff x |>.mpr hx]
    exact ringKrullDim_nonneg_of_nontrivial

end OrderBound

end AlgebraicGeometry.Scheme.IdealSheafData
