/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# Normal crossings divisors

An ideal sheaf `D` on a scheme `X` is a *normal crossings divisor* (`IsNormalCrossings`) if it
becomes a strict normal crossings divisor (`IsStrictNormalCrossings`) after base change along some
surjective étale morphism `f : X' ⟶ X`. Unlike strict normal crossings, components of `D` may cross
themselves: a nodal curve on a smooth surface is normal crossings, even when irreducible.

This is a global single-cover formulation applied to arbitrary ideal sheaves (without assuming `X`
is locally Noetherian or `D` is effective Cartier upfront; on locally Noetherian schemes the
effective Cartier property is derived in `IsNormalCrossings.isEffectiveCartier`). Because
`SNCData` has finitely many components, it implies the étale-local, per-point definitions in
de Jong (1996, 2.4) and Stacks Project Tag 0CBN, and agrees with the étale-local condition on
quasi-compact schemes (`isNormalCrossings_of_forall_exists_etale`).

Because strict normal crossings divisors pull back along smooth morphisms, normal crossings
divisors pull back along smooth morphisms and satisfy étale descent
(`IsNormalCrossings.comap`, `IsNormalCrossings.of_etale_of_surjective`). Along a normal crossings
divisor, the local rings of `X` are regular, so on a locally Noetherian scheme `D` is an effective
Cartier divisor, and at every point `x` the stalk order `D.stalkOrder x` is bounded above by the
local Krull dimension `dim 𝒪_{X,x}` (`IsNormalCrossings.stalkOrder_le_ringKrullDim`).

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
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.isEffectiveCartier`: on a locally
  Noetherian scheme, a normal crossings divisor is an effective Cartier divisor.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.comap` and
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_iff_of_etale_of_surjective`: smooth
  pullback and étale descent.
* `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_of_finite_family_of_etale`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_iff_of_finite_family_of_etale`, and
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_of_forall_exists_etale`: detection by a
  finite covering family of étale morphisms (a finite jointly surjective family of étale morphisms)
  and étale locality on quasi-compact schemes.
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

This global single-cover formulation applies to arbitrary ideal sheaves; it implies the étale-local
definition of de Jong (1996, 2.4) and Stacks Project Tag 0CBN, and agrees with it on quasi-compact
schemes (see `isNormalCrossings_of_forall_exists_etale`). -/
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

/-- **On a locally Noetherian scheme, a normal crossings divisor is an effective Cartier
divisor.** -/
theorem IsNormalCrossings.isEffectiveCartier [IsLocallyNoetherian X] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings) : D.IsEffectiveCartier := by
  obtain ⟨X', f, _, _, hSNC⟩ := hD
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact IsEffectiveCartier.of_comap f hSNC.isEffectiveCartier

/-- **Normal crossings divisors pull back along smooth morphisms.** -/
theorem IsNormalCrossings.comap {D : Y.IdealSheafData} (hD : D.IsNormalCrossings)
    (f : X ⟶ Y) [Smooth f] : (D.comap f).IsNormalCrossings := by
  obtain ⟨Y', g, _, _, hSNC⟩ := hD
  refine ⟨pullback f g, pullback.fst f g, inferInstance, inferInstance, ?_⟩
  rw [← comap_comp, pullback.condition, comap_comp]
  exact hSNC.comap (pullback.snd f g)

/-- **Étale descent for normal crossings divisors.** If the inverse image of `D` along a
surjective étale morphism is normal crossings, then `D` is normal crossings. -/
theorem IsNormalCrossings.of_etale_of_surjective {D : Y.IdealSheafData} (f : X ⟶ Y)
    [Etale f] [Surjective f] (hD : (D.comap f).IsNormalCrossings) : D.IsNormalCrossings := by
  obtain ⟨X', g, _, _, hSNC⟩ := hD
  exact ⟨X', g ≫ f, inferInstance, inferInstance, (comap_comp D g f).symm ▸ hSNC⟩

/-- **Étale invariance of normal crossings divisors.** Along a surjective étale morphism, `D` is
normal crossings if and only if its inverse image is normal crossings. -/
theorem isNormalCrossings_iff_of_etale_of_surjective {D : Y.IdealSheafData} (f : X ⟶ Y)
    [Etale f] [Surjective f] : (D.comap f).IsNormalCrossings ↔ D.IsNormalCrossings :=
  ⟨IsNormalCrossings.of_etale_of_surjective f, fun h ↦ h.comap f⟩

section Cover

/-- **A finite covering family of étale morphisms detects normal crossings divisors.** If a finite
jointly surjective family of étale morphisms pulls `D` back to normal crossings divisors, then `D`
is normal crossings. -/
theorem isNormalCrossings_of_finite_family_of_etale {ι : Type*} [Finite ι] {U : ι → Scheme.{u}}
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
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ i, Set.range (f i) := hcov.symm ▸ Set.mem_univ x
    obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v, rfl⟩ := (g i).surjective u
    exact ⟨i, v, rfl⟩
  refine ⟨∐ V, q, hqE, hqS, isStrictNormalCrossings_sigma V fun i ↦ ?_⟩
  rw [← comap_comp, Sigma.ι_comp_desc, comap_comp]
  exact hgSNC i

/-- **A finite covering family of étale morphisms characterizes normal crossings divisors.** Along a
finite jointly surjective family of étale morphisms, `D` is normal crossings if and only if each
inverse image is normal crossings. -/
theorem isNormalCrossings_iff_of_finite_family_of_etale {ι : Type*} [Finite ι]
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    (hcov : ⋃ i, Set.range (f i) = Set.univ) {D : X.IdealSheafData} :
    D.IsNormalCrossings ↔ ∀ i, (D.comap (f i)).IsNormalCrossings :=
  ⟨fun h i ↦ h.comap (f i), isNormalCrossings_of_finite_family_of_etale f hcov⟩

/-- **Étale locality on quasi-compact schemes.** On a quasi-compact scheme, an ideal sheaf that is
étale locally normal crossings around every point is a normal crossings divisor. -/
theorem isNormalCrossings_of_forall_exists_etale [CompactSpace X] {D : X.IdealSheafData}
    (hD : ∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X),
      Etale f ∧ x ∈ Set.range f ∧ (D.comap f).IsNormalCrossings) :
    D.IsNormalCrossings := by
  choose U f hfE hxf hfNC using hD
  have hopen : ∀ x : X, IsOpen (Set.range (f x)) := fun x ↦
    (f x).isOpenMap.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (f x)) hopen
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxf x⟩
  refine isNormalCrossings_of_finite_family_of_etale (ι := s) (fun i ↦ f i.val) ?_
    fun i ↦ hfNC i.val
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hyx⟩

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
