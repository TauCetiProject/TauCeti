/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

/-!
# Coordinates on the abelianized absolute Galois group of a local field

Let `K` be a nonarchimedean local field and `ϖ ∈ Kˣ`. Local reciprocity and the universal
property of the profinite integers give a continuous homomorphism

`𝒪_K^× × ℤ̂ → G_K^ab`, `(u, a) ↦ Art_K(u) · Art_K(ϖ)^a`,

`TauCeti.ClassFieldTheory.artinCoordinateHom`. Its unramified coordinate is `a ^ v_K(ϖ)`, so it
reads off the second component when `ϖ` is a uniformizer. In that case the map is surjective:
its image is compact, hence closed, and contains the dense image of `Kˣ = 𝒪_K^× · ϖ^ℤ`. In
characteristic zero, where the Artin map is injective, it is injective as soon as `ϖ` is not a
unit. For a uniformizer it is therefore an isomorphism of topological groups
`TauCeti.ClassFieldTheory.artinCoordinateEquiv`: the profinite completion `(Kˣ)^ ≅ G_K^ab` of
local class field theory, read in the coordinates `Kˣ = 𝒪_K^× × ϖ^ℤ`. The second coordinate of
its inverse is the unramified coordinate, and the first one is the unit whose Artin symbol is
what remains after dividing by the matching power of `Art_K(ϖ)`.

Combined with the Teichmüller splitting `𝒪_K^× ≅ μ_{q-1} × U_K^(1)`, these coordinates give the
description `G_K^ab ≅ μ_{q-1} × U_K^(1) × ℤ̂` on which the comparison of numerical invariants of
`K` with those of the abstract group `G_K^ab` rests.

## Main definitions

* `TauCeti.ClassFieldTheory.artinCoordinateHom`: the continuous homomorphism
  `𝒪_K^× × ℤ̂ → G_K^ab` attached to `ϖ ∈ Kˣ`.
* `TauCeti.ClassFieldTheory.artinCoordinateEquiv`: for a uniformizer, in characteristic zero,
  the resulting isomorphism of topological groups.

## Main results

* `TauCeti.ClassFieldTheory.unramifiedCoordinate_artinCoordinateHom`: the unramified coordinate
  of `Art_K(u) · Art_K(ϖ)^a` is `a ^ v_K(ϖ)`.
* `TauCeti.ClassFieldTheory.artinCoordinateHom_surjective`: surjectivity for a uniformizer.
* `TauCeti.ClassFieldTheory.artinCoordinateHom_injective`: injectivity in characteristic zero
  for `ϖ` of nonzero valuation.

## References

* S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Proposition 1.2 (the structure of `G_K^ab`).
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  Proposition 3.1 (the structure of `G_K^ab`).
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The **Artin coordinates** `𝒪_K^× × ℤ̂ → G_K^ab`, `(u, a) ↦ Art_K(u) · Art_K(ϖ)^a`, attached
to `ϖ ∈ Kˣ`. For a uniformizer this is an isomorphism in characteristic zero
(`TauCeti.ClassFieldTheory.artinCoordinateEquiv`). -/
def artinCoordinateHom (ϖ : Kˣ) :
    𝒪[K]ˣ × zHat.{0} →ₜ* Field.absoluteGaloisGroupAbelianization K :=
  ContinuousMonoidHom.coprod
    ⟨(artinMap K).comp (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)),
      (continuous_artinMap K).comp (Units.continuous_map continuous_subtypeVal)⟩
    (zHat.lift (artinMap K ϖ))

variable {K}

/-- The defining formula of the Artin coordinates. -/
@[simp]
theorem artinCoordinateHom_apply (ϖ : Kˣ) (x : 𝒪[K]ˣ × zHat.{0}) :
    artinCoordinateHom K ϖ x =
      artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) x.1) *
        zHat.lift (artinMap K ϖ) x.2 :=
  (rfl)

/-- The unramified coordinate of `Art_K(u) · Art_K(ϖ)^a` is `a ^ v_K(ϖ)`. -/
theorem unramifiedCoordinate_artinCoordinateHom (ϖ : Kˣ) (x : 𝒪[K]ˣ × zHat.{0}) :
    unramifiedCoordinate K (artinCoordinateHom K ϖ x) = x.2 ^ (normalizedValuation K ϖ).toAdd := by
  rw [artinCoordinateHom_apply, map_mul, unramifiedCoordinate_artinMap,
    normalizedValuation_integerUnits, map_one, one_mul, zHat.map_lift,
    unramifiedCoordinate_artinMap, ← ofAdd_toAdd (normalizedValuation K ϖ), zHat.ofInt_ofAdd,
    zHat.lift_gen_zpow_apply, toAdd_ofAdd]

/-- For a uniformizer, the unramified coordinate of `Art_K(u) · Art_K(ϖ)^a` is `a`. -/
theorem unramifiedCoordinate_artinCoordinateHom_of_isUniformizer {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) (x : 𝒪[K]ˣ × zHat.{0}) :
    unramifiedCoordinate K (artinCoordinateHom K ϖ x) = x.2 := by
  rw [unramifiedCoordinate_artinCoordinateHom, (isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd, zpow_one]

/-- The Artin coordinates attached to a uniformizer are surjective: every element of `G_K^ab` is
`Art_K(u) · Art_K(ϖ)^a` for some unit `u` of `𝒪_K` and some `a ∈ ℤ̂`. -/
theorem artinCoordinateHom_surjective {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    Function.Surjective (artinCoordinateHom K ϖ) := by
  have hc : IsClosed (Set.range (artinCoordinateHom K ϖ)) :=
    (isCompact_range (artinCoordinateHom K ϖ).continuous).isClosed
  have hr : Set.range (artinMap K) ⊆ Set.range (artinCoordinateHom K ϖ) := by
    rintro _ ⟨x, rfl⟩
    -- Write `x = u · ϖ ^ v_K(x)` with `u = x ϖ ^ (-v_K(x))` a unit of `𝒪[K]`.
    obtain ⟨u, -, hu⟩ := mem_unitFiltration_iff_exists.mp
      (mul_zpow_neg_mem_unitFiltration_zero ((isUniformizer_def ϖ).1 hϖ) x)
    refine ⟨(u, zHat.ofInt (normalizedValuation K x)), ?_⟩
    have hx : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u *
        ϖ ^ (normalizedValuation K x).toAdd = x := by
      rw [show Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u =
          x * ϖ ^ (-(normalizedValuation K x).toAdd) from Units.ext hu,
        mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [artinCoordinateHom_apply, ← ofAdd_toAdd (normalizedValuation K x), zHat.ofInt_ofAdd,
      map_zpow, zHat.lift_gen, ← map_zpow, ← map_mul]
    exact congrArg (artinMap K) hx
  rw [← Set.range_eq_univ, ← hc.closure_eq]
  exact Set.eq_univ_of_univ_subset ((denseRange_artinMap K).closure_range ▸ closure_mono hr)

/-- In characteristic zero the Artin coordinates attached to any `ϖ` of nonzero valuation are
injective. -/
theorem artinCoordinateHom_injective [CharZero K] {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ ≠ 1) :
    Function.Injective (artinCoordinateHom K ϖ) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨u, a⟩ h
  have ha : a = 1 := by
    have h' := congrArg (unramifiedCoordinate K) h
    rw [unramifiedCoordinate_artinCoordinateHom, map_one] at h'
    exact (IsMulTorsionFree.zpow_eq_one_iff_left (by simpa [← toAdd_eq_zero] using hϖ)).mp h'
  subst ha
  rw [artinCoordinateHom_apply, map_one, mul_one, ← map_one (artinMap K)] at h
  have hu := injective_artinMap K h
  refine Prod.ext ?_ rfl
  exact Units.map_injective (f := (Subring.subtype 𝒪[K] : 𝒪[K] →* K)) Subtype.val_injective
    (hu.trans (map_one _).symm)

/-- The Artin coordinates attached to a uniformizer, in characteristic zero, as an isomorphism
of topological groups `𝒪_K^× × ℤ̂ ≃ₜ* G_K^ab`, `(u, a) ↦ Art_K(u) · Art_K(ϖ)^a`. -/
def artinCoordinateEquiv [CharZero K] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    𝒪[K]ˣ × zHat.{0} ≃ₜ* Field.absoluteGaloisGroupAbelianization K :=
  ContinuousMulEquiv.ofBijectiveOfCompact (artinCoordinateHom K ϖ)
    (artinCoordinateHom K ϖ).continuous
    ⟨artinCoordinateHom_injective (by simp [(isUniformizer_def ϖ).1 hϖ]),
      artinCoordinateHom_surjective hϖ⟩

/-- The isomorphism `artinCoordinateEquiv` is the map `artinCoordinateHom`. -/
@[simp]
theorem coe_artinCoordinateEquiv [CharZero K] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    ⇑(artinCoordinateEquiv hϖ) = artinCoordinateHom K ϖ :=
  ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _

/-- The `ℤ̂`-coordinate of an element of `G_K^ab` is its unramified coordinate. -/
@[simp]
theorem artinCoordinateEquiv_symm_apply_snd [CharZero K] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    (g : Field.absoluteGaloisGroupAbelianization K) :
    ((artinCoordinateEquiv hϖ).symm g).2 = unramifiedCoordinate K g := by
  obtain ⟨y, rfl⟩ := (artinCoordinateEquiv hϖ).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply, coe_artinCoordinateEquiv,
    unramifiedCoordinate_artinCoordinateHom_of_isUniformizer hϖ]

/-- The unit coordinate of `g ∈ G_K^ab` is the unit whose Artin symbol is `g` divided by
`Art_K(ϖ)` raised to the unramified coordinate of `g`. -/
theorem artinMap_unitsMap_artinCoordinateEquiv_symm_apply_fst [CharZero K] {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) (g : Field.absoluteGaloisGroupAbelianization K) :
    artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)
      ((artinCoordinateEquiv hϖ).symm g).1) =
        g * (zHat.lift (artinMap K ϖ) (unramifiedCoordinate K g))⁻¹ := by
  obtain ⟨y, rfl⟩ := (artinCoordinateEquiv hϖ).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply, coe_artinCoordinateEquiv,
    unramifiedCoordinate_artinCoordinateHom_of_isUniformizer hϖ, artinCoordinateHom_apply,
    mul_inv_cancel_right]

end TauCeti.ClassFieldTheory
