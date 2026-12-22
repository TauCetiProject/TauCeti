/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The abelianized absolute Galois group of a local field in coordinates

Let `K` be a nonarchimedean local field and `ϖ` a uniformizer of `K`. Local reciprocity writes
the abelianized absolute Galois group `G_K^ab` in the coordinates `𝒪[K]ˣ × ℤ̂`: the map

`artinCoordinateHom K ϖ : 𝒪[K]ˣ × ℤ̂ →ₜ* G_K^ab`, `(u, a) ↦ Art_K(u) · Art_K(ϖ) ^ a`,

where `Art_K(ϖ) ^ a` is the value at `a` of the continuous homomorphism `TauCeti.zHat.lift`
sending the generator of `ℤ̂` to `Art_K(ϖ)`. On `𝒪[K]ˣ × ℤ` it is the Artin map read through the
splitting `Kˣ = 𝒪[K]ˣ × ϖ ^ ℤ` (`artinCoordinateHom_apply_ofInt`).

* It is a continuous homomorphism for every nonarchimedean local field.
* Its second coordinate is recovered by the unramified coordinate
  (`unramifiedCoordinate_artinCoordinateHom`): the Artin symbol of a uniformizer is a Frobenius.
* It is surjective (`surjective_artinCoordinateHom`): its image is compact, hence closed, and it
  contains the dense image of the Artin map, since `x = (x ϖ ^ (-v_K(x))) · ϖ ^ v_K(x)`.
* In characteristic zero, in particular for a finite extension of `ℚ_p`, it is injective
  (`injective_artinCoordinateHom`): the unramified coordinate kills the `ℤ̂`-component of an
  element of the kernel, and the injectivity of the Artin map (`injective_artinMap`) its unit
  component. Being a continuous bijection from a compact space to a Hausdorff one, it is then an
  isomorphism of topological groups `artinCoordinateEquiv K hϖ : 𝒪[K]ˣ × ℤ̂ ≃ₜ* G_K^ab`, whose
  inverse has the unramified coordinate as second component
  (`artinCoordinateEquiv_symm_apply_snd`).

This is the isomorphism `(Kˣ)^ ≃ₜ* G_K^ab` of `profiniteCompletionArtinEquiv` read in the
coordinates `Kˣ = 𝒪[K]ˣ × ϖ ^ ℤ`, in which the profinite completion of `ℤ` is `ℤ̂` and `𝒪[K]ˣ`
is already profinite. It is the form in which the conjugation action and the transfer maps on
`G_L^ab` are computed in the proof that the `m`-step solvable quotients of `G_K` have trivial
centre for `m ≥ 2`.

## References

* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VI, §2.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, Appendix A.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The Artin coordinates of `G_K^ab`** attached to `ϖ : Kˣ`: the continuous homomorphism
`𝒪[K]ˣ × ℤ̂ →ₜ* G_K^ab`, `(u, a) ↦ Art_K(u) · Art_K(ϖ) ^ a`, where `a ↦ Art_K(ϖ) ^ a` is the
continuous homomorphism `ℤ̂ → G_K^ab` sending the generator to `Art_K(ϖ)`. When `ϖ` is a
uniformizer it is surjective (`surjective_artinCoordinateHom`), and in characteristic zero an
isomorphism of topological groups (`artinCoordinateEquiv`). -/
def artinCoordinateHom (ϖ : Kˣ) :
    𝒪[K]ˣ × zHat.{0} →ₜ* Field.absoluteGaloisGroupAbelianization K :=
  ContinuousMonoidHom.coprod
    ⟨(artinMap K).comp (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)),
      (continuous_artinMap K).comp (Continuous.units_map _ continuous_subtypeVal)⟩
    (zHat.lift (artinMap K ϖ))

variable {K}

/-- The Artin coordinates send `(u, a)` to `Art_K(u) · Art_K(ϖ) ^ a`. -/
@[simp]
theorem artinCoordinateHom_apply (ϖ : Kˣ) (p : 𝒪[K]ˣ × zHat.{0}) :
    artinCoordinateHom K ϖ p =
      artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) p.1) *
        zHat.lift (artinMap K ϖ) p.2 :=
  (rfl)

/-- On `𝒪[K]ˣ × ℤ` the Artin coordinates are the Artin map read through the splitting
`Kˣ = 𝒪[K]ˣ × ϖ ^ ℤ`: the image of `(u, n)` is `Art_K(u ϖ ^ n)`. -/
theorem artinCoordinateHom_apply_ofInt (ϖ : Kˣ) (u : 𝒪[K]ˣ) (n : Multiplicative ℤ) :
    artinCoordinateHom K ϖ (u, zHat.ofInt n) =
      artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u * ϖ ^ n.toAdd) := by
  rw [artinCoordinateHom_apply, zHat.lift_ofInt, map_mul, map_zpow]

/-- **The unramified coordinate reads off the `ℤ̂`-component.** For a uniformizer `ϖ`, the
unramified coordinate of the image of `(u, a)` under the Artin coordinates is `a`: units have
trivial unramified coordinate, and `Art_K(ϖ)` has the generator of `ℤ̂` as coordinate. -/
theorem unramifiedCoordinate_artinCoordinateHom {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    (p : 𝒪[K]ˣ × zHat.{0}) :
    unramifiedCoordinate K (artinCoordinateHom K ϖ p) = p.2 := by
  rw [artinCoordinateHom_apply, map_mul, zHat.map_lift, unramifiedCoordinate_artinMap,
    unramifiedCoordinate_artinMap, normalizedValuation_integerUnits, map_one, one_mul,
    (isUniformizer_def ϖ).1 hϖ, zHat.ofInt_ofAdd, zpow_one, zHat.lift_gen_apply]

/-- **The Artin coordinates are surjective** for a uniformizer `ϖ`, over every nonarchimedean
local field: the image is compact, hence closed, and contains the dense image of the Artin map,
since every `x : Kˣ` is `(x ϖ ^ (-v_K(x))) · ϖ ^ v_K(x)` with `x ϖ ^ (-v_K(x)) ∈ 𝒪[K]ˣ`. -/
theorem surjective_artinCoordinateHom {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    Function.Surjective (artinCoordinateHom K ϖ) := by
  have hϖ' := (isUniformizer_def ϖ).1 hϖ
  rw [← Set.range_eq_univ, ← (isCompact_range (map_continuous (artinCoordinateHom K ϖ))).isClosed
    |>.closure_eq]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← (denseRange_artinMap K).closure_range]
  refine closure_mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(unitFiltrationToIntegerUnits 0 ⟨_, mul_zpow_neg_mem_unitFiltration_zero hϖ' x⟩,
    zHat.ofInt (normalizedValuation K x)), ?_⟩
  rw [artinCoordinateHom_apply_ofInt, unitsMap_subtype_unitFiltrationToIntegerUnits]
  simp

/-- **The Artin coordinates are injective** for a uniformizer `ϖ` in characteristic zero, in
particular for a finite extension of `ℚ_p`: the unramified coordinate kills the `ℤ̂`-component of
an element of the kernel (`unramifiedCoordinate_artinCoordinateHom`), and then the unit component
has trivial Artin symbol, so is trivial (`injective_artinMap`). -/
theorem injective_artinCoordinateHom [CharZero K] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    Function.Injective (artinCoordinateHom K ϖ) := by
  refine (injective_iff_map_eq_one _).2 fun p hp ↦ ?_
  have h2 : p.2 = 1 := by
    simpa only [unramifiedCoordinate_artinCoordinateHom hϖ, map_one] using
      congrArg (unramifiedCoordinate K) hp
  rw [artinCoordinateHom_apply, h2, map_one, mul_one, ← map_one (artinMap K)] at hp
  have h1 : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) p.1 = 1 := injective_artinMap K hp
  exact Prod.ext (Units.map_injective Subtype.val_injective (h1.trans (map_one _).symm)) h2

variable (K) in
/-- **`G_K^ab` in coordinates.** For a uniformizer `ϖ` of a nonarchimedean local field `K` of
characteristic zero, in particular of a finite extension of `ℚ_p`, the Artin coordinates
`(u, a) ↦ Art_K(u) · Art_K(ϖ) ^ a` are an isomorphism of topological groups
`𝒪[K]ˣ × ℤ̂ ≃ₜ* G_K^ab` (`coe_artinCoordinateEquiv`): a continuous bijection from a compact group
to a Hausdorff one. -/
def artinCoordinateEquiv [CharZero K] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    𝒪[K]ˣ × zHat.{0} ≃ₜ* Field.absoluteGaloisGroupAbelianization K :=
  ContinuousMulEquiv.ofBijectiveOfCompact (artinCoordinateHom K ϖ)
    (artinCoordinateHom K ϖ).continuous
    ⟨injective_artinCoordinateHom hϖ, surjective_artinCoordinateHom hϖ⟩

/-- The isomorphism `𝒪[K]ˣ × ℤ̂ ≃ₜ* G_K^ab` is the map `artinCoordinateHom K ϖ`. -/
@[simp]
theorem coe_artinCoordinateEquiv [CharZero K] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    ⇑(artinCoordinateEquiv K hϖ) = artinCoordinateHom K ϖ :=
  ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _

/-- The `ℤ̂`-coordinate of an element of `G_K^ab` is its unramified coordinate. -/
@[simp]
theorem artinCoordinateEquiv_symm_apply_snd [CharZero K] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    (x : Field.absoluteGaloisGroupAbelianization K) :
    ((artinCoordinateEquiv K hϖ).symm x).2 = unramifiedCoordinate K x := by
  conv_rhs => rw [← (artinCoordinateEquiv K hϖ).apply_symm_apply x]
  rw [coe_artinCoordinateEquiv, unramifiedCoordinate_artinCoordinateHom hϖ]

end TauCeti.ClassFieldTheory
