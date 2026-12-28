/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.SepPlace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.RootsOfUnity.Henselian
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Reduction of roots of unity and of Kummer cocycles along a place

Let `O` be a valuation subring of a field `K` with residue field `k`, let `w` be a separably closed
place over `O` (`ValuationSubring.SepPlace`), and let `n` be invertible in `O`. Reduction along `w`
identifies the `n`-th roots of unity of `Kˢ` with those of `kˢ`, compatibly with the residue map
from the decomposition group to the absolute Galois group of `k`. Under this identification the
Kummer cocycle of a unit `u` of `O`, restricted to the decomposition group, is the Kummer cocycle of
the residue class of `u`, for suitable choices of `n`-th roots.

## Main definitions

* `ValuationSubring.SepPlace.kummerCoeffResidueEquiv`: the reduction isomorphism `μₙ(Kˢ) ≃ μₙ(kˢ)`.

## Main results

* `ValuationSubring.valuation_coe_kummerCoeff`: roots of unity of `Kˢ` have value `1` at every
  valuation subring.
* `ValuationSubring.SepPlace.residueEmbedding_kummerCoeffResidueEquiv`: the characterization of the
  reduction isomorphism by residue classes, and
  `ValuationSubring.SepPlace.residue_kummerCoeffResidueEquiv_symm`, the same for its inverse.
* `ValuationSubring.SepPlace.kummerCoeffResidueEquiv_smul`: reduction is equivariant.
* `ValuationSubring.SepPlace.exists_kummerCoeffResidueEquiv_kummerCocycle`: the Kummer cocycle of a
  unit reduces to the Kummer cocycle of its residue class.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §4.
-/

public section

open IsLocalRing TauCeti TauCeti.ContCohomology

namespace ValuationSubring

variable {K : Type*} [Field K] {O : ValuationSubring K} {n : ℕ}

/-- A root of unity of `Kˢ` has value `1` at every valuation subring. -/
theorem valuation_coe_kummerCoeff [NeZero n] (B : ValuationSubring (SeparableClosure K))
    (ζ : KummerCoeff K n) :
    B.valuation ((ζ.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) = 1 :=
  B.valuation.map_eq_one_of_pow_eq_one (NeZero.ne n) ((mem_rootsOfUnity' n _).1 ζ.toMul.property)

/-- A root of unity of `Kˢ` lies in every valuation subring. -/
theorem coe_kummerCoeff_mem [NeZero n] (B : ValuationSubring (SeparableClosure K))
    (ζ : KummerCoeff K n) :
    ((ζ.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ∈ B :=
  (B.valuation_le_one_iff _).1 (B.valuation_coe_kummerCoeff ζ).le

namespace SepPlace

variable (w : SepPlace O)

variable (hn : IsUnit (n : O))

include hn in
private theorem primitiveRoots_nonempty :
    (primitiveRoots n (SeparableClosure (ResidueField O))).Nonempty := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have : NeZero (n : ResidueField O) := ⟨(isUnit_natCast_residueField hn).ne_zero⟩
  exact (HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ n).imp fun _ h ↦
    (mem_primitiveRoots (NeZero.pos n)).2 h

/-- **Reduction of roots of unity** along a separably closed place: for `n` invertible in `O`, the
isomorphism from the `n`-th roots of unity of `Kˢ` to those of the separable closure of the residue
field of `O`, characterized by `residueEmbedding_kummerCoeffResidueEquiv`. -/
noncomputable def kummerCoeffResidueEquiv :
    KummerCoeff K n ≃+ KummerCoeff (ResidueField O) n :=
  haveI := ValuationRing.isStrictlyHenselianLocalRing w.place (SeparableClosure K)
  haveI : NeZero n := ⟨by rintro rfl; simp at hn⟩
  haveI := (isIntegrallyClosed_iff_isIntegrallyClosedIn (SeparableClosure K)).1
    (inferInstance : IsIntegrallyClosed w.place)
  MulEquiv.toAdditive <|
    ((rootsOfUnityMulEquiv w.place (SeparableClosure K) n).symm.trans
      (rootsOfUnityEquivResidueField (w.isUnit_natCast_place hn))).trans
      (rootsOfUnityEquivOfPrimitiveRoots w.residueEmbedding.injective
        (primitiveRoots_nonempty hn)).symm

/-- The reduction of a root of unity `ζ` of `Kˢ` is the root of unity whose image under the residue
embedding is the residue class of `ζ`. -/
theorem residueEmbedding_kummerCoeffResidueEquiv (ζ : KummerCoeff K n)
    (hζ : ((ζ.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ∈ w.place) :
    w.residueEmbedding ((w.kummerCoeffResidueEquiv hn ζ).toMul :
      (SeparableClosure (ResidueField O))ˣ) = residue w.place ⟨_, hζ⟩ := by
  have := ValuationRing.isStrictlyHenselianLocalRing w.place (SeparableClosure K)
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn (SeparableClosure K)).1
    (inferInstance : IsIntegrallyClosed w.place)
  -- `kummerCoeffResidueEquiv` is by definition a composite of three isomorphisms: the lift to the
  -- valuation subring, the reduction there, and the inverse of the residue embedding
  refine (rootsOfUnityEquivOfPrimitiveRoots_symm_apply w.residueEmbedding.injective
    (primitiveRoots_nonempty hn) _).trans ?_
  refine (coe_rootsOfUnityEquivResidueField _ _).trans (congrArg _ (Subtype.ext ?_))
  exact algebraMap_rootsOfUnityMulEquiv_symm_apply w.place (SeparableClosure K) n ζ.toMul

/-- The residue class of the root of unity of `Kˢ` with reduction `ζ` is the image of `ζ` under the
residue embedding. -/
theorem residue_kummerCoeffResidueEquiv_symm (ζ : KummerCoeff (ResidueField O) n)
    (hζ : ((((w.kummerCoeffResidueEquiv hn).symm ζ).toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K) ∈ w.place) :
    residue w.place ⟨_, hζ⟩ =
      w.residueEmbedding (ζ.toMul : (SeparableClosure (ResidueField O))ˣ) := by
  rw [← residueEmbedding_kummerCoeffResidueEquiv w hn _ hζ, AddEquiv.apply_symm_apply]

/-- **Reduction of roots of unity is equivariant** along the residue map of Galois groups. -/
@[simp]
theorem kummerCoeffResidueEquiv_smul (d : w.place.decompositionSubgroup K) (ζ : KummerCoeff K n) :
    w.kummerCoeffResidueEquiv hn (d • ζ) =
      w.galoisResidueHom d • w.kummerCoeffResidueEquiv hn ζ := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  refine Additive.toMul.injective (Subtype.ext (Units.ext (w.residueEmbedding.injective ?_)))
  rw [residueEmbedding_kummerCoeffResidueEquiv w hn _ (w.place.coe_kummerCoeff_mem _)]
  refine Eq.trans ?_ (w.residueEmbedding_galoisResidueHom d _).symm
  rw [residueEmbedding_kummerCoeffResidueEquiv w hn _ (w.place.coe_kummerCoeff_mem _),
    ← ResidueField.residue_smul]
  -- the actions on `μₙ`, on units and on the valuation subring are all defined by the action on
  -- `Kˢ`, so both sides are the residue class of the root of unity `d • ζ` by definition
  rfl

/-- **The Kummer cocycle of a unit reduces to the Kummer cocycle of its residue.** For a unit `u` of
`O` and an `n`-th root `α` of its residue class in the separable closure of the residue field, there
is an `n`-th root `β` of `u` in `Kˢ` such that the reduction of `d β / β` is `δ α / α`, for every
`d` in the decomposition group with image `δ` in the Galois group of the residue field. -/
theorem exists_kummerCoeffResidueEquiv_kummerCocycle (u : O.unitGroup)
    {α : (SeparableClosure (ResidueField O))ˣ}
    (hα : α ^ n = Units.map (algebraMap (ResidueField O) _).toMonoidHom
      (O.unitGroupToResidueFieldUnits u)) :
    ∃ (β : (SeparableClosure K)ˣ)
      (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom (u : Kˣ)),
      ∀ d : w.place.decompositionSubgroup K,
        w.kummerCoeffResidueEquiv hn (kummerCocycle hβ d) =
          kummerCocycle hα (w.galoisResidueHom d) := by
  have := ValuationRing.isStrictlyHenselianLocalRing w.place (SeparableClosure K)
  -- the root `β` is a Hensel lift of the image of `α` in the residue field of the place
  obtain ⟨x₀, hx₀⟩ := residue_surjective (w.residueEmbedding α)
  have hx₀u : IsUnit x₀ := by
    rw [← residue_ne_zero_iff_isUnit, hx₀]
    simp
  let u' : O := O.unitGroupMulEquiv u
  obtain ⟨x, hx, hxr⟩ := HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
    (w.isUnit_natCast_place hn) hx₀u
    (u := ⟨algebraMap K _ u', mem_comap.1 (w.comap_place.ge u'.property)⟩) (by
      rw [hx₀, ← w.residueEmbedding_algebraMap_residue, ← map_pow, ← Units.val_pow_eq_pow_val, hα,
        Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        coe_unitGroupToResidueFieldUnits_apply]
      -- `residue O` is by definition the quotient map
      rfl)
  have hxα : residue w.place x = w.residueEmbedding α := hxr.trans hx₀
  have hx0 : (x : SeparableClosure K) ≠ 0 := fun h ↦
    α.ne_zero (w.residueEmbedding.injective (by
      rw [← hxα, (Subtype.ext h : x = 0), map_zero, map_zero]))
  obtain ⟨β, hβx⟩ : ∃ β : (SeparableClosure K)ˣ, (β : SeparableClosure K) = x :=
    ⟨Units.mk0 x hx0, rfl⟩
  have hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom (u : Kˣ) :=
    Units.ext (by
      rw [Units.val_pow_eq_pow_val, hβx, ← SubmonoidClass.coe_pow, hx, Units.coe_map,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← coe_unitGroupMulEquiv_apply])
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  refine ⟨β, hβ, fun d ↦ Additive.toMul.injective (Subtype.ext (Units.ext
    (mul_right_cancel₀ α.ne_zero (w.residueEmbedding.injective ?_))))⟩
  -- both sides are the residue class of `d β`
  rw [coe_toMul_kummerCocycle_mul, residueEmbedding_galoisResidueHom, map_mul,
    residueEmbedding_kummerCoeffResidueEquiv w hn _ (w.place.coe_kummerCoeff_mem _), ← hxα,
    ← map_mul, ← ResidueField.residue_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [MulMemClass.coe_mul, coe_decompositionSubgroup_smul, ← hβx]
  exact coe_toMul_kummerCocycle_mul hβ d

end SepPlace

end ValuationSubring
