/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Transfer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Relative.Basic
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.RingTheory.Invariant.Units

/-!
# The relative local Weil group and the local Artin map

Let `L/K` be a finite Galois extension of a nonarchimedean local field, with relative Weil extension

`1 → Lˣ → W_{L/K} → Gal(L/K) → 1`.

The transfer `W_{L/K} → Lˣ` takes values in the units of `L` fixed by `Gal(L/K)`, which are the
units of `K`. This file defines the resulting homomorphism `W_{L/K} → Kˣ`. It is surjective, on `Lˣ`
it is the norm, and it recovers the local Artin map: the Artin symbol in `Gal(L/K)^ab` of the image
of `w` in `Kˣ` is the class of the image of `w` in `Gal(L/K)`. For number fields the corresponding
homomorphism is `TauCeti.ClassFieldTheory.relativeGlobalWeilToIdeleClass`, and the proofs are the
same.

**Normalization.** The local Artin map of this library is arithmetic: for an unramified extension it
sends a uniformizer to the arithmetic Frobenius. So an element of `W_{L/K}` whose image in `Kˣ` is a
uniformizer lies over the arithmetic Frobenius if `L/K` is unramified.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeLocalWeilToUnits K L`: the homomorphism `W_{L/K} → Kˣ` given by
  the transfer.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `unitsMap_algebraMap_relativeLocalWeilToUnits`: in `Lˣ`, the image of `w` in `Kˣ` is the transfer
  of `w`.
* `relativeLocalWeilToUnits_inl`: on `Lˣ` the homomorphism is the norm.
* `localArtinMap_relativeLocalWeilToUnits`: compatibility with the local Artin map.
* `relativeLocalWeilToUnits_surjective`: the homomorphism is surjective.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open GroupExtension TauCeti.GroupExtension

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-! ### The homomorphism to `Kˣ` -/

private theorem exists_unitsMap_eq_transfer (w : RelativeLocalWeilGroup K L) :
    ∃ x : Kˣ, Units.map (algebraMap K L : K →* L) x =
      (relativeLocalWeilExtension K L).transfer w :=
  Algebra.IsInvariant.exists_unitsMap_eq (G := Gal(L/K)) fun g ↦
    congrArg Units.val ((inducesAction_relativeLocalWeilExtension K L).smul_transfer g w)

/-- **The homomorphism `W_{L/K} → Kˣ`** from the relative local Weil group. Its value at `w` is the
unit of `K` whose image in `L` is the transfer of `w`
(`unitsMap_algebraMap_relativeLocalWeilToUnits`). -/
def relativeLocalWeilToUnits : RelativeLocalWeilGroup K L →* Kˣ :=
  MonoidHom.codLift (relativeLocalWeilExtension K L).transfer
    (Units.map (algebraMap K L : K →* L)) (Units.map_injective (algebraMap K L).injective)
    (exists_unitsMap_eq_transfer K L)

variable {K L}

/-- In `Lˣ`, the image of `w ∈ W_{L/K}` in `Kˣ` is the transfer of `w`. -/
@[simp]
theorem unitsMap_algebraMap_relativeLocalWeilToUnits (w : RelativeLocalWeilGroup K L) :
    Units.map (algebraMap K L : K →* L) (relativeLocalWeilToUnits K L w) =
      (relativeLocalWeilExtension K L).transfer w :=
  -- The homomorphism is by definition the lift of the transfer through `Kˣ → Lˣ`.
  MonoidHom.comp_codLift_apply _ _ _ _ w

/-- On `Lˣ`, the homomorphism `W_{L/K} → Kˣ` is the norm. -/
@[simp]
theorem relativeLocalWeilToUnits_inl (b : Lˣ) :
    relativeLocalWeilToUnits K L ((relativeLocalWeilExtension K L).inl b) =
      Algebra.normUnits K b := by
  refine Units.map_injective (f := (algebraMap K L : K →* L)) (algebraMap K L).injective ?_
  rw [unitsMap_algebraMap_relativeLocalWeilToUnits,
    (inducesAction_relativeLocalWeilExtension K L).transfer_inl]
  refine Units.ext ?_
  simp [Algebra.norm_eq_prod_automorphisms]

/-! ### Compatibility with the local Artin map -/

/-- The Artin compatibility on the values of the normalization of a section, by the cocycle
formula. -/
private theorem localArtinMap_relativeLocalWeilToUnits_section
    (ι : L →ₐ[K] SeparableClosure K) (τ : (relativeLocalWeilExtension K L).Section)
    (g : Gal(L/K)) :
    localArtinMap K L ι (.ofMul (relativeLocalWeilToUnits K L (normalizeSection τ g))) =
      .ofMul (Group.Abelianization.of g) := by
  let σ := normalizeSection τ
  have hσ : σ 1 = 1 := normalizeSection_one τ
  refine localArtinMap_of_unitsMap_algebraMap_eq_sum ι (a := (factorSet σ hσ
    (inducesAction_relativeLocalWeilExtension K L)).toCocycles₂)
    ((FactorSet.cohomologyClass_def _).symm.trans
      (cohomologyClass_factorSet_relativeLocalWeilExtension K L σ hσ)) g ?_
  rw [unitsMap_algebraMap_relativeLocalWeilToUnits]
  -- The carrier of `Rep.ofMulDistribMulAction Gal(L/K) Lˣ` is `Additive Lˣ` by definition, so the
  -- goal is read as an equation there.
  refine (congrArg Additive.ofMul (Section.transfer_section σ g)).trans ?_
  rw [ofMul_prod]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [FactorSet.coe_toCocycles₂, coe_factorSet]

/-- **The relative local Weil group recovers the local Artin map.** The local Artin symbol in
`Gal(L/K)^ab` of the image of `w ∈ W_{L/K}` in `Kˣ` is the class of the image of `w` in
`Gal(L/K)`. -/
@[simp]
theorem localArtinMap_relativeLocalWeilToUnits (ι : L →ₐ[K] SeparableClosure K)
    (w : RelativeLocalWeilGroup K L) :
    localArtinMap K L ι (.ofMul (relativeLocalWeilToUnits K L w)) =
      .ofMul (Group.Abelianization.of ((relativeLocalWeilExtension K L).rightHom w)) := by
  let σ := normalizeSection (relativeLocalWeilExtension K L).surjInvRightHom
  -- Every element is a value of the section up to a unit of `L`, whose image is a norm.
  obtain ⟨c, hc⟩ := (relativeLocalWeilExtension K L).exists_eq_inl_mul_of_rightHom_eq
    (e := w) (e' := σ ((relativeLocalWeilExtension K L).rightHom w))
    (Section.rightHom_section _ _).symm
  have hn : localArtinMap K L ι (.ofMul (Algebra.normUnits K c)) = 0 :=
    (localArtinMap_eq_zero_iff K L ι _).2 (mem_normGroup_iff_exists_normUnits.2 ⟨c, rfl⟩)
  rw [(congrArg (relativeLocalWeilToUnits K L) hc).trans (map_mul _ _ _),
    relativeLocalWeilToUnits_inl, ofMul_mul, map_add, hn, zero_add,
    localArtinMap_relativeLocalWeilToUnits_section]

variable (K L) in
/-- The homomorphism `W_{L/K} → Kˣ` is surjective. -/
theorem relativeLocalWeilToUnits_surjective :
    Function.Surjective (relativeLocalWeilToUnits K L) := fun x ↦ by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  -- Some `w` has the same Artin symbol as `x`, so `x` and the image of `w` differ by a norm.
  obtain ⟨g, hg⟩ := Group.Abelianization.surjective_of _ (localArtinMap K L ι (.ofMul x)).toMul
  obtain ⟨w, rfl⟩ := (relativeLocalWeilExtension K L).rightHom_surjective g
  have h : x / relativeLocalWeilToUnits K L w ∈ normGroup K L := by
    rw [← localArtinMap_eq_zero_iff K L ι, ofMul_div, map_sub,
      localArtinMap_relativeLocalWeilToUnits, hg, ofMul_toMul, sub_self]
  obtain ⟨b, hb⟩ := mem_normGroup_iff_exists_normUnits.1 h
  exact ⟨(relativeLocalWeilExtension K L).inl b * w, by
    rw [map_mul, relativeLocalWeilToUnits_inl, hb, div_mul_cancel]⟩

end TauCeti.ClassFieldTheory
