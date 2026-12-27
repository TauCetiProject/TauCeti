/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.TameValue
public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-!
# The tame kernel along an extension of function fields

Let `F' / k'` be an extension of `F / k` with `F'` algebraic over `F`. By the ramification formula,
the tame symbol at a place `P'` of the restriction to `F'` of a class `x` of `K₂ᴹ(F)` is the
`e(P' ∣ P)`-th power of the image of the tame symbol of `x` at the place `P` below `P'`. Hence
restriction maps the tame kernel of `F / k` into the tame kernel of `F' / k'`, and when every
place of `F' / k'` is unramified over `F`, a class of `K₂ᴹ(F)` that becomes tame over `F'` was
already tame.

The tame kernel does not change when the constants are enlarged by an integral extension inside the
field, because the places do not. So it is preserved by the automorphisms of `F' / F`, even those
that move `k'`, if `k' / k` is integral.

## Main results

* `TauCeti.Place.tameHom_map`: transport of the tame symbol along an isomorphism.
* `TauCeti.Place.tameHom_degreeMap_algebraMap`: the ramification formula on `K₂ᴹ(F)`.
* `TauCeti.tameKernel_eq_of_isIntegral`: `tameKernel k F' = tameKernel k' F'` for `k' / k` integral.
* `TauCeti.degreeMap_mem_tameKernel_iff`: an isomorphism over `k` carries tame kernels to tame
  kernels.
* `TauCeti.degreeMap_algEquiv_mem_tameKernel_iff`: an automorphism of `F' / F` preserves the
  tame kernel of `F' / k'` for `k' / k` integral, although it can move `k'`.
* `TauCeti.degreeMap_algebraMap_mem_tameKernel_of_mem`: restriction preserves tame kernels.
* `TauCeti.degreeMap_algebraMap_mem_tameKernel_iff`: for an unramified extension, a class of
  `K₂ᴹ(F)` is tame exactly when its restriction to `F'` is.

## References

* C. Weibel, *The K-book*, Remark III.6.3.1.
-/

public section

namespace TauCeti

open SymbolCandidate
open scoped WithZero

/-! ### Transport along isomorphisms -/

section Map

variable {k K K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

/-- **Transport of the tame symbol**: along an isomorphism `e`, the tame symbol at `P.map e` of the
image of `x` is the image of the tame symbol of `x` at `P`. -/
theorem Place.tameHom_map (e : K ≃ₐ[k] K') (P : Place k K) (x : MilnorK.degree K 2) :
    (P.map e).tameHom (MilnorK.degreeMap (e : K →+* K') 2 x) =
      (Units.map (P.residueFieldEquivMap e : P.ResidueField →* (P.map e).ResidueField)).toAdditive
        (P.tameHom x) := by
  obtain ⟨α, rfl⟩ := toK2_surjective x
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add α β hα hβ => simp only [map_add, hα, hβ]
  | single fg n =>
    rw [degreeMap_toK2_single, tameHom_toK2, tameHom_toK2, tame_single, tame_single]
    exact congrArg Additive.ofMul ((congrArg (· ^ n) (P.tameValue_map e fg.1 fg.2)).trans
      (map_zpow _ _ n).symm)

/-- **An isomorphism over `k` carries tame kernels to tame kernels.** -/
theorem degreeMap_mem_tameKernel_iff (e : K ≃ₐ[k] K') {x : MilnorK.degree K 2} :
    MilnorK.degreeMap (e : K →+* K') 2 x ∈ tameKernel k K' ↔ x ∈ tameKernel k K := by
  rw [mem_tameKernel_iff, mem_tameKernel_iff, ← (Place.mapEquiv e).forall_congr_right]
  refine forall_congr' fun P ↦ ?_
  let φ := Units.map (P.residueFieldEquivMap e : P.ResidueField →* (P.map e).ResidueField)
  have hφ : Function.Injective φ.toAdditive :=
    Units.map_injective (P.residueFieldEquivMap e).injective
  rw [Place.mapEquiv_apply, Place.tameHom_map]
  exact map_eq_zero_iff φ.toAdditive hφ

end Map

/-! ### Extensions -/

variable {k k' F F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F']

variable (k k' F') in
omit [Algebra k F] [Field F] [Algebra F F'] [IsScalarTower k F F'] in
/-- **The tame kernel does not see integral extensions of the constants**: the places of `F' / k`
are those of `F' / k'`. -/
theorem tameKernel_eq_of_isIntegral [Algebra.IsIntegral k k'] :
    tameKernel k F' = tameKernel k' F' := by
  ext x
  rw [mem_tameKernel_iff, mem_tameKernel_iff,
    ← (Place.constantsEquiv k k' F').forall_congr_right]
  refine forall_congr' fun P ↦ ?_
  obtain ⟨t, ht⟩ : ∃ t : F'ˣ, P.ord (t : F') = 1 := by
    obtain ⟨t, ht⟩ := P.exists_isUniformizer
    have ht : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.1 ht
    exact ⟨Units.mk0 t (by rintro rfl; simp at ht), ht⟩
  -- Vanishing of the tame symbol is a condition on the valuation only.
  have key {v w : Valuation F' ℤᵐ⁰} (h : v = w) (hv : v.ord (t : F') = 1)
      (hw : w.ord (t : F') = 1) : v.milnorResidue t hv x = 0 ↔ w.milnorResidue t hw x = 0 := by
    subst h
    rfl
  rw [P.tameHom_eq_zero_iff ht, (Place.constantsEquiv k k' F' P).tameHom_eq_zero_iff (t := t)
      (by rwa [← Place.ord_valuation, Place.valuation_constantsEquiv, Place.ord_valuation])]
  exact key (Place.valuation_constantsEquiv P).symm _ _

variable (k) in
/-- **Automorphisms preserve the tame kernel even if they move the constants**: an automorphism of
`F' / F` preserves the tame kernel of `F' / k'` if `k'` is integral over a subfield `k` of `F`. -/
theorem degreeMap_algEquiv_mem_tameKernel_iff [Algebra.IsIntegral k k'] (σ : F' ≃ₐ[F] F')
    {x : MilnorK.degree F' 2} :
    MilnorK.degreeMap (σ : F' →+* F') 2 x ∈ tameKernel k' F' ↔ x ∈ tameKernel k' F' := by
  rw [← tameKernel_eq_of_isIntegral k k']
  exact degreeMap_mem_tameKernel_iff (σ.restrictScalars k)

variable [Algebra.IsIntegral F F']

/-- **The ramification formula for the tame symbol** on `K₂ᴹ`: at a place `P'` over `P`, the tame
symbol of the restriction of `x` is `e(P' ∣ P)` times the image of the tame symbol of `x` at `P`. -/
theorem Place.tameHom_degreeMap_algebraMap (P' : Place k' F') (x : MilnorK.degree F 2) :
    P'.tameHom (MilnorK.degreeMap (algebraMap F F') 2 x) =
      P'.ramificationIdx F • (Units.map (algebraMap (P'.restrict k F).ResidueField
        P'.ResidueField : _ →* _)).toAdditive ((P'.restrict k F).tameHom x) := by
  obtain ⟨α, rfl⟩ := toK2_surjective x
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add α β hα hβ => simp only [map_add, hα, hβ, nsmul_add]
  | single fg n =>
    rw [degreeMap_toK2_single, tameHom_toK2, tameHom_toK2, tame_single, tame_single,
      tameValue_map_algebraMap_restrict (k := k), MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      ← ofMul_pow]
    exact congrArg Additive.ofMul <| by
      rw [map_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]

/-- **Restriction preserves tame kernels.** -/
theorem degreeMap_algebraMap_mem_tameKernel_of_mem {x : MilnorK.degree F 2}
    (hx : x ∈ tameKernel k F) :
    MilnorK.degreeMap (algebraMap F F') 2 x ∈ tameKernel k' F' :=
  mem_tameKernel_iff.2 fun P' ↦ by
    rw [P'.tameHom_degreeMap_algebraMap (k := k), mem_tameKernel_iff.1 hx, map_zero, smul_zero]

/-- **Tame classes descend along unramified extensions**: if every place of the function field
`F' / k'` is unramified over `F`, a class of `K₂ᴹ(F)` lies in the tame kernel exactly when its
restriction to `F'` does. -/
theorem degreeMap_algebraMap_mem_tameKernel_iff [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F') (hunr : ∀ P' : Place k' F', P'.ramificationIdx F = 1)
    {x : MilnorK.degree F 2} :
    MilnorK.degreeMap (algebraMap F F') 2 x ∈ tameKernel k' F' ↔ x ∈ tameKernel k F := by
  refine ⟨fun hx ↦ mem_tameKernel_iff.2 fun P ↦ ?_, degreeMap_algebraMap_mem_tameKernel_of_mem⟩
  obtain ⟨P', rfl⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have h := mem_tameKernel_iff.1 hx P'
  rw [P'.tameHom_degreeMap_algebraMap (k := k), hunr, one_smul] at h
  let φ := Units.map
    (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
      (P'.restrict k F).ResidueField →* P'.ResidueField)
  have hφ : Function.Injective φ.toAdditive :=
    Units.map_injective (algebraMap (P'.restrict k F).ResidueField P'.ResidueField).injective
  exact (map_eq_zero_iff φ.toAdditive hφ).1 h

end TauCeti
