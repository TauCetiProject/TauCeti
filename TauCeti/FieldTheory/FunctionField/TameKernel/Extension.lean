/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.TameValue
public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
public import TauCeti.RingTheory.MilnorK.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.MilnorK.RestrictionKernel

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

So restriction is a homomorphism between tame kernels, and the automorphisms of `F' / F` act on the
tame kernel of `F' / k'`. Restriction has invariant values, and its kernel is killed by `[F' : F]`.

## Main definitions

* `TauCeti.tameKernel.restriction`: restriction from the tame kernel of `F / k` to that of
  `F' / k'`.
* `TauCeti.tameKernel.galoisRepresentation`: the action of the automorphisms of `F' / F` on the tame
  kernel of `F' / k'`.

## Main results

* `TauCeti.Place.tameHom_degreeMap_algebraMap`: the ramification formula on `K₂ᴹ(F)`.
* `TauCeti.tameKernel_eq_of_isIntegral`: `tameKernel k F' = tameKernel k' F'` for `k' / k` integral.
* `TauCeti.degreeMap_mem_tameKernel_iff_of_isIntegral`: an automorphism of `F' / k` preserves the
  tame kernel of `F' / k'` for `k' / k` integral, although it can move `k'`.
* `TauCeti.degreeMap_algebraMap_mem_tameKernel_of_mem`: restriction preserves tame kernels.
* `TauCeti.degreeMap_algebraMap_mem_tameKernel_iff`: for an unramified extension, a class of
  `K₂ᴹ(F)` is tame exactly when its restriction to `F'` is.
* `TauCeti.tameKernel.restriction_apply_mem_invariants`: restriction has invariant values.
* `TauCeti.tameKernel.finrank_nsmul_eq_zero_of_restriction_eq_zero`: the kernel of restriction is
  killed by `[F' : F]`.

## References

* C. Weibel, *The K-book*, Remark III.6.3.1.
-/

public section

namespace TauCeti

open Module SymbolCandidate
open scoped WithZero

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
  obtain ⟨t, ht⟩ := P.valuation.surjective_iff_exists_ord_eq_one.1 P.valuation_surjective
  rw [Place.ord_valuation] at ht
  -- Vanishing of the tame symbol is a condition on the valuation only.
  have key {v w : Valuation F' ℤᵐ⁰} (h : v = w) (hv : v.ord (t : F') = 1)
      (hw : w.ord (t : F') = 1) : v.milnorResidue t hv x = 0 ↔ w.milnorResidue t hw x = 0 := by
    subst h
    rfl
  rw [P.tameHom_eq_zero_iff ht, (Place.constantsEquiv k k' F' P).tameHom_eq_zero_iff (t := t)
      (by rwa [← Place.ord_valuation, Place.valuation_constantsEquiv, Place.ord_valuation])]
  exact key (Place.valuation_constantsEquiv P).symm _ _

omit [Algebra k F] [Field F] [Algebra F F'] [IsScalarTower k F F'] in
/-- **Automorphisms preserve the tame kernel even if they move the constants**: an automorphism of
`F' / k` preserves the tame kernel of `F' / k'` if `k'` is integral over `k`. -/
theorem degreeMap_mem_tameKernel_iff_of_isIntegral [Algebra.IsIntegral k k'] (σ : F' ≃ₐ[k] F')
    {x : MilnorK.degree F' 2} :
    MilnorK.degreeMap (σ : F' →+* F') 2 x ∈ tameKernel k' F' ↔ x ∈ tameKernel k' F' := by
  rw [← tameKernel_eq_of_isIntegral k k']
  exact degreeMap_mem_tameKernel_iff σ

section Integral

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

end Integral

namespace tameKernel

/-! ### Restriction and the Galois action -/

section Action

variable (k k' F F')

/-- **Restriction of tame kernels** along an algebraic extension `F' / k'` of `F / k`. -/
noncomputable def restriction [Algebra.IsIntegral F F'] :
    tameKernel k F →ₗ[ℤ] tameKernel k' F' :=
  (((MilnorK.degreeMap (algebraMap F F') 2).toAddMonoidHom.comp
    (tameKernel k F).subtype).codRestrict (tameKernel k' F') fun x ↦
      degreeMap_algebraMap_mem_tameKernel_of_mem x.property).toIntLinearMap

/-- **The action of the automorphisms of `F' / F` on the tame kernel of `F' / k'`**, for constants
`k'` integral over a subfield `k` of `F`. An automorphism need not fix `k'`. -/
noncomputable def galoisRepresentation [Algebra.IsIntegral k k'] :
    Representation ℤ (F' ≃ₐ[F] F') (tameKernel k' F') where
  toFun σ := (((MilnorK.degreeRepresentation F F' 2 σ).toAddMonoidHom.comp
    (tameKernel k' F').subtype).codRestrict (tameKernel k' F') fun x ↦ by
      have hσ : (σ.restrictScalars k : F' →+* F') = σ := by ext; simp
      simpa [hσ] using (degreeMap_mem_tameKernel_iff_of_isIntegral (σ.restrictScalars k)).2
        x.property).toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.codRestrict_apply, map_one,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AddSubgroup.coe_subtype,
      one_apply_eq_self]
  map_mul' σ τ := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.codRestrict_apply, map_mul,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AddSubgroup.coe_subtype,
      mul_apply_eq_comp]

variable {k F F'}

/-- Restriction of tame kernels is restriction on `K₂ᴹ`. -/
@[simp]
theorem coe_restriction_apply [Algebra.IsIntegral F F'] (x : tameKernel k F) :
    (restriction k k' F F' x : MilnorK.degree F' 2) = MilnorK.degreeMap (algebraMap F F') 2 x :=
  (rfl)

variable (k) in
/-- An automorphism acts on the tame kernel by functoriality of `K₂ᴹ`. -/
@[simp]
theorem coe_galoisRepresentation_apply [Algebra.IsIntegral k k'] (σ : F' ≃ₐ[F] F')
    (x : tameKernel k' F') :
    (galoisRepresentation k k' F F' σ x : MilnorK.degree F' 2) =
      MilnorK.degreeMap (σ : F' →+* F') 2 x :=
  MilnorK.degreeRepresentation_apply σ x.val

/-- **Restriction has Galois invariant values.** -/
theorem restriction_apply_mem_invariants [Algebra.IsIntegral k k'] [Algebra.IsIntegral F F']
    (x : tameKernel k F) :
    restriction k k' F F' x ∈ (galoisRepresentation k k' F F').invariants :=
  (Representation.mem_invariants _ _).2 fun σ ↦ Subtype.ext <| by
    simpa using (Representation.mem_invariants _ _).1
      (MilnorK.degreeMap_algebraMap_mem_invariants (E := F') x.val) σ

/-- **The kernel of restriction is killed by the degree** of a finite extension. -/
theorem finrank_nsmul_eq_zero_of_restriction_eq_zero [Algebra.IsIntegral F F']
    {x : tameKernel k F} (hx : restriction k k' F F' x = 0) : finrank F F' • x = 0 :=
  Subtype.ext <| MilnorK.finrank_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero (E := F') <| by
    rw [← coe_restriction_apply k', hx, ZeroMemClass.coe_zero]

end Action

end tameKernel

end TauCeti
