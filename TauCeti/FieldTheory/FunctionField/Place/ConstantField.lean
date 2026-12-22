/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
import Mathlib.FieldTheory.FinTrdeg

/-!
# A rational place forces exact constants

A constant algebraic over the base field is regular at every place. At a rational place its
residue is the residue of a base-field element. Their difference is algebraic and has valuation
less than one, so it must vanish. Thus the existence of a rational place certifies exactness of
the constant field, including for composita with a completely split rational place.

Conversely, a place of a finite extension over a larger constant field forces that field to be
algebraic over the base.

A place over a field of constants `k₁` is also a place over a subfield `k`
(`TauCeti.Place.restrictConstants`). For `k₁ / k` algebraic this is a bijection on places, and it
multiplies degrees by `[k₁ : k]`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.1 and Corollary 3.9.7.
-/

public section

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The degree of every place is divisible by the degree of the field of constants**: the
residue field is an algebra over `algebraicClosure k F`, which is regular at every place. -/
theorem finrank_algebraicClosure_dvd_degree (P : Place k F) :
    Module.finrank k (algebraicClosure k F) ∣ P.degree := by
  let : Algebra (algebraicClosure k F) P.integers :=
    ((algebraicClosure k F).val.toRingHom.codRestrict P.integers
      fun x ↦ P.mem_integers_of_mem_algebraicClosure x.property).toAlgebra
  have : IsScalarTower k (algebraicClosure k F) P.integers :=
    .of_algebraMap_eq fun c ↦ Subtype.ext rfl
  have : IsScalarTower k (algebraicClosure k F) P.ResidueField :=
    .of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
        IsScalarTower.algebraMap_apply k (algebraicClosure k F) P.integers,
        ← IsScalarTower.algebraMap_apply (algebraicClosure k F) P.integers P.ResidueField]
  rw [P.degree_eq_finrank, ← Module.finrank_mul_finrank k (algebraicClosure k F) P.ResidueField]
  exact dvd_mul_right _ _

/-- If `F / k` has a rational place, every element of `F` algebraic over `k` belongs to `k`.
No function-field or separability hypothesis is needed. -/
theorem isIntegrallyClosedIn_of_degree_eq_one (P : Place k F) (hP : P.degree = 1) :
    IsIntegrallyClosedIn k F := by
  rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic]
  intro x hx
  obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP)
    x (P.mem_integers_of_mem_algebraicClosure (mem_algebraicClosure_iff.mpr hx))
  refine ⟨c, (sub_eq_zero.mp ?_).symm⟩
  by_contra hne
  have halg : IsAlgebraic k (x - algebraMap k F c) :=
    mem_algebraicClosure_iff.mp <| (algebraicClosure k F).sub_mem
      (mem_algebraicClosure_iff.mpr hx) ((algebraicClosure k F).algebraMap_mem c)
  rw [P.valuation_eq_one_of_isAlgebraic halg hne] at hc
  exact lt_irrefl _ hc

section RestrictConstants

/-! ### Change of the field of constants -/

variable (k : Type*) {k₁ F : Type*} [Field k] [Field k₁] [Field F] [Algebra k k₁] [Algebra k F]
  [Algebra k₁ F] [IsScalarTower k k₁ F]

/-- A place of `F` over a field of constants `k₁` is a place of `F` over every subfield `k` of
`k₁`. -/
def restrictConstants (P : Place k₁ F) : Place k F where
  valuation := P.valuation
  valuation_surjective := P.valuation_surjective
  isTrivialOn := ⟨fun c hc ↦ by
    rw [IsScalarTower.algebraMap_apply k k₁ F]
    exact P.isTrivialOn.eq_one _ ((map_ne_zero _).mpr hc)⟩

@[simp]
theorem valuation_restrictConstants (P : Place k₁ F) :
    (P.restrictConstants k).valuation = P.valuation :=
  (rfl)

@[simp]
theorem ord_restrictConstants (P : Place k₁ F) (f : F) :
    (P.restrictConstants k).ord f = P.ord f := by
  rw [ord_def, ord_def, valuation_restrictConstants]

/-- A place over `k₁` is determined by the place over `k` that it gives. -/
theorem restrictConstants_injective :
    Function.Injective (restrictConstants k : Place k₁ F → Place k F) := fun P Q h ↦
  ext (by simpa only [valuation_restrictConstants] using congrArg valuation h)

/-- Enlarging the field of constants by an algebraic extension inside `F` does not change the
places. -/
theorem restrictConstants_bijective [Algebra.IsAlgebraic k k₁] :
    Function.Bijective (restrictConstants k : Place k₁ F → Place k F) := by
  refine ⟨restrictConstants_injective k, fun P ↦
    ⟨⟨P.valuation, P.valuation_surjective, ⟨fun c hc ↦ ?_⟩⟩, ext (valuation_restrictConstants k _)⟩⟩
  exact P.valuation_eq_one_of_isAlgebraic ((Algebra.IsAlgebraic.isAlgebraic c).algebraMap)
    ((map_ne_zero _).mpr hc)

/-- Over the smaller field of constants `k` a place has `[k₁ : k]` times its degree over `k₁`. -/
theorem degree_restrictConstants (P : Place k₁ F) :
    (P.restrictConstants k).degree = Module.finrank k k₁ * P.degree := by
  have hI : P.integers.toSubring = (P.restrictConstants k).integers.toSubring := by
    rw [integers_def, integers_def, valuation_restrictConstants]
  let e : P.integers ≃+* (P.restrictConstants k).integers := RingEquiv.subringCongr hI
  let : Algebra k P.ResidueField := Algebra.compHom _ (algebraMap k k₁)
  have : IsScalarTower k k₁ P.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  -- The residue fields are the same ring, compatibly with the constants.
  have hE (c : k) : IsLocalRing.ResidueField.mapEquiv e (algebraMap k P.ResidueField c) =
      algebraMap k (P.restrictConstants k).ResidueField c := by
    rw [IsScalarTower.algebraMap_apply k k₁ P.ResidueField, algebraMap_residueField,
      algebraMap_residueField, IsLocalRing.ResidueField.mapEquiv_apply,
      IsLocalRing.ResidueField.map_residue]
    refine congrArg _ (Subtype.ext ?_)
    change ((algebraMap k₁ P.integers (algebraMap k k₁ c) : P.integers) : F) = _
    rw [coe_algebraMap_constants, coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply]
  rw [degree_eq_finrank, degree_eq_finrank, Module.finrank_mul_finrank]
  exact (AlgEquiv.ofCommutes _ hE).toLinearEquiv.finrank_eq.symm

end RestrictConstants

universe u u' v'

/-- If `F' / k` is a function field and `F'` has a place over `k'`, then it is a function field
over `k'`: the existence of a place forces `k'` to be algebraic over `k`. -/
theorem isFunctionField_of_place {k : Type u} {k' : Type u'} {F' : Type v'}
    [Field k] [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
    [IsScalarTower k k' F'] (hFk : IsFunctionField k F') (P' : Place k' F') :
    IsFunctionField k' F' := by
  have hnot : ¬ Algebra.IsAlgebraic k' F' := fun h ↦ by
    obtain ⟨t, ht⟩ := P'.ord_surjective 1
    exact P'.transcendental_of_ord_ne_zero (by rw [ht]; norm_num) (h.isAlgebraic t)
  have : Algebra.EssFiniteType k F' := hFk.essFiniteType
  have : Algebra.EssFiniteType k' F' := Algebra.EssFiniteType.of_comp k k' F'
  have hb : 1 ≤ Algebra.trdeg k' F' := by
    rw [Cardinal.one_le_iff_ne_zero, Ne, trdeg_eq_zero_iff]
    exact hnot
  have : Algebra.IsAlgebraic k k' :=
    isAlgebraic_of_trdeg_le (hFk.trdeg_eq_one.trans_le hb) (trdeg_lt_aleph0 k' F')
  exact hFk.of_isAlgebraic (k' := k')

end TauCeti.Place
