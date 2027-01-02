/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HigherLocalField.Basic
import Mathlib.RingTheory.Valuation.ValuativeRel.Trivial
public import TauCeti.RingTheory.LaurentSeries.LocalField
public import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.RingTheory.Valuation.ValuativeRel.RingEquiv
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# The field of Laurent series over a higher local field

Let `K` be a field. This file studies the field `K((X))` of Laurent series with its `X`-adic
valuation, as a discretely valued field without a chosen topology. It is complete and its residue
field is `K`, so it is an `(n + 1)`-dimensional local field exactly when `K` is an `n`-dimensional
local field for some valuative relation. Starting from finite fields and from `p`-adic fields,
this gives the higher local fields `𝔽_q((X₁))⋯((Xₙ))` and `ℚ_[p]((X₁))⋯((Xₙ))`.

Mathlib's `K⸨X⸩` has the `X`-adic topology as a global instance. In dimension at least two that is
not the topology of interest on a higher local field, so we use a type synonym
`TauCeti.LaurentField K`, which has a valuative relation but no topology.

## Main definitions

* `TauCeti.LaurentField K`: the field `K⸨X⸩` with its `X`-adic valuative relation and no topology.
* `TauCeti.LaurentField.ofLaurentSeries`: the identification of `K⸨X⸩` with `LaurentField K`.
* `TauCeti.LaurentField.X`: the variable, a uniformizer.
* `TauCeti.LaurentField.xAdicValuation`: the `X`-adic valuation, with values in `ℤᵐ⁰` and
  `X` of value `exp (-1)`.
* `TauCeti.LaurentField.integerEquiv`: the valuation ring of `LaurentField K` is `K⟦X⟧`.
* `TauCeti.LaurentField.residueFieldEquiv`: the residue field of `LaurentField K` is `K`, by taking
  constant coefficients.

## Main results

* `TauCeti.LaurentField.completeSpace`: `LaurentField K` is complete for its valuation.
* `TauCeti.isHigherLocalField_laurentField`: if `K` is an `n`-dimensional local field, then
  `LaurentField K` is an `(n + 1)`-dimensional local field.
* `TauCeti.isHigherLocalField_succ_laurentField_iff`: `LaurentField K` is an
  `(n + 1)`-dimensional local field if and only if `K` is an `n`-dimensional local field for some
  valuative relation.

## References

* I. Zhukov, *Higher dimensional local fields*, in *Invitation to higher local fields*, Geometry &
  Topology Monographs 3 (2000), 5–18, §1.1.
-/

public section

open ValuativeRel IsLocalRing
open scoped LaurentSeries WithZero PowerSeries

universe u

namespace TauCeti

/-- The field of Laurent series `K⸨X⸩` as a type synonym carrying the `X`-adic valuative relation
but no topology. Mathlib's `K⸨X⸩` has the `X`-adic topology as a global instance, which is not the
topology of interest when `K` itself is a local field. As for `K⸨X⸩`, the type only needs a zero in
`K`; it is a field when `K` is. -/
def LaurentField (K : Type u) [Zero K] : Type u := K⸨X⸩

namespace LaurentField

variable (K : Type u) [Field K]

noncomputable instance : Field (LaurentField K) := inferInstanceAs (Field K⸨X⸩)

-- Without this, instance search finds the structure on `K⸨X⸩` coming from the one on `K⟦X⟧`, whose
-- scalar action is not definitionally coefficientwise.
attribute [-instance] HahnSeries.powerSeriesAlgebra in
/-- The coefficientwise `K`-algebra structure. -/
noncomputable instance : Algebra K (LaurentField K) := inferInstanceAs (Algebra K K⸨X⸩)

/-- The `X`-adic valuative relation. -/
noncomputable instance : ValuativeRel (LaurentField K) := inferInstanceAs (ValuativeRel K⸨X⸩)

/-- The identification of Mathlib's Laurent series `K⸨X⸩` with the type synonym
`LaurentField K`. -/
noncomputable def ofLaurentSeries : K⸨X⸩ ≃ₐ[K] LaurentField K where
  toFun f := f
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `X`-adic valuation of `LaurentField K`, normalized so that `X` has value `exp (-1)`. -/
noncomputable def xAdicValuation : Valuation (LaurentField K) ℤᵐ⁰ :=
  (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).comap ((ofLaurentSeries K).symm : LaurentField K →+* K⸨X⸩)

/-- The variable of `LaurentField K`. -/
noncomputable def X : LaurentField K := ofLaurentSeries K (HahnSeries.single 1 1)

variable {K}

/-- The inclusion of `K` in `LaurentField K` is by constant series. -/
theorem algebraMap_apply (a : K) :
    algebraMap K (LaurentField K) a = ofLaurentSeries K (HahnSeries.C a) := (rfl)

/-- The Laurent series of a constant `a : K` is the constant series `a`. -/
@[simp]
theorem ofLaurentSeries_symm_algebraMap (a : K) :
    (ofLaurentSeries K).symm (algebraMap K (LaurentField K) a) = HahnSeries.C a :=
  (ofLaurentSeries K).symm_apply_apply _

/-- The variable of `LaurentField K` is the degree-one monomial. -/
@[simp]
theorem ofLaurentSeries_symm_X : (ofLaurentSeries K).symm (X K) = HahnSeries.single 1 1 :=
  (ofLaurentSeries K).symm_apply_apply _

/-- The degree-one monomial is the variable of `LaurentField K`. -/
@[simp]
theorem ofLaurentSeries_single_one : ofLaurentSeries K (HahnSeries.single 1 1) = X K := (rfl)

/-- The identification of `K⸨X⸩` with `LaurentField K` respects the valuative relations. -/
@[simp]
theorem ofLaurentSeries_vle_ofLaurentSeries {f g : K⸨X⸩} :
    ofLaurentSeries K f ≤ᵥ ofLaurentSeries K g ↔ f ≤ᵥ g := .rfl

/-! ### The `X`-adic valuation -/

@[simp]
theorem _root_.LaurentSeries.xAdicValuation_ofLaurentSeries (f : K⸨X⸩) :
    xAdicValuation K (ofLaurentSeries K f) = Valued.v f := by
  simp [xAdicValuation]

instance : (xAdicValuation K).Compatible where
  vle_iff_le x y := by
    obtain ⟨f, rfl⟩ := (ofLaurentSeries K).surjective x
    obtain ⟨g, rfl⟩ := (ofLaurentSeries K).surjective y
    simp [(Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).vle_iff_le]

/-- The valuation of a Laurent series is at most `exp (-d)` if and only if its coefficients vanish
in degrees less than `d`. -/
theorem xAdicValuation_le_exp_neg_iff {d : ℤ} {x : LaurentField K} :
    xAdicValuation K x ≤ WithZero.exp (-d) ↔
      ∀ i < d, ((ofLaurentSeries K).symm x).coeff i = 0 := by
  obtain ⟨f, rfl⟩ := (ofLaurentSeries K).surjective x
  simpa using LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K

@[simp]
theorem xAdicValuation_X : xAdicValuation K (X K) = WithZero.exp (-1) := by
  rw [← ofLaurentSeries_single_one, LaurentSeries.xAdicValuation_ofLaurentSeries]
  exact LaurentSeries.valuation_single_zpow K 1

/-- The `X`-adic valuation is trivial on constants. -/
instance : (xAdicValuation K).IsTrivialOn K := .of_le_one _ fun a ↦ by
  rw [← WithZero.exp_zero, ← neg_zero, xAdicValuation_le_exp_neg_iff]
  intro i hi
  rw [ofLaurentSeries_symm_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hi.ne]

theorem xAdicValuation_surjective : Function.Surjective (xAdicValuation K) :=
  (LaurentSeries.valuation_surjective K).comp (ofLaurentSeries K).symm.surjective

@[simp]
theorem X_ne_zero : X K ≠ 0 := by
  rw [← (xAdicValuation K).ne_zero_iff]
  simp

instance : IsDiscrete (LaurentField K) := .of_compatible_withZeroMulInt (xAdicValuation K)

instance : IsRankLeOne (LaurentField K) := .of_compatible_mulArchimedean (xAdicValuation K)

instance : IsNontrivial (LaurentField K) :=
  (isNontrivial_iff_isNontrivial (xAdicValuation K)).2 ⟨X K, by simp, by simp⟩

/-- **`LaurentField K` is complete** for the uniform structure of its valuation. -/
theorem completeSpace : @CompleteSpace (LaurentField K) (ValuativeRel.uniformSpace _) := by
  let _ := ValuativeRel.uniformSpace (LaurentField K)
  have := ValuativeRel.isUniformAddGroup (LaurentField K)
  exact (IsValuativeTopology.completeSpace_congr_of_vle_iff (ofLaurentSeries K).surjective
    fun _ _ ↦ ofLaurentSeries_vle_ofLaurentSeries).1 inferInstance

/-! ### The valuation ring and the residue field -/

/-- A Laurent series is integral if and only if it is a power series. -/
theorem mem_integer_iff {x : LaurentField K} :
    x ∈ 𝒪[LaurentField K] ↔ ∃ f : K⟦X⟧, ofLaurentSeries K f = x := by
  obtain ⟨g, rfl⟩ := (ofLaurentSeries K).surjective x
  rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff, (xAdicValuation K).vle_one_iff,
    LaurentSeries.xAdicValuation_ofLaurentSeries, LaurentSeries.val_le_one_iff_eq_coe]
  simp

variable (K) in
/-- The valuation ring of `LaurentField K` is the ring of power series over `K`. -/
noncomputable def integerEquiv : K⟦X⟧ ≃+* 𝒪[LaurentField K] :=
  (LaurentSeries.powerSeriesEquivSubring K).trans <|
    (ofLaurentSeries K).toRingEquiv.restrict (LaurentSeries.powerSeries_as_subring K)
      𝒪[LaurentField K] fun f ↦ by
        rw [← LaurentSeries.integer_eq_powerSeries_as_subring]
        exact (RingEquiv.map_mem_integer_iff_of_vle_iff _
          fun _ _ ↦ ofLaurentSeries_vle_ofLaurentSeries).symm

@[simp]
theorem _root_.PowerSeries.coe_integerEquiv (f : K⟦X⟧) :
    (integerEquiv K f : LaurentField K) = ofLaurentSeries K f := (rfl)

/-- The power series that `integerEquiv` assigns to an integral Laurent series `x` maps to `x`. -/
@[simp]
theorem ofLaurentSeries_integerEquiv_symm (x : 𝒪[LaurentField K]) :
    ofLaurentSeries K ((integerEquiv K).symm x : K⟦X⟧) = (x : LaurentField K) := by
  rw [← PowerSeries.coe_integerEquiv, RingEquiv.apply_symm_apply]

/-- The power series of an integral Laurent series has the same coefficients. -/
@[simp]
theorem coeff_integerEquiv_symm (x : 𝒪[LaurentField K]) (n : ℕ) :
    PowerSeries.coeff n ((integerEquiv K).symm x) = ((ofLaurentSeries K).symm x).coeff n := by
  rw [← ofLaurentSeries_integerEquiv_symm, AlgEquiv.symm_apply_apply,
    LaurentSeries.coeff_coe_powerSeries]

/-- The variable is a uniformizer of `LaurentField K`. -/
theorem isUniformizer_X : (valuation (LaurentField K)).IsUniformizer (X K) := by
  have h : (integerEquiv K PowerSeries.X : LaurentField K) = X K := by simp
  rw [← h]
  exact ((MulEquiv.irreducible_iff (integerEquiv K)).2 PowerSeries.irreducible_X)
    |>.isUniformizer_valuation

variable (K) in
/-- The residue field of `LaurentField K` is `K`, by taking constant coefficients. -/
noncomputable def residueFieldEquiv : 𝓀[LaurentField K] ≃+* K :=
  ((ofLaurentSeries K).symm.toRingEquiv.residueFieldEquivOfVleIff
    fun x y ↦ by simp [← ofLaurentSeries_vle_ofLaurentSeries]).trans
      (LaurentSeries.valuativeResidueFieldEquiv K)

/-- The isomorphism `residueFieldEquiv` sends the residue of an integral Laurent series to its
constant coefficient. -/
@[simp]
theorem residueFieldEquiv_residue (x : 𝒪[LaurentField K]) :
    residueFieldEquiv K (residue _ x) = ((ofLaurentSeries K).symm x).coeff 0 := by
  rw [residueFieldEquiv, RingEquiv.trans_apply, RingEquiv.residueFieldEquivOfVleIff_residue,
    LaurentSeries.valuativeResidueFieldEquiv_residue]
  rfl

/-- The inverse of `residueFieldEquiv` sends `a` to the residue of the constant series `a`. -/
@[simp]
theorem residueFieldEquiv_symm_apply (a : K) :
    (residueFieldEquiv K).symm a = residue _ (integerEquiv K (PowerSeries.C a)) := by
  rw [RingEquiv.symm_apply_eq]
  simp

end LaurentField

variable {K : Type u} [Field K] {n : ℕ}

/-- The field of Laurent series over `K` is an `(n + 1)`-dimensional local field if and only if `K`
is an `n`-dimensional local field for some valuative relation. -/
theorem isHigherLocalField_succ_laurentField_iff :
    IsHigherLocalField (n + 1) (LaurentField K) ↔
      ∃ _ : ValuativeRel K, IsHigherLocalField n K := by
  rw [(LaurentField.residueFieldEquiv K).isHigherLocalField_succ_iff_of_residueFieldEquiv]
  exact ⟨fun h ↦ h.2.2.2.2, fun h ↦
    ⟨inferInstance, inferInstance, inferInstance, LaurentField.completeSpace, h⟩⟩

/-- **Laurent series raise the dimension by one**: if `K` is an `n`-dimensional local field, then
the field of Laurent series over `K` is an `(n + 1)`-dimensional local field for its `X`-adic
valuation. -/
theorem isHigherLocalField_laurentField [ValuativeRel K] (h : IsHigherLocalField n K) :
    IsHigherLocalField (n + 1) (LaurentField K) :=
  isHigherLocalField_succ_laurentField_iff.2 ⟨_, h⟩

/-- The field of Laurent series over `K` is a one-dimensional local field if and only if `K` is
finite. -/
@[simp]
theorem isHigherLocalField_one_laurentField_iff :
    IsHigherLocalField 1 (LaurentField K) ↔ Finite K := by
  classical
  simp only [isHigherLocalField_succ_laurentField_iff, isHigherLocalField_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨trivialRel, h⟩⟩

end TauCeti
