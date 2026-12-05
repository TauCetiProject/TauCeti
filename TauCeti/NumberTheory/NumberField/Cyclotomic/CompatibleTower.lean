/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.CompatibleTower
public import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# Number-field and maximal-real-subfield properties of compatible cyclotomic towers

Over a number field `K`, the `m`-th field `T.field K m = K(ζ_m)` of a compatible cyclotomic tower
is a number field. When `K` is a totally real number field, `T.realField K m = K(ζ_m + ζ_m⁻¹)`
identifies canonically with the maximal real subfield of `K(ζ_m)` via
`TauCeti.CompatibleCyclotomicTower.realFieldEquivMaximalRealSubfield`, and for `m > 2` the
extension `K(ζ_m) / K(ζ_m)^+` has degree `2`.

## Main definitions

* `TauCeti.CompatibleCyclotomicTower.realFieldEquivMaximalRealSubfield`: the canonical ring
  isomorphism `T.realField K m ≃+* maximalRealSubfield (T.field K m)` over a totally real number
  field `K`.

## Main results

* `TauCeti.CompatibleCyclotomicTower.coe_mem_maximalRealSubfield_realField`: over a totally real
  base `K`, every element of `T.realField K m` lies in `maximalRealSubfield Ω`.
* `TauCeti.CompatibleCyclotomicTower.star_complexEmbedding_realField`: over a totally real base
  `K`, every element of `T.realField K m` is real under every complex embedding of `Ω`.
* `TauCeti.CompatibleCyclotomicTower.coe_realFieldEquivMaximalRealSubfield`: coercing the image
  under `realFieldEquivMaximalRealSubfield` into `T.field K m` agrees with `algebraMap`.
* `TauCeti.CompatibleCyclotomicTower.finrank_realField_field_of_two_lt`: over a totally real
  number field `K`, `[K(ζ_m) : K(ζ_m + ζ_m⁻¹)] = 2` for `m > 2`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 3.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Chapter III, §2.1.
-/

public section

noncomputable section

open IntermediateField NumberField

namespace TauCeti.CompatibleCyclotomicTower

variable {Ω : Type*} [Field Ω] (T : CompatibleCyclotomicTower Ω)
variable (K : Type*) [Field K] [Algebra K Ω] (m : ℕ) [NeZero m]

/-- Over a totally real base `K`, every element of `K(ζ_m + ζ_m⁻¹)` lies in the maximal real
subfield of `Ω`. -/
theorem coe_mem_maximalRealSubfield_realField [IsTotallyReal K] (x : T.realField K m) :
    (x : Ω) ∈ maximalRealSubfield Ω :=
  NumberField.toSubfield_adjoin_add_inv_le_maximalRealSubfield (NeZero.ne m)
    (T.isPrimitiveRoot_root m).pow_eq_one
    ((mem_toSubfield _ _).2 (by simpa [realField_def] using x.property))

/-- Over a totally real base `K`, every element of `K(ζ_m + ζ_m⁻¹)` is real under every complex
embedding `φ : Ω →+* ℂ`. -/
theorem star_complexEmbedding_realField [IsTotallyReal K] (φ : Ω →+* ℂ)
    (x : T.realField K m) : star (φ (x : Ω)) = φ (x : Ω) :=
  (mem_maximalRealSubfield_iff _).1 (T.coe_mem_maximalRealSubfield_realField K m x) φ

instance numberField_field {Ω K : Type*} [Field Ω] {T : CompatibleCyclotomicTower Ω}
    [Field K] [NumberField K] [Algebra K Ω] (m : ℕ) [NeZero m] : NumberField (T.field K m) :=
  NumberField.of_module_finite K (T.field K m)

private def adjoinZetaAddInvEquiv :
    (K⟮T.zeta K m + (T.zeta K m)⁻¹⟯ : IntermediateField K (T.field K m)) ≃ₐ[K] T.realField K m :=
  (adjoinSimpleAlgebraMapEquiv K Ω (T.zeta K m + (T.zeta K m)⁻¹)).trans
    (IntermediateField.equivOfEq (by simp [realField_def, map_add, map_inv₀]))

private theorem coe_adjoinZetaAddInvEquiv (y : K⟮T.zeta K m + (T.zeta K m)⁻¹⟯) :
    (adjoinZetaAddInvEquiv T K m y : Ω) = ((y : T.field K m) : Ω) := by
  rw [adjoinZetaAddInvEquiv, AlgEquiv.trans_apply, IntermediateField.equivOfEq_apply]
  exact coe_adjoinSimpleAlgebraMapEquiv_apply K Ω (T.zeta K m + (T.zeta K m)⁻¹) y

section NumberField

variable [NumberField K] [IsTotallyReal K]

/-- The canonical isomorphism from `T.realField K m` to `maximalRealSubfield (T.field K m)`
over a totally real number field `K`. -/
def realFieldEquivMaximalRealSubfield :
    T.realField K m ≃+* maximalRealSubfield (T.field K m) :=
  have hsub : (K⟮T.zeta K m + (T.zeta K m)⁻¹⟯ : IntermediateField K (T.field K m)).toSubfield =
      maximalRealSubfield (T.field K m) :=
    (T.isPrimitiveRoot_zeta K m).toSubfield_adjoin_add_inv_eq_maximalRealSubfield
  (adjoinZetaAddInvEquiv T K m).symm.toRingEquiv.trans (RingEquiv.subfieldCongr hsub)

/-- Coercing the image under `realFieldEquivMaximalRealSubfield` into `T.field K m` agrees with
the inclusion `algebraMap`. -/
@[simp]
theorem coe_realFieldEquivMaximalRealSubfield (x : T.realField K m) :
    ((T.realFieldEquivMaximalRealSubfield K m x : maximalRealSubfield (T.field K m)) :
      T.field K m) = algebraMap (T.realField K m) (T.field K m) x := by
  apply Subtype.ext
  have he := coe_adjoinZetaAddInvEquiv T K m ((adjoinZetaAddInvEquiv T K m).symm x)
  rw [AlgEquiv.apply_symm_apply] at he
  exact he.symm

/-- `realFieldEquivMaximalRealSubfield` commutes with the inclusions into `T.field K m`. -/
theorem algebraMap_comp_realFieldEquivMaximalRealSubfield :
    (algebraMap (maximalRealSubfield (T.field K m)) (T.field K m)).comp
        (T.realFieldEquivMaximalRealSubfield K m).toRingHom =
      (RingEquiv.refl (T.field K m)).toRingHom.comp
        (algebraMap (T.realField K m) (T.field K m)) :=
  RingHom.ext fun x ↦ T.coe_realFieldEquivMaximalRealSubfield K m x

variable {m}

/-- **Degree of `K(ζ_m) / K(ζ_m)^+` for `m > 2`**: over a totally real number field `K`,
`[K(ζ_m) : K(ζ_m + ζ_m⁻¹)] = 2`. -/
theorem finrank_realField_field_of_two_lt (hm : 2 < m) :
    Module.finrank (T.realField K m) (T.field K m) = 2 := by
  have : IsCMField (T.field K m) := IsCyclotomicExtension.isCMField K (T.field K m) hm
  rw [Algebra.finrank_eq_of_equiv_equiv (T.realFieldEquivMaximalRealSubfield K m)
    (RingEquiv.refl (T.field K m)) (T.algebraMap_comp_realFieldEquivMaximalRealSubfield K m)]
  exact Algebra.IsQuadraticExtension.finrank_eq_two _ _

end NumberField

end TauCeti.CompatibleCyclotomicTower
