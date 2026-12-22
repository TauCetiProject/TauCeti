/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Embedding
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Ideal.Basic
public import TauCeti.NumberTheory.NumberField.Embeddings
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# The reflex norm on fractional ideals as a product over the embeddings of the type

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the images `φ(E)`
of the embeddings `φ ∈ Φ`, for instance a finite extension of the reflex field containing all
conjugates of `E`. For a fractional ideal `I` of `k`,

`N_{k,Φ}(I) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(I))`

(Milne, *Complex Multiplication*, Proposition 1.26).

## Main results

* `TauCeti.CMType.idealReflexNorm_apply_eq_finprod_relNorm`:
  `N_{k,Φ}(I) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(I))`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Proposition 1.26, p.17.
-/

public section

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti

namespace CMType

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm on fractional ideals as a product of relative norms.** If a number field
`k ⊆ ℂ` contains the image `φ(E)` of every embedding `φ ∈ Φ`, then `k` contains the reflex field
and

`N_{k,Φ}(I) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(I))`

for every invertible fractional ideal `I` of `k`, where `φ⁻¹` is the transport of fractional
ideals along the inverse `φ(E) ≃ E` of `φ`. -/
theorem idealReflexNorm_apply_eq_finprod_relNorm (Φ : CMType E)
    (hk : ∀ φ ∈ Φ, φ.toRatAlgHom.fieldRange ≤ k) (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) :
    Φ.idealReflexNorm (reflexField_le_of_forall_fieldRange_le hk) I =
      ∏ᶠ φ : Φ, letI := (IntermediateField.inclusion (hk φ.val φ.property)).toRingHom.toAlgebra
        Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv φ.val.toRatAlgHom.fieldRange E
          (RingOfIntegers.mapRingEquiv
            φ.val.toRatAlgHom.equivFieldRange.symm.toRingEquiv)).toMulEquiv
          (FractionalIdeal.relNorm (𝓞 φ.val.toRatAlgHom.fieldRange)
            φ.val.toRatAlgHom.fieldRange I) := by
  let alg (φ : Φ) : Algebra φ.val.toRatAlgHom.fieldRange k :=
    (IntermediateField.inclusion (hk φ.val φ.property)).toRingHom.toAlgebra
  -- The factor `φ⁻¹ ∘ Nm_{k/φ(E)}` indexed by `φ`, on ideals and on elements.
  let F (φ : Φ) : (FractionalIdeal (𝓞 k)⁰ k)ˣ →* (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
    (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv φ.val.toRatAlgHom.fieldRange E
      (RingOfIntegers.mapRingEquiv
        φ.val.toRatAlgHom.equivFieldRange.symm.toRingEquiv)).toMulEquiv).toMonoidHom.comp
      (FractionalIdeal.relNorm (𝓞 φ.val.toRatAlgHom.fieldRange) φ.val.toRatAlgHom.fieldRange)
  let N (φ : Φ) : k →* E := (φ.val.toRatAlgHom.equivFieldRange.symm :
    φ.val.toRatAlgHom.fieldRange →* E).comp (Algebra.norm φ.val.toRatAlgHom.fieldRange)
  have hF (φ : Φ) (a : kˣ) :
      F φ (toPrincipalIdeal (𝓞 k) k a) = toPrincipalIdeal (𝓞 E) E (Units.map (N φ) a) := by
    simp only [F, N, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      FractionalIdeal.relNorm_toPrincipalIdeal,
      FractionalIdeal.ringEquivOfRingEquiv_toPrincipalIdeal,
      RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv]
    exact congrArg _ (Units.ext (by simp))
  have := Fintype.ofFinite Φ
  have h : ∏ φ, F φ = Φ.idealReflexNorm (reflexField_le_of_forall_fieldRange_le hk) :=
    Φ.eq_idealReflexNorm _ fun a ↦ by
      rw [prod_apply]
      simp only [hF]
      rw [← map_prod]
      refine congrArg _ (Units.ext ?_)
      rw [Units.coe_prod, Units.coe_map, reflexNorm_apply_eq_finprod_norm Φ hk,
        finprod_eq_prod_of_fintype]
      simp [N, alg]
  rw [← h, prod_apply, finprod_eq_prod_of_fintype]
  simp [F, alg]

end CMType

end TauCeti
