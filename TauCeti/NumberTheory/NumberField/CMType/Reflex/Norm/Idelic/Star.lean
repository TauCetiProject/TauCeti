/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Star
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.BaseChange

/-!
# The idelic reflex norms of a CM type and of its complementary type

Let `Φ` be a CM type on a number field `E`, `ιΦ` its complementary type, and `k ⊆ ℂ` a number
field containing the reflex field `E* = (ιΦ)*`. On ideles `a ∈ 𝔸_kˣ` the idelic reflex norms
satisfy

`N_{k,Φ}(a) · N_{k,ιΦ}(a) = N_{k/ℚ}(a)`,

where `N_{k/ℚ} : 𝔸_kˣ → 𝔸_ℚˣ` is the norm map of ideles (`TauCeti.GlobalNumberFields.ideleNormMap`)
and the right side is read in `𝔸_Eˣ` through `𝔸_ℚ → 𝔸_E`. This is the idelic form of Milne's
identity (b) (*Complex Multiplication*, Remark 1.24(b), p.16): on `𝔸_ℚ`-points it is
`TauCeti.CMType.reflexNormBaseChange_mul_reflexNormBaseChange_star`, with the norm of
`𝔸_ℚ ⊗_ℚ k` over `𝔸_ℚ`, and the base change of adeles carries that norm to the norm map of
adeles (`TauCeti.GlobalNumberFields.adeleNorm_adeleBaseChangeAlgEquiv`).

## Main results

* `TauCeti.CMType.idelicReflexNorm_mul_idelicReflexNorm_star`:
  `N_{k,Φ}(a) · N_{k,ιΦ}(a) = N_{k/ℚ}(a)` on ideles.

## References

* J. S. Milne, *Complex Multiplication*, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The idelic reflex norms of `Φ` and `ιΦ` multiply to the norm.** For an idele `a ∈ 𝔸_kˣ`,
`N_{k,Φ}(a) · N_{k,ιΦ}(a)` is the idele norm `N_{k/ℚ}(a) ∈ 𝔸_ℚˣ`, extended to `𝔸_Eˣ`. -/
theorem idelicReflexNorm_mul_idelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    Φ.idelicReflexNorm hk a * (star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) a =
      ideleExtension ℚ E (ideleNormMap ℚ k a) := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_idelicReflexNorm_apply, coe_idelicReflexNorm_apply, ← map_mul,
    reflexNormBaseChange_mul_reflexNormBaseChange_star, coe_ideleExtension, coe_ideleNormMap,
    AlgEquiv.ofCommRight_apply, Algebra.TensorProduct.comm_tmul, adeleBaseChangeAlgEquiv_tmul,
    map_one, mul_one, AlgEquiv.ofCommRight_symm_apply, AlgEquiv.apply_symm_apply,
    ← adeleNorm_adeleBaseChangeAlgEquiv, AlgEquiv.apply_symm_apply]

end CMType

end TauCeti
