/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Star
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent

/-!
# The idelic reflex norm of the complementary CM type

Let `Φ` be a CM type on a CM field `E`, `ιΦ` its complementary type, and `k ⊆ ℂ` a number field
containing the reflex field `E* = (ιΦ)*`. The idelic reflex norms satisfy

`N_{k,ιΦ}(a) = ι_E(N_{k,Φ}(a))` for `a ∈ 𝔸_kˣ`,

where `ι_E` acts on `𝔸_E` through the action of `Aut(E/ℚ)` on the adeles
(`TauCeti.GlobalNumberFields.adeleGaloisAction`). This is the idelic form of the identity
`N_{k,ιΦ} = ι_E ∘ N_{k,Φ}` in Milne's identity (b) (*Complex Multiplication*, Remark 1.24(b),
p.16): on `𝔸_ℚ`-points it is `TauCeti.CMType.reflexNormBaseChange_star_apply_complexConj`, and the
base change of adeles `𝔸_ℚ ⊗_ℚ E ≃ 𝔸_E` carries `id ⊗ ι_E` to the action of `ι_E`
(`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv_lTensor`).

## Main results

* `TauCeti.CMType.coe_idelicReflexNorm_star_apply`: `N_{k,ιΦ}(a) = ι_E(N_{k,Φ}(a))` on ideles.
* `TauCeti.CMType.idelicReflexNorm_star`: the same as an identity of homomorphisms
  `𝔸_kˣ → 𝔸_Eˣ`.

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

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {k : IntermediateField ℚ ℂ}
  [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The idelic reflex norm of the complementary type.** For an idele `a ∈ 𝔸_kˣ`,
`N_{k,ιΦ}(a)` is the image of `N_{k,Φ}(a)` under complex conjugation `ι_E` acting on `𝔸_E`. -/
theorem coe_idelicReflexNorm_star_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    ((star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) a : AdeleRing (𝓞 E) E) =
      adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        (Φ.idelicReflexNorm hk a) := by
  rw [coe_idelicReflexNorm_apply, coe_idelicReflexNorm_apply,
    reflexNormBaseChange_star_apply_complexConj Φ hk, AlgEquiv.ofCommRight_apply,
    AlgEquiv.ofCommRight_apply, ← adeleBaseChangeAlgEquiv_lTensor]
  congr 1
  induction Φ.reflexNormBaseChange hk (AdeleRing (𝓞 ℚ) ℚ) _ using TensorProduct.inductionOn with
  | tmul x r => simp [complexConjBaseChange_def]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- **The idelic reflex norm of the complementary type**, as homomorphisms `𝔸_kˣ → 𝔸_Eˣ`:
`N_{k,ιΦ} = ι_E ∘ N_{k,Φ}`. -/
theorem idelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) =
      (Units.map (adeleGaloisAction ℚ E
        ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom).comp
        (Φ.idelicReflexNorm hk) :=
  MonoidHom.ext fun a ↦ Units.ext (coe_idelicReflexNorm_star_apply Φ hk a)

end CMType

end TauCeti
