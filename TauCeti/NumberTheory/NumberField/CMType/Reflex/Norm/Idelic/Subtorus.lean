/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IdelicSubtorus
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.ComplexConj
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Star.Basic

/-!
# The idelic reflex norm factors through the subtorus `x ι_E(x) ∈ 𝔾_m`

Let `Φ` be a CM type on a CM field `E` with complex conjugation `ι_E`, and `k ⊆ ℂ` a number field
containing the reflex field. On ideles `a ∈ 𝔸_kˣ` the idelic reflex norm satisfies

`N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = N_{k/ℚ}(a)`,

where `ι_E` acts on `𝔸_E` through the action of `Aut(E/ℚ)` on the adeles and the right side is
the idele norm `N_{k/ℚ}(a) ∈ 𝔸_ℚˣ` read in `𝔸_Eˣ`. This is Milne's identity (b) on ideles
(*Complex Multiplication*, Remark 1.24(b), p.16): it combines
`N_{k,Φ}(a) · N_{k,ιΦ}(a) = N_{k/ℚ}(a)`
(`TauCeti.CMType.idelicReflexNorm_mul_idelicReflexNorm_star`) with `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}`
(`TauCeti.CMType.coe_idelicReflexNorm_star_apply`). Hence `N_{k,Φ}` takes values in the idelic
points `TauCeti.GlobalNumberFields.ideleCMSubtorus E` of the subtorus `x ι_E(x) ∈ 𝔾_m` of
`Res_{E/ℚ} 𝔾_m`.

## Main definitions

* `TauCeti.CMType.idelicReflexNormSubtorus Φ hk`: the idelic reflex norm `N_{k,Φ}` with values
  in `ideleCMSubtorus E`.

## Main results

* `TauCeti.CMType.coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm`:
  `N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = N_{k/ℚ}(a)` on ideles.
* `TauCeti.CMType.idelicReflexNorm_mem_ideleCMSubtorus`: the idelic reflex norm takes values in
  the subtorus.
* `TauCeti.CMType.subtype_comp_idelicReflexNormSubtorus`: the factorization of `N_{k,Φ}` through
  the subtorus.

## References

* J. S. Milne, *Complex Multiplication*, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {k : IntermediateField ℚ ℂ}
  [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **Milne's identity (b) on ideles.** For an idele `a ∈ 𝔸_kˣ`,
`N_{k,Φ}(a) · ι_E(N_{k,Φ}(a))` is the idele norm `N_{k/ℚ}(a) ∈ 𝔸_ℚˣ`, extended to `𝔸_E`. -/
theorem coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E) *
        adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
          (Φ.idelicReflexNorm hk a) =
      ideleExtension ℚ E (ideleNormMap ℚ k a) := by
  rw [← coe_idelicReflexNorm_star_apply, ← Units.val_mul,
    idelicReflexNorm_mul_idelicReflexNorm_star]

/-- **The idelic reflex norm lies in the subtorus `x ι_E(x) ∈ 𝔾_m`.** For an idele `a ∈ 𝔸_kˣ`,
`N_{k,Φ}(a)` lies in `ideleCMSubtorus E`. -/
theorem idelicReflexNorm_mem_ideleCMSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) : Φ.idelicReflexNorm hk a ∈ ideleCMSubtorus E :=
  mem_ideleCMSubtorus.2
    ⟨ideleNormMap ℚ k a, coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm Φ hk a⟩

/-- **The idelic reflex norm factors through the subtorus `x ι_E(x) ∈ 𝔾_m`.** The idelic reflex
norm `N_{k,Φ} : 𝔸_kˣ → 𝔸_Eˣ` with values in the idelic points `ideleCMSubtorus E` of the
subtorus of `Res_{E/ℚ} 𝔾_m`. -/
def idelicReflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    IdeleGroup (𝓞 k) k →* ideleCMSubtorus E :=
  (Φ.idelicReflexNorm hk).codRestrict _ (idelicReflexNorm_mem_ideleCMSubtorus Φ hk)

/-- The idelic reflex norm with values in the subtorus, followed by the inclusion into `𝔸_Eˣ`, is
the idelic reflex norm `N_{k,Φ}`. -/
@[simp]
theorem coe_idelicReflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNormSubtorus hk a : IdeleGroup (𝓞 E) E) = Φ.idelicReflexNorm hk a :=
  (rfl)

/-- The idelic reflex norm with values in the subtorus, composed with the inclusion of the
subtorus, is `TauCeti.CMType.idelicReflexNorm`. -/
@[simp]
theorem subtype_comp_idelicReflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (ideleCMSubtorus E).subtype.comp (Φ.idelicReflexNormSubtorus hk) = Φ.idelicReflexNorm hk :=
  (rfl)

end CMType

end TauCeti
