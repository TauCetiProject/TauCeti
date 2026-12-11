/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.AddChar.Residue

/-!
# The primitive additive character modulo an ideal for Weil data

Let `E` be a CM field with Weil data `W`, `ψ₀` the self-dual character of the finite adeles
(`TauCeti.WeilData.selfDualAddChar`), `N` a nonzero ideal of `𝒪_E` and `t` a finite idele
representing `N`. Since `Ô` is self-dual for `ψ₀`, the formula `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)`
defines a primitive additive character of `Ô / N Ô`
(`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`).

## Main declarations

* `TauCeti.WeilData.residueAddChar`: the character `ψ_N` of `Ô / N Ô`, with its formula
  `residueAddChar_mk`, primitivity `isPrimitive_residueAddChar` and uniqueness
  `eq_residueAddChar`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {t : (FiniteAdeleRing (𝓞 E) E)ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)

/-- The primitive additive character `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` of `Ô / N Ô`, for the self-dual
character `ψ₀` of `W` and a finite idele `t` representing a nonzero ideal `N` of `𝒪_E`
(`TauCeti.WeilData.residueAddChar_mk`, `TauCeti.WeilData.isPrimitive_residueAddChar`). -/
def residueAddChar : AddChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E N) Circle :=
  completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff hN ht

/-- The defining formula `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` of `TauCeti.WeilData.residueAddChar`. -/
@[simp]
theorem residueAddChar_mk (x : integralAdeles (𝓞 E) E) :
    W.residueAddChar hN ht (Ideal.Quotient.mk _ x) =
      W.selfDualAddChar ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) * x) :=
  completedIdealAddChar_mk _ _ hN ht x

/-- The character `TauCeti.WeilData.residueAddChar` of `Ô / N Ô` is primitive: for every nonzero
`a`, the character `x ↦ ψ_N(a x)` is nontrivial. -/
theorem isPrimitive_residueAddChar : (W.residueAddChar hN ht).IsPrimitive :=
  isPrimitive_completedIdealAddChar _ _ hN ht

/-- Any character of `Ô / N Ô` with the defining formula of `residueAddChar` equals it. -/
theorem eq_residueAddChar {φ : AddChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E N) Circle}
    (hφ : ∀ x : integralAdeles (𝓞 E) E,
      φ (Ideal.Quotient.mk _ x) = W.selfDualAddChar ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) * x)) :
    φ = W.residueAddChar hN ht :=
  eq_completedIdealAddChar _ _ hN ht hφ

end TauCeti.WeilData
