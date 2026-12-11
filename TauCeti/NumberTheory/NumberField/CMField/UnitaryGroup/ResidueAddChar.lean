/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.Algebra.Group.AddChar.Reduction

/-!
# The primitive additive character modulo an ideal

Let `E` be a CM field with Weil data `W`, `ψ₀` the self-dual character of the finite adeles `𝔸_f`
(`TauCeti.WeilData.selfDualAddChar`), `N` a nonzero ideal of `𝒪_E`, such as a modulus `𝔪`, and
`t` a finite idele representing `N`. Then `N Ô = t Ô`
(`IsDedekindDomain.FiniteAdeleRing.completedIdeal_eq_span_singleton`), and since `Ô` is self-dual
for `ψ₀`, the formula `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` defines a primitive additive character `ψ_N` of
the residue ring `Ô / N Ô`: for every nonzero `a`, the character `x ↦ ψ_N(a x)` is nontrivial.

## Main definitions

* `TauCeti.WeilData.residueAddChar`: the character `ψ_N` of `Ô / N Ô`.

## Main results

* `TauCeti.WeilData.exists_isPrimitive_addChar_quotient_completedIdeal`: a primitive character
  `ψ_N` of `Ô / N Ô` with `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` exists.
* `TauCeti.WeilData.residueAddChar_mk` and `TauCeti.WeilData.isPrimitive_residueAddChar`: the
  defining formula and the primitivity of `TauCeti.WeilData.residueAddChar`.

## References

The character follows `New.Modulus.exists_isPrimitive_addChar`, `New.Modulus.primAddChar`,
`New.Modulus.primAddChar_reduction` and `New.Modulus.isPrimitive_primAddChar` in
`grh/src/Lib/Weil/DualPair/Defs.lean` of
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/
(lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC). The source
reduces through a fixed map `Ô → 𝒪_E / 𝔪`; here the residues are taken in `Ô / 𝔪 Ô` directly.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped nonZeroDivisors

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {t : (FiniteAdeleRing (𝓞 E) E)ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)

include ht in
/-- **The primitive character modulo `N`.** For a finite idele `t` representing a nonzero ideal
`N` of `𝒪_E`, there is a primitive additive character `ψ_N` of `Ô / N Ô` with
`ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` for `x ∈ Ô`, where `ψ₀` is the self-dual character
`TauCeti.WeilData.selfDualAddChar`. -/
theorem exists_isPrimitive_addChar_quotient_completedIdeal :
    ∃ φ : AddChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E N) Circle, φ.IsPrimitive ∧
      ∀ x : integralAdeles (𝓞 E) E,
        φ (Ideal.Quotient.mk _ x) = W.selfDualAddChar ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) * x) :=
  exists_isPrimitive_addChar_apply_eq (O := (integralAdeles (𝓞 E) E).toSubring)
    (coe_mem_integralAdeles_of_toFractionalIdeal_eq hN ht) Ideal.Quotient.mk_surjective
    ((Ideal.mk_ker).trans (completedIdeal_eq_span_singleton hN ht))
    (W.forall_selfDualAddChar_mul_eq_one_iff ·)

/-- The primitive additive character `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` of `Ô / N Ô`, for a finite idele
`t` representing a nonzero ideal `N` of `𝒪_E` (`TauCeti.WeilData.residueAddChar_mk`,
`TauCeti.WeilData.isPrimitive_residueAddChar`). -/
def residueAddChar : AddChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E N) Circle :=
  (W.exists_isPrimitive_addChar_quotient_completedIdeal hN ht).choose

/-- The defining formula `ψ_N(x mod N Ô) = ψ₀(t⁻¹ x)` of `TauCeti.WeilData.residueAddChar`. -/
theorem residueAddChar_mk (x : integralAdeles (𝓞 E) E) :
    W.residueAddChar hN ht (Ideal.Quotient.mk _ x) =
      W.selfDualAddChar ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) * x) :=
  (W.exists_isPrimitive_addChar_quotient_completedIdeal hN ht).choose_spec.2 x

/-- The character `TauCeti.WeilData.residueAddChar` of `Ô / N Ô` is primitive: for every nonzero
`a`, the character `x ↦ ψ_N(a x)` is nontrivial. -/
theorem isPrimitive_residueAddChar : (W.residueAddChar hN ht).IsPrimitive :=
  (W.exists_isPrimitive_addChar_quotient_completedIdeal hN ht).choose_spec.1

end TauCeti.WeilData
