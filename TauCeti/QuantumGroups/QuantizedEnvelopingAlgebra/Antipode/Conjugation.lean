/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# The square of the antipode as conjugation by a toral element

The square of the antipode of `U_q(D)` multiplies `Eᵢ` by `qᵢ⁻²` and `Fᵢ` by `qᵢ²`, where
`qᵢ = q^(dᵢ)`. Conjugation by `K_(-y)` multiplies them by `q^(-⟨αᵢ, y⟩)` and `q^⟨αᵢ, y⟩`. So the two
automorphisms agree if `q^⟨αᵢ, y⟩ = qᵢ²` for all `i`, and for `q ≠ 0` only then. For every `q` this
holds if `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, in particular if `y` represents `2ρ`
(`TauCeti.CartanDatum.IsTwoRho`).

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.antipodeSqEquiv_eq_conjK`: `S²(x) = K_(-y) x K_y` if
  `q^⟨αᵢ, y⟩ = qᵢ²` for all `i`.
* `TauCeti.QuantizedEnvelopingAlgebra.antipodeSqEquiv_eq_conjK_of_pairing_root`: this holds for
  every `q` if `⟨αᵢ, y⟩ = 2dᵢ` for all `i`.
* `TauCeti.QuantizedEnvelopingAlgebra.antipodeSqEquiv_eq_conjK_iff`: for `q ≠ 0` the condition
  `q^⟨αᵢ, y⟩ = qᵢ²` is necessary.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996, Ch. 4.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y)

/-- If `q^⟨αᵢ, y⟩ = qᵢ²` for all `i`, where `qᵢ = q^(dᵢ)`, then the square of the antipode of
`U_q(D)` is conjugation by `K_(-y)`. -/
theorem antipodeSqEquiv_eq_conjK (q : K) {y : Y}
    (hy : ∀ i, q ^ D.pairing (D.root i) y = (q ^ D.symmetrizer i) ^ 2) :
    antipodeSqEquiv D q = conjK D q (-y) := by
  have h : (antipodeSqEquiv D q).toAlgHom = (conjK D q (-y)).toAlgHom := by
    apply hom_ext <;> intro a
    · rw [AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, antipodeSqEquiv_e, conjK_apply,
        k_mul_e_mul_k_neg, map_neg, zpow_neg, hy, inv_pow]
    · rw [AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, antipodeSqEquiv_f, conjK_apply,
        k_mul_f_mul_k_neg, map_neg, neg_neg, hy]
    · simp
  exact AlgEquiv.coe_toAlgHom_injective h

/-- If `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, for instance if `y` represents `2ρ`, then the square of the
antipode of `U_q(D)` is conjugation by `K_(-y)`, for every `q`. -/
theorem antipodeSqEquiv_eq_conjK_of_pairing_root (q : K) {y : Y}
    (hy : ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i) :
    antipodeSqEquiv D q = conjK D q (-y) :=
  antipodeSqEquiv_eq_conjK D q fun i => by
    rw [hy, mul_comm, zpow_mul, zpow_natCast, zpow_ofNat]

/-- For `q ≠ 0`, the square of the antipode of `U_q(D)` is conjugation by `K_(-y)` if and only if
`q^⟨αᵢ, y⟩ = qᵢ²` for all `i`, where `qᵢ = q^(dᵢ)`. -/
theorem antipodeSqEquiv_eq_conjK_iff {q : K} (hq : q ≠ 0) {y : Y} :
    antipodeSqEquiv D q = conjK D q (-y) ↔
      ∀ i, q ^ D.pairing (D.root i) y = (q ^ D.symmetrizer i) ^ 2 := by
  refine ⟨fun h i => ?_, antipodeSqEquiv_eq_conjK D q⟩
  have hi := DFunLike.congr_fun h (f D q i)
  rw [antipodeSqEquiv_f, conjK_apply, k_mul_f_mul_k_neg, map_neg, neg_neg] at hi
  exact (smul_left_injective K (f_ne_zero D hq i) hi).symm

end TauCeti.QuantizedEnvelopingAlgebra
