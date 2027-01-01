/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LocallyAnalyticRepresentations.Weights
import TauCeti.Algebra.BigOperators.ZPow

/-!
# The central character of the locally algebraic principal series of `GL_n`

Let `L` be a finite extension of `ℚ_p`, `E` a coefficient field receiving all `[L : ℚ_p]`
embeddings `σ : L → E`, `φ = (φ_i)` a tuple of characters of `Lˣ` and `h = (h_{i,σ})` a tuple of
Hodge–Tate–Sen weights, with `λ = h - θ` (`TauCeti.shiftedWeight`). Ding attaches to `(φ, h)` the
character of `Lˣ`

```text
χ_D = z^{|λ|} |·|_L^N ∏_i φ_i,       |λ|_σ = ∑_i λ_{i,σ},   N = n(n-1)/2
```

(`TauCeti.principalSeriesCentralCharacter`), where `|λ|` is a tuple indexed by the embeddings,
not a single integer. The definition and the character identities below hold for arbitrary `φ`
and `h`. The representation theory needs Ding's standing assumptions: the `φ_i` are smooth
(locally constant) characters, they are generic (`φ_i φ_j⁻¹ ∉ {1, |·|_L}` for `i ≠ j`), and `h` is
strictly dominant (`h_{1,σ} > ⋯ > h_{n,σ}` for every `σ`), so that `λ` is dominant. Under them,
the locally analytic principal series attached to `(φ, h)` is induced from the character
`φ η z^λ` of the diagonal torus, and the centre `Lˣ` of `GL_n(L)` sits in the torus as the scalar
matrices. This file proves, at the level of characters, that the restriction of `φ η z^λ` to the
centre is `χ_D` (`TauCeti.principalSeriesCentralCharacter_eq_prod`): this is why, under these
assumptions, `χ_D` is the central character of the locally algebraic representation `π_alg(φ, h)`,
which is not itself constructed here. The character `χ_D` does not depend on the order of the `φ_i`
(`TauCeti.principalSeriesCentralCharacter_comp_perm`).

Let `D` be a crystabelline `(φ, Γ)`-module in Ding's class `ΦΓ_nc(φ, h)`: its smooth parameters are
`φ`, its weights are `h`, and all its refinements are noncritical. Then each refinement `w ∈ S_n`
gives a triangulation of `D` with graded parameters `φ_{w⁻¹(i)} z^{h_i}` (at a critical refinement
the weights can occur in a different order), and the parameter of the rank-one module `det D` is
the product of these. The character identity proved here needs no such module: for arbitrary `φ`
and `h`, that product is the same for every permutation `w` and equals

```text
χ_D ε^{-N} = z^{∑_i h_i} ∏_i φ_i,        ε = N_{L/ℚ_p} · |·|_L
```

(`TauCeti.principalSeriesCentralCharacter_mul_inv_pow_eq_prod`): at each embedding the exponent is
`|λ|_σ - N = ∑_i h_{i,σ}`. The identity needs `E` to receive all embeddings of `L`, so that the
norm is the algebraic character with every exponent `1`.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1, §3.1.2 and the paragraph before Proposition 3.26.
-/

public section

noncomputable section

namespace TauCeti

open Equiv (Perm)

section Character

variable {p : ℕ} [Fact p.Prime] {L E : Type*} [Ring L] [Algebra ℚ_[p] L] [CommRing E]
  [Algebra ℚ_[p] E] [Fintype (L →ₐ[ℚ_[p]] E)] {n : ℕ}

/-- **Ding's character `χ_D = z^{|λ|} |·|_L^N ∏_i φ_i`** of `Lˣ` attached to characters
`φ = (φ_i)` of `Lˣ` and weights `h = (h_{i,σ})`. Here `λ = h - θ` is `TauCeti.shiftedWeight h`,
`|λ|_σ = ∑_i λ_{i,σ}` is the weight sum at the embedding `σ`, `|·|_L` is
`TauCeti.normAbsCharacter` and `N = n(n-1)/2`. It is the restriction of the torus character
`φ η z^λ` to the centre (`TauCeti.principalSeriesCentralCharacter_eq_prod`). -/
def principalSeriesCentralCharacter (φ : Fin n → Lˣ →* Eˣ) (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) :
    Lˣ →* Eˣ :=
  algebraicCharacter ℚ_[p] L E (∑ i, shiftedWeight h i) * normAbsCharacter p L E ^ n.choose 2 *
    ∏ i, φ i

/-- `χ_D = z^{|λ|} |·|_L^N ∏_i φ_i`. -/
theorem principalSeriesCentralCharacter_def (φ : Fin n → Lˣ →* Eˣ)
    (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) :
    principalSeriesCentralCharacter φ h =
      algebraicCharacter ℚ_[p] L E (∑ i, shiftedWeight h i) *
        normAbsCharacter p L E ^ n.choose 2 * ∏ i, φ i :=
  (rfl)

/-- `χ_D(x) = z^{|λ|}(x) |x|_L^N ∏_i φ_i(x)`. -/
theorem principalSeriesCentralCharacter_apply (φ : Fin n → Lˣ →* Eˣ)
    (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) (x : Lˣ) :
    principalSeriesCentralCharacter φ h x =
      algebraicCharacter ℚ_[p] L E (∑ i, shiftedWeight h i) x *
        normAbsCharacter p L E x ^ n.choose 2 * ∏ i, φ i x := by
  rw [principalSeriesCentralCharacter_def, mul_apply, mul_apply, pow_apply, prod_apply]

/-- **`χ_D` is the central character of `φ η z^λ`.** The product over `i` of the characters
`φ_i η_i z^{λ_i}`, which is the torus character `φ η z^λ` evaluated at the scalar matrices, is
`χ_D`. -/
theorem principalSeriesCentralCharacter_eq_prod (φ : Fin n → Lˣ →* Eˣ)
    (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) :
    principalSeriesCentralCharacter φ h =
      ∏ i, φ i * principalSeriesTwist p L E n i *
        algebraicCharacter ℚ_[p] L E (shiftedWeight h i) := by
  rw [principalSeriesCentralCharacter_def, algebraicCharacter_sum, ← prod_principalSeriesTwist]
  -- Compare values in the commutative group `Eˣ`: the multiplication and powers of `Lˣ →* Eˣ`
  -- are the pointwise ones, on which generic monoid lemmas do not rewrite.
  refine MonoidHom.ext fun x ↦ ?_
  simp only [mul_apply, prod_apply, Finset.prod_mul_distrib]
  ac_rfl

/-- Permuting the characters `φ_i` does not change `χ_D`. -/
@[simp]
theorem principalSeriesCentralCharacter_comp_perm (φ : Fin n → Lˣ →* Eˣ)
    (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) (w : Perm (Fin n)) :
    principalSeriesCentralCharacter (φ ∘ ⇑w) h = principalSeriesCentralCharacter φ h := by
  simp only [principalSeriesCentralCharacter_def, Function.comp_apply, Equiv.prod_comp w φ]

/-- Twisting every `φ_i` by the same character `χ` twists `χ_D` by `χ ^ n`, the restriction of
`χ ∘ det` to the centre. -/
theorem principalSeriesCentralCharacter_mul_const (φ : Fin n → Lˣ →* Eˣ)
    (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) (χ : Lˣ →* Eˣ) :
    principalSeriesCentralCharacter (fun i ↦ φ i * χ) h =
      principalSeriesCentralCharacter φ h * χ ^ n := by
  refine MonoidHom.ext fun x ↦ ?_
  simp only [principalSeriesCentralCharacter_apply, mul_apply, pow_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- In rank one, `χ_D = φ_1 z^{h_1}`. -/
@[simp]
theorem principalSeriesCentralCharacter_fin_one (φ : Fin 1 → Lˣ →* Eˣ)
    (h : Fin 1 → (L →ₐ[ℚ_[p]] E) → ℤ) :
    principalSeriesCentralCharacter φ h = φ 0 * algebraicCharacter ℚ_[p] L E (h 0) := by
  have hw : shiftedWeight h 0 = h 0 := funext fun σ ↦ by simp
  refine MonoidHom.ext fun x ↦ ?_
  simp [principalSeriesCentralCharacter_apply, hw, mul_comm]

end Character

section Determinant

variable {p : ℕ} [Fact p.Prime] {L E : Type*} [Field L] [Algebra ℚ_[p] L] [Field E]
  [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] L] [Fintype (L →ₐ[ℚ_[p]] E)] {n : ℕ}

/-- **`χ_D ε^{-N}` is the product of the noncritical refinement parameters.** If `E` receives all
`[L : ℚ_p]` embeddings of `L`, then for every permutation `w ∈ S_n` the product of the
characters `φ_{w⁻¹(i)} z^{h_i}` is `χ_D ε^{-N}`, with `ε = N_{L/ℚ_p} · |·|_L` and
`N = n(n-1)/2`. Equivalently `χ_D ε^{-N} = z^{∑_i h_i} ∏_i φ_i`: at each embedding `σ` the
exponent `|λ|_σ - N` is `∑_i h_{i,σ}`. For a `(φ, Γ)`-module triangulated by these parameters,
the product is the parameter of its determinant. -/
theorem principalSeriesCentralCharacter_mul_inv_pow_eq_prod
    (hE : Fintype.card (L →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] L)
    (φ : Fin n → Lˣ →* Eˣ) (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) (w : Perm (Fin n)) :
    principalSeriesCentralCharacter φ h * (normUnitPartCharacter p L E)⁻¹ ^ n.choose 2 =
      ∏ i, φ (w⁻¹ i) * algebraicCharacter ℚ_[p] L E (h i) := by
  -- Rewrite each factor `η_i z^{λ_i}` as `z^{h_i} (ε⁻¹) ^ θ_i`, then compare values in `Eˣ`.
  have hη (i : Fin n) (x : Lˣ) :
      principalSeriesTwist p L E n i x * algebraicCharacter ℚ_[p] L E (shiftedWeight h i) x =
        algebraicCharacter ℚ_[p] L E (h i) x *
          (normUnitPartCharacter p L E x)⁻¹ ^ weightShift n i := by
    simpa only [mul_apply, pow_apply, inv_apply] using
      DFunLike.congr_fun (principalSeriesTwist_mul_algebraicCharacter_shiftedWeight hE h i) x
  refine MonoidHom.ext fun x ↦ ?_
  simp only [principalSeriesCentralCharacter_eq_prod, mul_apply, prod_apply, pow_apply, inv_apply,
    mul_assoc, hη]
  simp only [Finset.prod_mul_distrib, Finset.prod_zpow_eq_zpow_sum, sum_weightShift, zpow_neg,
    zpow_natCast, mul_assoc, inv_mul_cancel, mul_one]
  rw [Equiv.prod_comp w⁻¹ fun i ↦ φ i x]

end Determinant

end TauCeti
