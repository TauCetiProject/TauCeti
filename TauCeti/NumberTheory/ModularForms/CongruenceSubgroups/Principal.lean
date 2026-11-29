/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card

/-!
# Principal congruence quotients, index formulas, and order obstructions

This file develops the quotient arithmetic, index formulas, and order obstructions for
`Γ(N) ≤ Γ₁(N) ≤ SL₂(ℤ)` (finite quotients for `N ≠ 0`, and infinite quotients at `N = 0` where
`ZMod 0 = ℤ`, `Γ(0) = ⊥`, and `Subgroup.index`, `Subgroup.relIndex`, and `Nat.card` return `0`
by Lean/Mathlib's infinite-cardinality convention):
* `CongruenceSubgroup.gamma1UpperRightHom` and `gamma1QuotientGammaEquiv`:
  `(Γ₁(N) ⧸ Γ(N)) ≃* Multiplicative (ZMod N)`, `(Gamma N).relIndex (Gamma1 N) = N` (`0` for
  infinite index at `N = 0`), and `(Gamma N).index = Nat.card (ZMod N) * (Gamma1 N).index`.
* Prime, prime-power, prime-factorization, and cleared Euler-product formulas for `(Gamma N).index`.
* Order obstructions in `SL₂(ℤ)`: if `Γ(N) ≤ Δ`, then `Δ.index ∣ Nat.card SL(2, ZMod N)` and
  `Nat.card (SL(2, ℤ) ⧸ Δ.normalCore) ∣ Nat.card SL(2, ZMod N)`, via the canonical surjective
  reduction `CongruenceSubgroup.slZModToQuotientNormalCore` (finite-order divisibility for
  `N ≠ 0`, and trivial `ℕ`-divisibility `∣ 0` at `N = 0`).

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, GTM 228, Springer, 2005, §1.2.
* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton, 1971,
  §1.6.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups

namespace CongruenceSubgroup

attribute [local instance] Gamma_normal

/-! ### Principal quotients and `Γ₁(N) ⧸ Γ(N) ≃* Multiplicative (ZMod N)` -/

/-- The upper-right-entry homomorphism `Γ₁(N) →* Multiplicative (ZMod N)` sending `γ` to
`Multiplicative.ofAdd (γ 0 1 : ZMod N)`. Since matrices in `Γ₁(N)` are congruent to `!![1, *; 0, 1]`
modulo `N`, matrix multiplication adds their upper-right entries modulo `N`. -/
def gamma1UpperRightHom (N : ℕ) : Gamma1 N →* Multiplicative (ZMod N) where
  toFun g := Multiplicative.ofAdd (g.val 0 1 : ZMod N)
  map_one' := by simp
  map_mul' := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ by
    obtain ⟨hA00, -, -⟩ := (Gamma1_mem N A).mp hA
    obtain ⟨-, hB11, -⟩ := (Gamma1_mem N B).mp hB
    rw [← ofAdd_add]
    congr 1
    simp only [Subgroup.coe_mul, coe_mul, (Matrix.two_mul_expl A.val B.val).2.1, Int.cast_add,
      Int.cast_mul, hA00, hB11, one_mul, mul_one]
    exact add_comm _ _

/-- Evaluation formula for `gamma1UpperRightHom`. -/
theorem gamma1UpperRightHom_apply (N : ℕ) (g : Gamma1 N) :
    gamma1UpperRightHom N g = Multiplicative.ofAdd (g.val 0 1 : ZMod N) := (rfl)

/-- Converting the value of `gamma1UpperRightHom N g` back to `ZMod N` yields the upper-right
entry `g 0 1` modulo `N`. -/
@[simp]
theorem toAdd_gamma1UpperRightHom_apply (N : ℕ) (g : Gamma1 N) :
    Multiplicative.toAdd (gamma1UpperRightHom N g) = (g.val 0 1 : ZMod N) := by
  rw [gamma1UpperRightHom_apply, toAdd_ofAdd]

/-- Powers of the translation matrix `ModularGroup.T` witness surjectivity of
`gamma1UpperRightHom N` at every level `N : ℕ`. -/
theorem gamma1UpperRightHom_surjective (N : ℕ) :
    Function.Surjective (gamma1UpperRightHom N) := fun x ↦ by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  exact ⟨⟨ModularGroup.T ^ z, T_zpow_mem_Gamma1 N z⟩,
    Multiplicative.toAdd.injective (by simp [ModularGroup.coe_T_zpow, hz])⟩

/-- Inside `Γ₁(N)`, the kernel of the upper-right entry modulo `N` is `Γ(N)`. -/
theorem ker_gamma1UpperRightHom (N : ℕ) :
    (gamma1UpperRightHom N).ker = (Gamma N).subgroupOf (Gamma1 N) := by
  ext ⟨A, hA⟩
  obtain ⟨hA00, hA11, hA10⟩ := (Gamma1_mem N A).mp hA
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Gamma_mem,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_gamma1UpperRightHom_apply, toAdd_one]
  exact ⟨fun hA01 ↦ ⟨hA00, hA01, hA10, hA11⟩, fun h ↦ h.2.1⟩

/-- **Canonical isomorphism `(Γ₁(N) ⧸ Γ(N)) ≃* Multiplicative (ZMod N)`.** -/
noncomputable def gamma1QuotientGammaEquiv (N : ℕ) :
    (Gamma1 N ⧸ (Gamma N).subgroupOf (Gamma1 N)) ≃* Multiplicative (ZMod N) :=
  QuotientGroup.liftEquiv ((Gamma N).subgroupOf (Gamma1 N))
    (gamma1UpperRightHom_surjective N) (ker_gamma1UpperRightHom N).symm

/-- `gamma1QuotientGammaEquiv N` evaluates on coset representatives via `gamma1UpperRightHom N`. -/
@[simp]
theorem gamma1QuotientGammaEquiv_mk (N : ℕ) (g : Gamma1 N) :
    gamma1QuotientGammaEquiv N (QuotientGroup.mk g) = gamma1UpperRightHom N g :=
  QuotientGroup.liftEquiv_mk _ _ _ g

/-! ### Relative and global index formulas for `Γ(N)` -/

/-- At every level `N : ℕ`, `(Gamma N).relIndex (Gamma1 N) = N`. For `N ≠ 0` this is the finite
relative index `[Γ₁(N) : Γ(N)]`; at `N = 0` (`Γ₁(0) ⧸ Γ(0) ≃* Multiplicative ℤ` is infinite), the
value `0` reflects Lean/Mathlib's `Subgroup.relIndex` / `Nat.card` convention for infinite
index. -/
theorem Gamma_relIndex_Gamma1 (N : ℕ) :
    (Gamma N).relIndex (Gamma1 N) = N := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    Nat.card_congr (gamma1QuotientGammaEquiv N).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Tower relation `(Gamma N).index = Nat.card (ZMod N) * (Gamma1 N).index`, valid at every level
`N : ℕ` (for `N ≠ 0` this relates finite indices; at `N = 0` both sides are `0` by the infinite
index/cardinality convention). -/
theorem index_Gamma_eq_card_zmod_mul_Gamma1_index (N : ℕ) :
    (Gamma N).index = Nat.card (ZMod N) * (Gamma1 N).index := by
  rw [← Subgroup.relIndex_mul_index (Gamma_le_Gamma1 N), Gamma_relIndex_Gamma1, Nat.card_zmod]

/-- For a prime `p`, `[SL₂(ℤ) : Γ(p)] = p(p² - 1)`. -/
theorem index_Gamma_prime {p : ℕ} (hp : p.Prime) :
    (Gamma p).index = p * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [index_Gamma, TauCeti.natCard_SL_fin_two_zmod]

/-- For a prime `p` and `1 ≤ k`, `[SL₂(ℤ) : Γ(p^k)] = p^{3k - 2}(p² - 1)`. -/
theorem index_Gamma_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (Gamma (p ^ k)).index = p ^ (3 * k - 2) * (p ^ 2 - 1) := by
  rw [index_Gamma, TauCeti.natCard_SL_fin_two_zmod_prime_pow hp hk]

/-- For `N ≠ 0`, `[SL₂(ℤ) : Γ(N)] = ∏_{p^k ∥ N} p^{3k - 2}(p² - 1)`. -/
theorem index_Gamma_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    (Gamma N).index = N.factorization.prod fun p k ↦ p ^ (3 * k - 2) * (p ^ 2 - 1) := by
  rw [index_Gamma, Matrix.natCard_SL_zmod_eq_prod_factorization hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ N.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [← Matrix.natCard_SL_zmod_pow (by omega),
    TauCeti.natCard_SL_fin_two_zmod_prime_pow hp' hk]

/-- **Cleared Euler product for `(Gamma N).index`** (valid for every `N : ℕ`):
`(Gamma N).index * ∏ p ∈ N.primeFactors, p ^ 2 = N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1)`
(for `N ≠ 0` this gives the finite index `[SL₂(ℤ) : Γ(N)]`; at `N = 0` both sides are `0` since
`Γ(0) = ⊥` has infinite index). -/
theorem index_Gamma_mul_prod_primeFactors_sq (N : ℕ) :
    (Gamma N).index * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rw [index_Gamma, TauCeti.natCard_SL_fin_two_zmod_mul_prod_primeFactors]

/-! ### Order obstructions in `SL₂(ℤ)` -/

/-- If `Γ(N) ≤ Δ`, then `Δ.index ∣ Nat.card SL(2, ZMod N)`. For `N ≠ 0`, `SL(2, ZMod N)` is
finite and this is finite-order divisibility `[SL₂(ℤ) : Δ] ∣ |SL₂(ℤ/Nℤ)|`; at `N = 0`
(`ZMod 0 = ℤ`), `Nat.card SL(2, ZMod 0) = 0` because `SL₂(ℤ)` is infinite, so the `ℕ`-divisibility
holds trivially. -/
theorem index_dvd_natCard_SL_zmod_of_Gamma_le {N : ℕ} {Δ : Subgroup SL(2, ℤ)} (h : Gamma N ≤ Δ) :
    Δ.index ∣ Nat.card SL(2, ZMod N) := by
  rw [← index_Gamma]; exact Subgroup.index_dvd_of_le h

/-- When `Γ(N) ≤ Δ`, the canonical surjective homomorphism `SL₂(ℤ/Nℤ) →* SL₂(ℤ) ⧸ Δ.normalCore`
obtained by composing `(quotientGammaEquiv N).symm` with the canonical projection
`SL₂(ℤ) ⧸ Γ(N) →* SL₂(ℤ) ⧸ Δ.normalCore` induced by `Γ(N) ≤ Δ.normalCore`. -/
noncomputable def slZModToQuotientNormalCore {N : ℕ} {Δ : Subgroup SL(2, ℤ)} (h : Gamma N ≤ Δ) :
    SL(2, ZMod N) →* SL(2, ℤ) ⧸ Δ.normalCore :=
  (TauCeti.QuotientGroup.mapOfLE (Subgroup.normal_le_normalCore.mpr h)).comp
    (quotientGammaEquiv N).symm.toMonoidHom

/-- Evaluation of `slZModToQuotientNormalCore` on reductions of integer matrices. -/
@[simp]
theorem slZModToQuotientNormalCore_map_intCast {N : ℕ} {Δ : Subgroup SL(2, ℤ)} (h : Gamma N ≤ Δ)
    (γ : SL(2, ℤ)) :
    slZModToQuotientNormalCore h (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) =
      QuotientGroup.mk γ := by
  rw [slZModToQuotientNormalCore, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← quotientGammaEquiv_mk, MulEquiv.symm_apply_apply, TauCeti.QuotientGroup.mapOfLE_mk]

/-- The canonical reduction homomorphism `SL₂(ℤ/Nℤ) →* SL₂(ℤ) ⧸ Δ.normalCore` is surjective. -/
theorem slZModToQuotientNormalCore_surjective {N : ℕ} {Δ : Subgroup SL(2, ℤ)} (h : Gamma N ≤ Δ) :
    Function.Surjective (slZModToQuotientNormalCore h) :=
  (TauCeti.QuotientGroup.mapOfLE_surjective _).comp (quotientGammaEquiv N).symm.surjective

/-- **Order obstruction in `SL₂(ℤ)`:** if `Γ(N) ≤ Δ`, then
`Nat.card (SL(2, ℤ) ⧸ Δ.normalCore) ∣ Nat.card SL(2, ZMod N)`. For `N ≠ 0`, `SL(2, ZMod N)` is
finite and this is divisibility of finite group orders; at `N = 0` (`ZMod 0 = ℤ`),
`Nat.card SL(2, ZMod 0) = 0` because `SL₂(ℤ)` is infinite, so the `ℕ`-divisibility holds
trivially. -/
theorem card_quotient_normalCore_dvd_of_Gamma_le {N : ℕ} {Δ : Subgroup SL(2, ℤ)}
    (h : Gamma N ≤ Δ) :
    Nat.card (SL(2, ℤ) ⧸ Δ.normalCore) ∣ Nat.card SL(2, ZMod N) :=
  Subgroup.card_dvd_of_surjective (slZModToQuotientNormalCore_surjective h)

end CongruenceSubgroup
