/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SignedQuotient
public import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.SignedQuotient

/-!
# The projective principal congruence quotient `PSL₂(ℤ) ⧸ GammaProjective N`

The principal congruence subgroup `Γ(N)` does not contain `-I` for `N ≥ 3`, so its projective
image `GammaProjective N` has half its index: the quotient `PSL₂(ℤ) ⧸ GammaProjective N` is
canonically isomorphic to the signed quotient
`TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) = SL₂(ℤ/Nℤ) ⧸ {±I}`. This quotient is finite for
`N ≠ 0` (of order `|SL₂(ℤ/Nℤ)| / 2` for `N ≥ 3`, and `1`, `6` at `N = 1, 2`; at `N = 3` the two
indices are `24` and `12`), whereas at `N = 0` we have `GammaProjective 0 = ⊥` and `ZMod 0 = ℤ`,
so both sides are infinite (`PSL₂(ℤ)`) and `Nat.card` / `Subgroup.index` return `0` by convention.
The projective index of `Γ(N)` is the index of `GammaProjective N`
(`TauCeti.CongruenceSubgroup.projectiveIndex_Gamma`), so it is `12` at `N = 3`
(`TauCeti.CongruenceSubgroup.projectiveIndex_Gamma_three`) and `(N³/2) ∏_{p ∣ N} (1 - 1/p²)` for
`N ≥ 3` (`TauCeti.CongruenceSubgroup.projectiveIndex_Gamma_eq_mul_prod`); and `[±Γ(N) : Γ(N)] = 2`
whenever `N ∤ 2` (`TauCeti.CongruenceSubgroup.relIndex_adjoinNegOne_Gamma_eq_two`), in particular at
`N = 3` (`TauCeti.CongruenceSubgroup.relIndex_adjoinNegOne_Gamma_three`).

This module also records the order obstruction on the monodromy / normal-core quotient in `PSL₂(ℤ)`:
if `Γ(N) ≤ Γ.liftSL` (equivalently `GammaProjective N ≤ Γ`), then `|PSL₂(ℤ) ⧸ Γ.normalCore|`
divides `Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)) = (GammaProjective N).index`,
via the canonical surjection `TauCeti.CongruenceSubgroup.signedQuotientToQuotientNormalCore`. For
`N ≠ 0` this expresses finite-order divisibility; at `N = 0` (`GammaProjective 0 = ⊥`,
`ZMod 0 = ℤ`), the signed source quotient is infinite (`PSL₂(ℤ)`), so the right-hand `Nat.card` is
`0` and `ℕ`-divisibility holds trivially.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §1.2 (the index of `Γ(N)` and of `±Γ(N)`).
-/

public section

open scoped MatrixGroups

namespace TauCeti.CongruenceSubgroup

/-! ### Signed quotient `PSL₂(ℤ) ⧸ GammaProjective N ≃* SL₂(ℤ/Nℤ) ⧸ {±I}` and indices -/

/-- Reduction modulo `N` descended from `PSL₂(ℤ)` to the signed quotient
`TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) = SL₂(ℤ/Nℤ) ⧸ {±I}`. -/
noncomputable def psl2zToSignedQuotient (N : ℕ) :
    PSL(2, ℤ) →* TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) :=
  (TauCeti.Matrix.SignedQuotient.map (Int.castRingHom (ZMod N))).comp
    (TauCeti.Matrix.SignedQuotient.equivPSL ℤ).symm.toMonoidHom

/-- `psl2zToSignedQuotient N` evaluates on coset representatives by entrywise reduction modulo `N`.
-/
@[simp]
theorem psl2zToSignedQuotient_mk (N : ℕ) (g : SL(2, ℤ)) :
    psl2zToSignedQuotient N (QuotientGroup.mk g) =
      QuotientGroup.mk (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g) := by
  rw [psl2zToSignedQuotient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.Matrix.SignedQuotient.equivPSL_symm_mk, TauCeti.Matrix.SignedQuotient.map_mk]

/-- By strong approximation for `SL₂(ℤ)`, `psl2zToSignedQuotient N` is surjective at every level. -/
theorem psl2zToSignedQuotient_surjective (N : ℕ) :
    Function.Surjective (psl2zToSignedQuotient N) :=
  (TauCeti.Matrix.SignedQuotient.map_surjective
    Matrix.SpecialLinearGroup.map_intCast_zmod_surjective).comp
    (TauCeti.Matrix.SignedQuotient.equivPSL ℤ).symm.surjective

/-- The kernel of `PSL₂(ℤ) →* SL₂(ℤ/Nℤ) ⧸ {±I}` is precisely `GammaProjective N`. -/
@[simp]
theorem ker_psl2zToSignedQuotient (N : ℕ) :
    (psl2zToSignedQuotient N).ker = GammaProjective N := by
  apply Subgroup.liftSL_injective
  rw [Subgroup.liftSL_def, MonoidHom.comap_ker, liftSL_GammaProjective, Subgroup.withCenter_def]
  conv_rhs =>
    rw [Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one,
      ← CongruenceSubgroup.ker_mk'_comp_map_intCast_zmod]
  ext g
  simp

/-- **Canonical isomorphism `PSL₂(ℤ) ⧸ GammaProjective N ≃* SL₂(ℤ/Nℤ) ⧸ {±I}`.** -/
noncomputable def quotientGammaProjectiveEquiv (N : ℕ) :
    (PSL(2, ℤ) ⧸ GammaProjective N) ≃* TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) :=
  QuotientGroup.liftEquiv (GammaProjective N)
    (psl2zToSignedQuotient_surjective N) (ker_psl2zToSignedQuotient N).symm

/-- Evaluation of `quotientGammaProjectiveEquiv N` on coset representatives. -/
@[simp]
theorem quotientGammaProjectiveEquiv_mk (N : ℕ) (x : PSL(2, ℤ)) :
    quotientGammaProjectiveEquiv N (QuotientGroup.mk x) = psl2zToSignedQuotient N x :=
  QuotientGroup.liftEquiv_mk _ _ _ x

/-- Equality of `Subgroup.index` and `Nat.card` at every level `N : ℕ`:
`[PSL₂(ℤ) : GammaProjective N] = Nat.card (SignedQuotient (Fin 2) (ZMod N))`. For `N ≠ 0` the
signed quotient is finite and this gives its finite order; at `N = 0` (`GammaProjective 0 = ⊥`,
`ZMod 0 = ℤ`), both groups are infinite (`PSL₂(ℤ)`) and both sides equal `0` by Lean's
infinite-cardinality convention. -/
theorem GammaProjective_index_eq_card (N : ℕ) :
    (GammaProjective N).index = Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)) := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientGammaProjectiveEquiv N).toEquiv]

/-- **The projective index of `Γ(N)`** for `N ≥ 3`: since `-I ∉ Γ(N)`, `GammaProjective N` has
index `|SL₂(ℤ/Nℤ)| / 2`. -/
theorem two_mul_GammaProjective_index {N : ℕ} (hN : 3 ≤ N) :
    2 * (GammaProjective N).index = Nat.card SL(2, ZMod N) := by
  rw [GammaProjective_index_eq_card,
    TauCeti.Matrix.SignedQuotient.two_mul_card_fin_two_zmod hN]

/-- `GammaProjective 3` has index `12`, half the index of `Γ(3)`, since `-I ∉ Γ(3)`. -/
theorem GammaProjective_index_three : (GammaProjective 3).index = 12 := by
  have h := two_mul_GammaProjective_index le_rfl
  rw [← CongruenceSubgroup.index_Gamma, CongruenceSubgroup.index_Gamma_three] at h
  omega

/-- **The projective index of `Γ(N)` is the index of `GammaProjective N`**, its image in
`PSL₂(ℤ)` (`Subgroup.projectiveIndex_eq_index_map_mk'`). -/
theorem projectiveIndex_Gamma (N : ℕ) :
    (CongruenceSubgroup.Gamma N).projectiveIndex = (GammaProjective N).index := by
  rw [Subgroup.projectiveIndex_eq_index_map_mk', GammaProjective_def]

/-- **`[SL₂(ℤ) : ±Γ(3)] = 12`**, half the index `[SL₂(ℤ) : Γ(3)] = 24`. -/
theorem projectiveIndex_Gamma_three : (CongruenceSubgroup.Gamma 3).projectiveIndex = 12 := by
  rw [projectiveIndex_Gamma, GammaProjective_index_three]

/-- **`[±Γ(N) : Γ(N)] = 2` when `N ∤ 2`**, as then `-I ∉ Γ(N)`. -/
theorem relIndex_adjoinNegOne_Gamma_eq_two {N : ℕ} (hN : ¬ N ∣ 2) :
    (CongruenceSubgroup.Gamma N).relIndex (CongruenceSubgroup.Gamma N).adjoinNegOne = 2 :=
  Subgroup.relIndex_adjoinNegOne_eq_two (CongruenceSubgroup.neg_one_mem_Gamma_iff.not.mpr hN)

/-- **`[±Γ(3) : Γ(3)] = 2`**. -/
theorem relIndex_adjoinNegOne_Gamma_three :
    (CongruenceSubgroup.Gamma 3).relIndex (CongruenceSubgroup.Gamma 3).adjoinNegOne = 2 :=
  relIndex_adjoinNegOne_Gamma_eq_two (by decide)

/-- **The order of `SL₂(ℤ/Nℤ)/{±1}`** for `N ≥ 3`: `GammaProjective N` has index
`(N³/2) ∏_{p ∣ N} (1 - 1/p²)`, here with the denominators cleared. -/
theorem two_mul_GammaProjective_index_mul_prod_primeFactors_sq {N : ℕ} (hN : 3 ≤ N) :
    2 * (GammaProjective N).index * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rw [two_mul_GammaProjective_index hN]
  exact natCard_SL_fin_two_zmod_mul_prod_primeFactors N

/-- **The degree of `X(N) → X(1)`** for `N ≥ 3`:
`[SL₂(ℤ) : ±Γ(N)] = (N³/2) ∏_{p ∣ N} (1 - 1/p²)`. -/
theorem projectiveIndex_Gamma_eq_mul_prod {N : ℕ} (hN : 3 ≤ N) :
    ((CongruenceSubgroup.Gamma N).projectiveIndex : ℝ) =
      N ^ 3 / 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  have hpos {p : ℕ} (hp : p ∈ N.primeFactors) : 0 < p := Nat.pos_of_mem_primeFactors hp
  have hprod : ((∏ p ∈ N.primeFactors, (p ^ 2 - 1) : ℕ) : ℝ) =
      (∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * ∏ p ∈ N.primeFactors, (p : ℝ) ^ 2 := by
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast (hpos hp).ne'
    rw [Nat.cast_pred (pow_pos (hpos hp) 2), Nat.cast_pow]
    field_simp
  have hne : ∏ p ∈ N.primeFactors, (p : ℝ) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero 2 (by exact_mod_cast (hpos hp).ne')
  have h := congrArg (Nat.cast : ℕ → ℝ) (two_mul_GammaProjective_index_mul_prod_primeFactors_sq hN)
  rw [← projectiveIndex_Gamma, Nat.cast_mul, Nat.cast_mul _ (∏ p ∈ N.primeFactors, (p ^ 2 - 1)),
    hprod] at h
  refine mul_right_cancel₀ hne ?_
  push_cast at h
  linear_combination h / 2

/-- `GammaProjective 1` is all of `PSL₂(ℤ)`, of index `1`. -/
theorem GammaProjective_index_one : (GammaProjective 1).index = 1 := by
  rw [GammaProjective_def, CongruenceSubgroup.Gamma_one_top,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _), Subgroup.index_top]

/-- `GammaProjective 2` has index `6 = |SL₂(𝔽₂)|`: since `-I ∈ Γ(2)`, projecting does not halve
the index. -/
theorem GammaProjective_index_two : (GammaProjective 2).index = 6 := by
  rw [GammaProjective_index_eq_card, TauCeti.Matrix.SignedQuotient.card_fin_two_zmod_two]

private theorem gammaProjective_index_of_mul_prime_pow {N p a q b : ℕ}
    (hN : N = p ^ a * q ^ b) (h3 : 3 ≤ N) (hp : p.Prime) (ha : 1 ≤ a)
    (hq : q.Prime) (hb : 1 ≤ b) (hcop : (p ^ a).Coprime (q ^ b)) :
    2 * (GammaProjective N).index =
      p ^ (3 * a - 2) * (p ^ 2 - 1) * (q ^ (3 * b - 2) * (q ^ 2 - 1)) := by
  have h := two_mul_GammaProjective_index h3
  rw [hN, Matrix.natCard_SL_zmod_mul hcop,
    TauCeti.natCard_SL_fin_two_zmod_prime_pow hp ha,
    TauCeti.natCard_SL_fin_two_zmod_prime_pow hq hb] at h
  rw [hN]
  exact h

/-- `GammaProjective 6` has index `72 = |SL₂(𝔽₂)| · |SL₂(𝔽₃)| / 2`. -/
theorem GammaProjective_index_six : (GammaProjective 6).index = 72 := by
  have h := gammaProjective_index_of_mul_prime_pow (N := 6) (p := 2) (a := 1) (q := 3) (b := 1)
    (by norm_num) (by norm_num) Nat.prime_two le_rfl Nat.prime_three le_rfl (by norm_num)
  norm_num at h
  omega

/-- `GammaProjective 8` has index `192 = |SL₂(ℤ/8ℤ)| / 2`. -/
theorem GammaProjective_index_eight : (GammaProjective 8).index = 192 := by
  have h := two_mul_GammaProjective_index (N := 8) (by norm_num)
  have hc : Nat.card SL(2, ZMod 8) = 384 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
      TauCeti.natCard_SL_fin_two_zmod_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  omega

/-- `GammaProjective 10` has index `360 = |SL₂(𝔽₂)| · |SL₂(𝔽₅)| / 2`. -/
theorem GammaProjective_index_ten : (GammaProjective 10).index = 360 := by
  have h := gammaProjective_index_of_mul_prime_pow (N := 10) (p := 2) (a := 1) (q := 5) (b := 1)
    (by norm_num) (by norm_num) Nat.prime_two le_rfl Nat.prime_five le_rfl (by norm_num)
  norm_num at h
  omega

/-- `GammaProjective 12` has index `576 = |SL₂(ℤ/4ℤ)| · |SL₂(𝔽₃)| / 2`. -/
theorem GammaProjective_index_twelve : (GammaProjective 12).index = 576 := by
  have h := gammaProjective_index_of_mul_prime_pow (N := 12) (p := 2) (a := 2) (q := 3) (b := 1)
    (by norm_num) (by norm_num) Nat.prime_two (by norm_num) Nat.prime_three le_rfl (by norm_num)
  norm_num at h
  omega

/-! ### Order obstructions in `PSL₂(ℤ)` -/

/-- When `Γ(N) ≤ Γ.liftSL`, the canonical surjective homomorphism
`SL₂(ℤ/Nℤ) ⧸ {±I} →* PSL₂(ℤ) ⧸ Γ.normalCore` obtained from `GammaProjective N ≤ Γ.normalCore` and
`quotientGammaProjectiveEquiv N`. -/
noncomputable def signedQuotientToQuotientNormalCore {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) :
    TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) →* PSL(2, ℤ) ⧸ Γ.normalCore :=
  (TauCeti.QuotientGroup.mapOfLE
    (Subgroup.normal_le_normalCore.mpr (GammaProjective_le_iff.mpr h))).comp
    (quotientGammaProjectiveEquiv N).symm.toMonoidHom

/-- Evaluation of `signedQuotientToQuotientNormalCore` on reductions of elements of `PSL₂(ℤ)`. -/
@[simp]
theorem signedQuotientToQuotientNormalCore_psl2zToSignedQuotient {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) (x : PSL(2, ℤ)) :
    signedQuotientToQuotientNormalCore h (psl2zToSignedQuotient N x) = QuotientGroup.mk x := by
  rw [signedQuotientToQuotientNormalCore, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← quotientGammaProjectiveEquiv_mk, MulEquiv.symm_apply_apply,
    TauCeti.QuotientGroup.mapOfLE_mk]

/-- Evaluation of `signedQuotientToQuotientNormalCore` on signed classes of reduced integral
matrices. -/
@[simp]
theorem signedQuotientToQuotientNormalCore_mk_map_intCast {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) (g : SL(2, ℤ)) :
    signedQuotientToQuotientNormalCore h
        (QuotientGroup.mk (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g)) =
      QuotientGroup.mk (g : PSL(2, ℤ)) := by
  rw [← psl2zToSignedQuotient_mk, signedQuotientToQuotientNormalCore_psl2zToSignedQuotient]

/-- The canonical homomorphism `SL₂(ℤ/Nℤ) ⧸ {±I} →* PSL₂(ℤ) ⧸ Γ.normalCore` is surjective. -/
theorem signedQuotientToQuotientNormalCore_surjective {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) :
    Function.Surjective (signedQuotientToQuotientNormalCore h) :=
  (TauCeti.QuotientGroup.mapOfLE_surjective _).comp
    (quotientGammaProjectiveEquiv N).symm.surjective

/-- **Order obstruction on the monodromy / normal-core quotient in `PSL₂(ℤ)`:** if
`Γ(N) ≤ Γ.liftSL`, then
`Nat.card (PSL(2, ℤ) ⧸ Γ.normalCore) ∣ Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N))`
(which equals `(GammaProjective N).index`). For `N ≠ 0` the signed quotient is finite and this
expresses divisibility of finite orders; at `N = 0` (`GammaProjective 0 = ⊥`, `ZMod 0 = ℤ`),
`Nat.card (SignedQuotient (Fin 2) (ZMod 0)) = 0` (infinite group `PSL₂(ℤ)`), so the
`ℕ`-divisibility holds trivially. -/
theorem card_quotient_normalCore_dvd_of_Gamma_le_liftSL {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) :
    Nat.card (PSL(2, ℤ) ⧸ Γ.normalCore) ∣
      Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)) :=
  Subgroup.card_dvd_of_surjective (signedQuotientToQuotientNormalCore_surjective h)

end TauCeti.CongruenceSubgroup
