/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Principal congruence quotients, index formulas, and order obstructions

This file develops the quotient arithmetic, index formulas, and order obstructions for
`Γ(N) ≤ Γ₁(N) ≤ SL₂(ℤ)` (finite quotients for `N ≠ 0`, and infinite quotients at `N = 0` where
`ZMod 0 = ℤ`, `Γ(0) = ⊥`, and `Subgroup.index`, `Subgroup.relIndex`, and `Nat.card` return `0`
by Lean/Mathlib's infinite-cardinality convention):
* `CongruenceSubgroup.gamma1UpperRightHom` and `gamma1QuotientGammaEquiv`:
  `(Γ₁(N) ⧸ Γ(N)) ≃* Multiplicative (ZMod N)`, `(Gamma N).relIndex (Gamma1 N) = N` (`0` for
  infinite index at `N = 0`), and `(Gamma N).index = Nat.card (ZMod N) * (Gamma1 N).index`.
* Prime-factorization formula for `(Gamma N).index` (`index_Gamma_eq_prod_factorization`).
* Powers deepen the level: `γ ∈ Γ(a)` and `d ∣ a` give `γ ^ d ∈ Γ(d a)` (`pow_mem_Gamma_mul`), and
  iterating, `γ ∈ Γ(N c)` gives `γ ^ (N ^ k) ∈ Γ(N ^ (k + 1) c)` (`pow_pow_mem_Gamma_pow_mul`).
* Order obstructions in `SL₂(ℤ)`: if `Γ(N) ≤ Δ`, then
  `Nat.card (SL(2, ℤ) ⧸ Δ.normalCore) ∣ Nat.card SL(2, ZMod N)`, via the canonical surjective
  reduction `CongruenceSubgroup.slZModToQuotientNormalCore` (finite-order divisibility for
  `N ≠ 0`, and trivial `ℕ`-divisibility `∣ 0` at `N = 0`).
* `CongruenceSubgroup.eq_top_of_forall_dvd_apply_zero_one`: if `Γ(N) ≤ Γ` and the prime `p` does
  not divide `N`, a normal subgroup of `Γ` containing the matrices of `Γ` whose upper right entry
  is divisible by `p` is all of `Γ`.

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
@[simp]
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

/-- For `N ≠ 0`, `[SL₂(ℤ) : Γ(N)] = ∏_{p^k ∥ N} p^{3k - 2}(p² - 1)`. -/
theorem index_Gamma_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    (Gamma N).index = N.factorization.prod fun p k ↦ p ^ (3 * k - 2) * (p ^ 2 - 1) := by
  rw [index_Gamma, Matrix.natCard_SL_zmod_eq_prod_factorization hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ N.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [← Matrix.natCard_SL_zmod_pow (by omega),
    TauCeti.natCard_SL_fin_two_zmod_prime_pow hp' hk]

/-! ### Powers of matrices of `Γ(a)` -/

/-- **Powers deepen the level.** If `γ ≡ 1 mod a` and `d ∣ a`, then `γ ^ d ≡ 1 mod d a`. In
particular `Γ(a) ⧸ Γ(d a)` has exponent dividing `d`. -/
theorem pow_mem_Gamma_mul {a d : ℕ} (hd : d ∣ a) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma a) :
    γ ^ d ∈ Gamma (d * a) := by
  have hdvd : ∀ i j,
      (a : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    obtain ⟨h00, h01, h10, h11⟩ := mem_Gamma_iff_dvd.mp hγ
    intro i j
    fin_cases i <;> fin_cases j <;> simpa
  choose X hX using hdvd
  set E : Matrix (Fin 2) (Fin 2) (ZMod (d * a)) :=
    (a : ZMod (d * a)) • (Matrix.of X).map (Int.castRingHom _) with hE
  -- modulo `d a`, `γ = 1 + E` with `E² = 0` and `d E = 0`, so `γ ^ d = 1 + d E = 1`
  have hγE :
      (SpecialLinearGroup.map (Int.castRingHom (ZMod (d * a))) γ : Matrix (Fin 2) (Fin 2) _) =
        1 + E := by
    ext i j
    simp only [map_apply_coe, Matrix.map_apply, eq_intCast, hE, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [eq_add_of_sub_eq' (hX i j)]
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  have hEE : E ^ 2 = 0 := by
    rw [sq, hE, smul_mul_smul_comm, ← Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.mul_dvd_mul_right hd a), zero_smul]
  have hdE : d • E = 0 := by
    rw [hE, ← Nat.cast_smul_eq_nsmul (ZMod (d * a)), smul_smul, ← Nat.cast_mul,
      ZMod.natCast_self, zero_smul]
  refine Gamma_mem'.mpr (Subtype.ext ?_)
  simp only [map_pow, coe_pow, hγE, TauCeti.one_add_pow_of_sq_eq_zero hEE, hdE, add_zero, coe_one]

/-- Iterating `pow_mem_Gamma_mul`: if `γ ≡ 1 mod N c`, then `γ ^ (N ^ k) ≡ 1 mod N ^ (k + 1) c`. -/
theorem pow_pow_mem_Gamma_pow_mul {N c : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma (N * c)) (k : ℕ) :
    γ ^ N ^ k ∈ Gamma (N ^ (k + 1) * c) := by
  induction k with
  | zero => simpa using hγ
  | succ k ih =>
    rw [pow_succ N k, pow_mul]
    convert pow_mem_Gamma_mul (Dvd.dvd.mul_right (dvd_pow_self N k.add_one_ne_zero) c) ih using 2
    ring

/-! ### Order obstructions in `SL₂(ℤ)` -/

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

/-- Let `Γ` contain `Γ(N)`, and let `p` be prime to `N`. A normal subgroup of `Γ` that contains
the matrices of `Γ` whose upper right entry is divisible by `p` is all of `Γ`. This is the statement
that the upper and the lower triangular matrices generate `SL₂(ℤ/pℤ)`. -/
theorem eq_top_of_forall_dvd_apply_zero_one {N p : ℕ} (hpN : p.Coprime N)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ) {K : Subgroup Γ} [K.Normal]
    (hK : ∀ γ : Γ, (p : ℤ) ∣ (γ : SL(2, ℤ)) 0 1 → γ ∈ K) : K = ⊤ := by
  -- conjugation by an element of `Γ(N)` congruent to `S` modulo `p` exchanges the off-diagonal
  -- entries modulo `p`, up to sign
  obtain ⟨w, hw, hwS⟩ := exists_mem_Gamma_map_intCast_zmod_eq hpN
    (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
  have hK' (γ : Γ) (h : (p : ℤ) ∣ (γ : SL(2, ℤ)) 1 0) : γ ∈ K := by
    have hw₀₀ : ((w 0 0 : ℤ) : ZMod p) = 0 := by
      simpa [ModularGroup.coe_S] using congr_fun₂ (congrArg Subtype.val hwS) 0 0
    have hconj := hK (⟨w, hΓ hw⟩ * γ * ⟨w, hΓ hw⟩⁻¹) (by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
      simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, hw₀₀, h])
    simpa [mul_assoc] using ‹K.Normal›.conj_mem _ hconj ⟨w, hΓ hw⟩⁻¹
  -- translations by multiples of `N` lie in `K`, and clear the upper right entry modulo `p` if the
  -- upper left entry is prime to `p`
  have hT (k : ℤ) : ModularGroup.T ^ (N * k) ∈ Γ :=
    hΓ (by rw [_root_.zpow_mul, zpow_natCast]; exact zpow_mem (T_pow_mem_Gamma N) k)
  have hTK (k : ℤ) : (⟨_, hT k⟩ : Γ) ∈ K := hK' _ (by simp [ModularGroup.coe_T_zpow])
  have hl (g : SL(2, ℤ)) (n : ℤ) : (ModularGroup.T ^ n * g) 0 0 = g 0 0 + n * g 1 0 := by
    simp [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hpN.symm
  have key (γ : Γ) (h : IsCoprime ((γ : SL(2, ℤ)) 0 0) p) : γ ∈ K := by
    obtain ⟨x, y, hxy⟩ := h.mul_left ⟨u, v, huv⟩
    refine (mul_mem_cancel_right (hTK (-(γ : SL(2, ℤ)) 0 1 * x))).1
      (hK _ ⟨(γ : SL(2, ℤ)) 0 1 * y, ?_⟩)
    rw [Subgroup.coe_mul, TauCeti.ModularGroup.mul_T_zpow_apply_apply_one]
    linear_combination -(γ : SL(2, ℤ)) 0 1 * hxy
  rcases eq_or_ne p 0 with rfl | hp
  · -- then `N = 1`, and `K` contains `T` and `T * S`, which generate `SL(2, ℤ)`
    obtain rfl : N = 1 := by simpa using hpN
    obtain rfl : Γ = ⊤ := top_le_iff.1 (Gamma_one_top ▸ hΓ)
    have hTm : (⟨ModularGroup.T, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ))) ∈ K := by
      simpa using hTK 1
    have hSm : (⟨ModularGroup.S, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ))) ∈ K :=
      (mul_mem_cancel_left hTm).1 (key _ (by
        simp [ModularGroup.coe_T, ModularGroup.coe_S, isCoprime_one_left]))
    have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ K.map (Subgroup.subtype ⊤) := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      exacts [⟨_, hSm, rfl⟩, ⟨_, hTm, rfl⟩]
    rw [SpecialLinearGroup.SL2Z_generators] at hle
    refine (Subgroup.eq_top_iff' K).2 fun γ ↦ ?_
    obtain ⟨γ', hγ', h⟩ := hle (Subgroup.mem_top (γ : SL(2, ℤ)))
    exact Subtype.ext h ▸ hγ'
  -- a translation by a multiple of `N` makes the upper left entry prime to `p`
  refine (Subgroup.eq_top_iff' K).2 fun γ ↦ ?_
  obtain ⟨k, hk⟩ := ((γ : SL(2, ℤ)).isCoprime_col 0).exists_isCoprime_add_mul
    (Int.natCast_ne_zero.2 hp)
  refine (mul_mem_cancel_left (hTK (u * k))).1 (key _ ?_)
  rw [Subgroup.coe_mul, hl]
  convert hk.add_mul_left_left (-(v * k * (γ : SL(2, ℤ)) 1 0)) using 1
  linear_combination k * (γ : SL(2, ℤ)) 1 0 * huv

end CongruenceSubgroup
