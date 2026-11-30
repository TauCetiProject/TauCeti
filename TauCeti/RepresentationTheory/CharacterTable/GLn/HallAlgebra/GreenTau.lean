/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.ThetaChar
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.Finite.CharpolyMulLeft
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Green's cuspidal functions `τ_P` of irreducible polynomials

Let `k` be a finite field with `q` elements, `K ⊇ k` a field and `T : K → ℂ` a multiplicative
character. For a monic irreducible `P ∈ k[X]` of degree `d` with `P(0) ≠ 0` and a root `x` of `P`
in `K`, `x` is a `(Q - 1)`-th root of unity for `Q = q ^ d`, and `θ_x = T.thetaChar (Q - 1) x` is
the power `T ^ j` of `T` with `T x = exp (2πi / (Q - 1)) ^ j`. *Green's cuspidal function* of `P`
is `τ_P = (-1) ^ d (C_{θ_x})|_d`, the part in rank `d` of Green's cuspidal function
`C_η = TauCeti.HallAlgebra.greenCuspidal K η` of `η = θ_x`.

* `τ_P` is cuspidal, as `C_η` is.
* It does not depend on the root `x`: the roots of `P` are the Frobenius conjugates
  `x ^ q ^ i`, `θ_{x ^ q ^ i}` agrees with `z ↦ θ_x (z ^ q ^ i)` on the eigenvalues that matter
  (`TauCeti.HallAlgebra.greenCuspidal_ofEnd_eq_mul`), and precomposing with the Frobenius does not
  change `C_η` (`TauCeti.HallAlgebra.greenCuspidal_comp_pow_card_pow`).
* For injective `T`, the `τ_P` are orthonormal on `GL_d(k)`. Let `L = k[X]/(P)`, with the root `a`
  of `P` mapping to `x`. Every irreducible `S` of degree `d` with `S(0) ≠ 0` has a root `b ∈ Lˣ`;
  writing `C_{θ_b} = (β · μ) ∗ 𝟙`, the Leibniz rule for the pairing with the cuspidal `C_{θ_a}`
  (`TauCeti.HallAlgebra.rankInner_mul_of_isCuspidal`) and the torus identity
  `TauCeti.HallAlgebra.rankInner_greenCuspidal_fun_mul_moebius` turn `⟨τ_P, τ_S⟩_d` into a mean
  over `Lˣ` of products of characters `c ↦ θ_c`, which by the orthogonality of the characters of
  `Lˣ` (`MulChar.expect_conj_mul_thetaCharRestrict`) counts the `i < d` with `a = b ^ q ^ i`.
* For injective `T` and `P(1) ≠ 0`, `⟨τ_P, 𝟙⟩_d = 0`, so `∂_{d,τ_P} 𝟙 = 0`. With `L = k[X]/(P)`
  and `a` as above, the same Leibniz rule applied to `1 = μ ∗ 𝟙` shows that `⟨τ_P, 𝟙⟩_d` is, up
  to the sign `(-1) ^ (d + 1)`, the mean over `z ∈ Lˣ` of the nontrivial character
  `z ↦ conj (θ_x z)`, which vanishes.

## Main definitions

* `TauCeti.HallAlgebra.greenTau T P`: Green's cuspidal function `τ_P`.

## Main results

* `TauCeti.HallAlgebra.isCuspidal_greenTau`: `τ_P` is cuspidal.
* `TauCeti.HallAlgebra.greenTau_eq`: `τ_P = (-1) ^ d (C_{θ_x})|_d` for every root `x` of `P`.
* `TauCeti.HallAlgebra.rankInner_greenTau`: `⟨τ_P, τ_S⟩_d = 1` if `S = P` and `0` otherwise.
* `TauCeti.HallAlgebra.rankInner_greenTau_constOne`,
  `TauCeti.HallAlgebra.mulAdjoint_greenTau_constOne`: if `P(1) ≠ 0`, then `⟨τ_P, 𝟙⟩_d = 0` and
  `∂_{d,τ_P} 𝟙 = 0`.

The parametrisation `χ ↦ x_χ` of the characters of `k` by `kˣ` is `MulChar.thetaCharEquiv`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402-447, Theorems 2, 9, 12-14.
* Adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.greenTau`, `New.chosenRoot`, `New.isCuspidal_greenTau`, `New.greenTau_eq_zero_of_dim_ne`,
  `New.root_pow_card_pow_pred_eq_one`,
  `New.rankPart_greenCuspidal_pow`, `New.greenTau_eq` and `New.rankInner_greenTau`.
-/

public section

open Module Polynomial TauCeti.SimilarityClass ComplexConjugate
open scoped BigOperators

universe u

namespace TauCeti.HallAlgebra

variable {k : Type u} {K : Type*} [Field k] [Fintype k] [Field K] [Algebra k K]

/-! ### The definition and independence of the root -/

section Definition

/-- *Green's cuspidal function* `τ_P` of a polynomial `P` of degree `d`: `(-1) ^ d` times the part
in rank `d` of Green's cuspidal function `C_{θ_x}`, where `x` is a chosen root of `P` in `K` and
`θ_x = T.thetaChar (q ^ d - 1) x`. It is meant for monic irreducible `P` with `P(0) ≠ 0` and a
root in `K`; by `greenTau_eq` any root may then be used. -/
noncomputable def greenTau (T : MulChar K ℂ) (P : k[X]) : HallAlgebra k :=
  (-1 : ℂ) ^ P.natDegree • rankPart P.natDegree
    (greenCuspidal K (T.thetaChar (Fintype.card k ^ P.natDegree - 1)
      (Classical.epsilon fun x : K ↦ aeval x P = 0)))

variable (T : MulChar K ℂ) (P : k[X])

/-- `τ_P` vanishes off the classes of size `deg P`. -/
theorem greenTau_apply_of_dim_ne {c : SimilarityClass k} (hc : c.dim ≠ P.natDegree) :
    greenTau T P c = 0 := by
  simp [greenTau, rankPart_apply, hc]

/-- **`τ_P` is cuspidal.** -/
theorem isCuspidal_greenTau : (greenTau T P).IsCuspidal :=
  ((isCuspidal_greenCuspidal K _).rankPart _).smul _

variable {T P}

omit [Algebra k K] in
private theorem card_pow_ne_zero (d : ℕ) : Fintype.card k ^ d ≠ 0 :=
  pow_ne_zero _ Fintype.card_ne_zero

omit [Algebra k K] in
private theorem card_pow_sub_one_ne_zero {d : ℕ} (hd : d ≠ 0) : Fintype.card k ^ d - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hd Fintype.one_lt_card)

/-- A nonzero root `x` of an irreducible `P` of degree `d` is a `(q ^ d - 1)`-th root of unity. -/
private theorem pow_card_pow_sub_one_eq_one (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    (hx0 : x ≠ 0) : x ^ (Fintype.card k ^ P.natDegree - 1) = 1 :=
  (mul_eq_right₀ hx0).1 ((pow_sub_one_mul (card_pow_ne_zero _) x).trans
    ((TauCeti.FiniteField.pow_card_pow_eq_self_iff hP hx).2 dvd_rfl))

/-- In rank `d = deg P`, replacing the root `x` of `P` by `x ^ a` in `θ_x` has the same effect on
`C_{θ_x}` as precomposing `θ_x` with the `a`-th power map. -/
private theorem rankPart_greenCuspidal_thetaChar_pow (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) (hx0 : x ≠ 0) {a : ℕ} (ha : a ≠ 0) :
    rankPart P.natDegree
        (greenCuspidal K (T.thetaChar (Fintype.card k ^ P.natDegree - 1) (x ^ a)) :
          HallAlgebra k) =
      rankPart P.natDegree
        (greenCuspidal K fun z ↦ T.thetaChar (Fintype.card k ^ P.natDegree - 1) x (z ^ a)) := by
  set n := Fintype.card k ^ P.natDegree - 1
  have hn : n ≠ 0 := card_pow_sub_one_ne_zero hP.natDegree_pos.ne'
  have hx_pow := pow_card_pow_sub_one_eq_one hP hx hx0
  refine ext_ofEnd fun m g ↦ ?_
  simp only [rankPart_apply, dim_ofEnd, Module.finrank_fin_fun]
  split_ifs with hm
  · subst hm
    -- At classes of size `deg P`, compare the two functions at the `z` with `z ^ q ^ d = z`.
    refine (greenCuspidal_ofEnd_eq_mul (a := 1) fun z _ hz_fix ↦ ?_).trans (one_mul _)
    rw [one_mul]
    by_cases hz : z = 0
    · simp [hz, ha, MulChar.map_zero]
    · rw [Module.finrank_fin_fun] at hz_fix
      have hz_pow : z ^ n = 1 :=
        (mul_eq_right₀ hz).1 ((pow_sub_one_mul (card_pow_ne_zero _) z).trans hz_fix)
      rw [T.thetaChar_pow_left hn hx_pow hz_pow, map_pow]
  · rfl

/-- **`τ_P` does not depend on the root.** For irreducible `P` of degree `d` and any root `x` of
`P` in `K`, `τ_P = (-1) ^ d (C_{θ_x})|_d`. -/
theorem greenTau_eq (hP : Irreducible P) {x : K} (hx : aeval x P = 0) :
    greenTau T P = (-1 : ℂ) ^ P.natDegree • rankPart P.natDegree
      (greenCuspidal K (T.thetaChar (Fintype.card k ^ P.natDegree - 1) x)) := by
  -- The chosen root is a Frobenius conjugate `x ^ q ^ i`, `θ_{x ^ q ^ i}` agrees with
  -- `z ↦ θ_x (z ^ q ^ i)` where it matters, and precomposing with the Frobenius does not change
  -- `C`.
  unfold greenTau
  set x₀ := Classical.epsilon fun x : K ↦ aeval x P = 0
  have hx₀ : aeval x₀ P = 0 :=
    Classical.epsilon_spec (p := fun x : K ↦ aeval x P = 0) ⟨x, hx⟩
  -- The chosen root `x₀` is a Frobenius conjugate of `x`.
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Multiset.range P.natDegree, x ^ Fintype.card k ^ i = x₀ := by
    rw [← Multiset.mem_map, ← TauCeti.FiniteField.aroots_eq_map_pow_card_pow hP hx]
    exact mem_aroots.2 ⟨hP.ne_zero, hx₀⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_pow (card_pow_ne_zero i)] at hi
    rw [← hi, hx0]
  · rw [← hi, rankPart_greenCuspidal_thetaChar_pow hP hx hx0 (card_pow_ne_zero i),
      greenCuspidal_comp_pow_card_pow]

end Definition

/-! ### Orthonormality, and the pairing with `𝟙` -/

section Orthonormality

attribute [local instance low] Fintype.ofFinite

variable {T : MulChar K ℂ} {L : Type*} [Field L] [Finite L]

variable [Algebra k L]

/-- The eigenvalue sum of `θ_{φ b}` at multiplication by `z ∈ Lˣ` on `L` is the sum of the
characters `θ_{φ (b ^ q ^ i)} ∘ φ` at `z` over `i < [L : k]`. -/
private theorem eigenvalueSum_thetaChar_ofEnd_lmul (φ : L →ₐ[k] K) (b z : Lˣ) :
    eigenvalueSum K (T.thetaChar (Fintype.card L - 1) (φ b)) (ofEnd (Algebra.lmul k L z)) =
      ∑ i ∈ Finset.range (finrank k L),
        T.thetaCharRestrict (φ : L →+* K) (b ^ Fintype.card k ^ i) (z : L) := by
  -- The eigenvalues of multiplication by `z` are the Frobenius conjugates `φ z ^ q ^ i`.
  have h_lmul : Algebra.lmul k L z = LinearMap.mulLeft k (z : L) :=
    LinearMap.ext fun w ↦ by rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
      LinearMap.mulLeft_apply]
  have h_pow (u : Lˣ) := _root_.FiniteField.map_pow_card_sub_one_eq_one (φ : L →+* K) u
  rw [AlgHom.coe_toRingHom] at h_pow
  rw [eigenvalueSum_ofEnd, h_lmul, φ.aroots_charpoly_mulLeft, Multiset.map_map,
    Nat.card_eq_fintype_card, Finset.sum_eq_multiset_sum, Finset.range_val]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ ↦ ?_)
  rw [Function.comp_apply, MulChar.thetaCharRestrict_apply, AlgHom.coe_toRingHom,
    Units.val_pow_eq_pow_val, map_pow, map_pow,
    T.thetaChar_pow_left (_root_.FiniteField.card_sub_one_ne_zero L) (h_pow b) (h_pow z)]

variable [DecidableEq k]

/-- For injective `T` and `a, b ∈ Lˣ`, `⟨C_{θ_{φ a}}, C_{θ_{φ b}}⟩_{[L : k]}` counts the
`i < [L : k]` with `a = b ^ q ^ i`. -/
private theorem rankInner_greenCuspidal_thetaChar [DecidableEq Lˣ] (hT : Function.Injective T)
    (φ : L →ₐ[k] K) (a b : Lˣ) :
    rankInner (finrank k L)
        (greenCuspidal K (T.thetaChar (Fintype.card L - 1) (φ a)) : HallAlgebra k)
        (greenCuspidal K (T.thetaChar (Fintype.card L - 1) (φ b))) =
      ∑ i ∈ Finset.range (finrank k L), if a = b ^ Fintype.card k ^ i then 1 else 0 := by
  -- Writing `C_{θ_{φ b}} = (β · μ) ∗ 𝟙`, the Leibniz rule for the cuspidal `C_{θ_{φ a}}` leaves
  -- `⟨C_{θ_{φ a}}, β · μ⟩`, which the torus identity turns into a mean over `Lˣ` of products of
  -- the characters `θ_{φ c} ∘ φ`.
  obtain ⟨o, ho⟩ := exists_dim_eq_zero (k := k)
  set η := T.thetaChar (Fintype.card L - 1) (φ b)
  set ψ := T.thetaCharRestrict (φ : L →+* K)
  rw [greenCuspidal_eq_mul_constOne K η (F := fun c ↦ eigenvalueSum K η c * moebius c)
      fun _ ↦ rfl,
    rankInner_mul_of_isCuspidal (isCuspidal_greenCuspidal K _) finrank_pos.ne' _ _ ho,
    eigenvalueSum_eq_zero_of_dim_eq_zero K η ho, zero_mul, zero_mul, add_zero, constOne_apply,
    mul_one, rankInner_greenCuspidal_fun_mul_moebius _ φ]
  have h_term (z : Lˣ) : conj (T.thetaChar (Fintype.card L - 1) (φ a) (φ z)) *
      eigenvalueSum K η (ofEnd (Algebra.lmul k L z)) =
        ∑ i ∈ Finset.range (finrank k L), conj (ψ a z) * ψ (b ^ Fintype.card k ^ i) z := by
    rw [eigenvalueSum_thetaChar_ofEnd_lmul, Finset.mul_sum, MulChar.thetaCharRestrict_apply,
      AlgHom.coe_toRingHom]
  simp_rw [h_term]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact MulChar.expect_conj_mul_thetaCharRestrict T (φ : L →+* K) hT a (b ^ Fintype.card k ^ i)

/-- For injective `T` and `a ∈ Lˣ`, `⟨C_{θ_{φ a}}, 𝟙⟩_{[L : k]}` is `-1` if `a = 1` and `0`
otherwise. -/
private theorem rankInner_greenCuspidal_thetaChar_constOne [DecidableEq Lˣ]
    (hT : Function.Injective T) (φ : L →ₐ[k] K) (a : Lˣ) :
    rankInner (finrank k L)
        (greenCuspidal K (T.thetaChar (Fintype.card L - 1) (φ a)) : HallAlgebra k) constOne =
      -(if a = 1 then 1 else 0) := by
  -- Pairing `C_{θ_{φ a}}` with `1 = (𝟙 · μ) ∗ 𝟙`, the Leibniz rule and the torus identity give
  -- `0 = 𝔼 z, conj (θ_{φ a} (φ z)) + ⟨C_{θ_{φ a}}, 𝟙⟩`.
  obtain ⟨o, ho⟩ := exists_dim_eq_zero (k := k)
  have hd : finrank k L ≠ 0 := finrank_pos.ne'
  have h_mu : (show HallAlgebra k from fun c ↦ constOne c * moebius c) = moebius :=
    ext fun c ↦ by rw [constOne_apply, one_mul]
  have h := rankInner_mul_of_isCuspidal (isCuspidal_greenCuspidal K
    (T.thetaChar (Fintype.card L - 1) (φ a))) hd
    (show HallAlgebra k from fun c ↦ constOne c * moebius c) constOne ho
  rw [rankInner_greenCuspidal_fun_mul_moebius _ φ, h_mu, moebius_mul_constOne,
    rankInner_eq_zero_of_right _ fun c hc ↦ by simp [one_apply, hc, hd],
    moebius_eq_one_of_dim_eq_zero ho, constOne_apply, one_mul, mul_one] at h
  have h_mean : 𝔼 z : Lˣ, conj (T.thetaChar (Fintype.card L - 1) (φ a) (φ z)) *
      (constOne : HallAlgebra k) (ofEnd (Algebra.lmul k L z)) = if a = 1 then 1 else 0 := by
    convert MulChar.expect_conj_mul_thetaCharRestrict T (φ : L →+* K) hT a 1 using 2 with z
    rw [map_one, MulChar.one_apply_coe, constOne_apply, MulChar.thetaCharRestrict_apply,
      AlgHom.coe_toRingHom]
  rw [h_mean] at h
  linear_combination -h

end Orthonormality

/-! ### Statements for irreducible polynomials -/

section Irreducible

variable [DecidableEq k] {T : MulChar K ℂ} {P : k[X]}

open scoped Classical in
/-- Let `x` be a root of `P` and `y` a root of `S`, both monic irreducible. The number of
`i < deg S` with `x = y ^ q ^ i` is `1` if `P = S` and `0` otherwise. -/
private theorem sum_ite_eq_pow_card_pow {S : k[X]} (hP : Irreducible P) (hPm : P.Monic) {x : K}
    (hx : aeval x P = 0) (hS : Irreducible S) (hSm : S.Monic) {y : K} (hy : aeval y S = 0) :
    ∑ i ∈ Finset.range S.natDegree, (if x = y ^ Fintype.card k ^ i then 1 else 0 : ℂ) =
      if P = S then 1 else 0 := by
  -- The roots of `S` are the distinct Frobenius conjugates `y ^ q ^ i`, `i < deg S`.
  have h_roots := TauCeti.FiniteField.aroots_eq_map_pow_card_pow hS hy
  split_ifs with hPS
  · subst hPS
    obtain ⟨i, hi, hix⟩ : ∃ i ∈ Multiset.range P.natDegree, y ^ Fintype.card k ^ i = x := by
      rw [← Multiset.mem_map, ← h_roots]
      exact mem_aroots.2 ⟨hP.ne_zero, hx⟩
    rw [Multiset.mem_range] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j hj hji ↦ ite_eq_right
      fun h ↦ hji (((TauCeti.FiniteField.pow_card_pow_eq_pow_card_pow_iff hP hy).1
        (h.symm.trans hix.symm)).eq_of_lt_of_lt (Finset.mem_range.1 hj) hi), ite_eq_left hix.symm]
  · refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦ hPS ?_
    -- Otherwise `x` would be a root of `S`, and both would be the minimal polynomial of `x`.
    have hxS : x ∈ S.aroots K := by
      rw [h_roots, h]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_range.2 (Finset.mem_range.1 hi))
    rw [minpoly.eq_of_irreducible_of_monic hP hx hPm,
      minpoly.eq_of_irreducible_of_monic hS (mem_aroots.1 hxS).2 hSm]

/-- The sign `(-1) ^ d` of `τ_P` cancels in inner products. -/
private theorem conj_neg_one_pow_mul_neg_one_pow (d : ℕ) :
    conj ((-1 : ℂ) ^ d) * (-1) ^ d = 1 := by
  rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]

attribute [local instance low] Fintype.ofFinite

omit [DecidableEq k] in
/-- `τ_P` written through a unit `a` of a finite extension `L` of degree `deg P` whose image is a
root of `P`. -/
private theorem greenTau_eq_units {L : Type*} [Field L] [Finite L] [Algebra k L]
    (hP : Irreducible P) (φ : L →ₐ[k] K) (a : Lˣ) (hx : aeval (φ a) P = 0)
    (hd : finrank k L = P.natDegree) :
    greenTau T P = (-1 : ℂ) ^ finrank k L • rankPart (finrank k L)
      (greenCuspidal K (T.thetaChar (Fintype.card L - 1) (φ a))) := by
  rw [greenTau_eq hP hx, Module.card_eq_pow_finrank (K := k) (V := L), hd]

/-- **Orthonormality of the `τ_P`.** Let `T` be injective, and let `P` and `S` be monic irreducible
with nonzero constant terms, `P` with a root in `K`. Then `⟨τ_P, τ_S⟩_{deg P}` is `1` if `P = S`
and `0` otherwise. -/
theorem rankInner_greenTau (hT : Function.Injective T) (hP : Irreducible P) (hPm : P.Monic)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) {S : k[X]} (hS : Irreducible S)
    (hSm : S.Monic) (hS0 : S.coeff 0 ≠ 0) :
    rankInner P.natDegree (greenTau T P) (greenTau T S) = if P = S then 1 else 0 := by
  classical
  by_cases hdeg : S.natDegree = P.natDegree
  swap
  · -- `τ_S` lives in another rank.
    rw [ite_eq_right fun h : P = S ↦ hdeg (by rw [h])]
    exact rankInner_eq_zero_of_right _ fun c hc ↦
      greenTau_apply_of_dim_ne T S (hc.trans_ne (Ne.symm hdeg))
  -- Write `x = φ a` for a unit `a` of `L`, and find a root `φ b` of `S` with `b ∈ Lˣ`.
  obtain ⟨L, _, _, _, φ, a, rfl, hd⟩ := TauCeti.FiniteField.exists_algHom_units_eq hP hx
    fun h ↦ by simp [h, ← coeff_zero_eq_aeval_zero', hP0] at hx
  have := Fact.mk hS
  obtain ⟨ψ⟩ : Nonempty (AdjoinRoot S →ₐ[k] L) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [hd, (AdjoinRoot.powerBasis hS.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg])
  have hw : aeval (ψ (AdjoinRoot.root S)) S = 0 := AdjoinRoot.aeval_algHom_eq_zero S ψ
  have hy : aeval (φ (ψ (AdjoinRoot.root S))) S = 0 := by
    rw [aeval_algHom_apply, hw, map_zero]
  let b : Lˣ := Units.mk0 (ψ (AdjoinRoot.root S))
    fun h ↦ by simp [h, ← coeff_zero_eq_aeval_zero', hS0] at hy
  rw [greenTau_eq_units hP φ a hx hd, greenTau_eq_units hS φ b hy (hd.trans hdeg.symm), ← hd,
    rankInner_smul_left, rankInner_smul_right, rankInner_rankPart_left,
    rankInner_rankPart_right, ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc,
    conj_neg_one_pow_mul_neg_one_pow, one_mul, rankInner_greenCuspidal_thetaChar hT φ a b,
    hd, ← hdeg]
  -- `a = b ^ q ^ i` exactly when `φ a = φ b ^ q ^ i`.
  have h_iff (i : ℕ) : a = b ^ Fintype.card k ^ i ↔ φ a = φ b ^ Fintype.card k ^ i := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ← φ.injective.eq_iff, map_pow, Units.val_mk0,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  simp_rw [h_iff]
  exact sum_ite_eq_pow_card_pow hP hPm hx hS hSm hy

/-- **`τ_P` is orthogonal to `𝟙` if `P(1) ≠ 0`.** Let `T` be injective and `P` irreducible with
`P(0) ≠ 0`, `P(1) ≠ 0` and a root in `K`. Then `⟨τ_P, 𝟙⟩_{deg P} = 0`. -/
theorem rankInner_greenTau_constOne (hT : Function.Injective T) (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) (hP1 : P.eval 1 ≠ 0) :
    rankInner P.natDegree (greenTau T P) constOne = 0 := by
  classical
  obtain ⟨L, _, _, _, φ, a, rfl, hd⟩ := TauCeti.FiniteField.exists_algHom_units_eq hP hx
    fun h ↦ by simp [h, ← coeff_zero_eq_aeval_zero', hP0] at hx
  -- The root `a` is not `1`, as `1` is not a root of `P`.
  have ha : a ≠ 1 := fun h ↦ hP1 (by
    rw [h, Units.val_one, map_one, ← map_one (algebraMap k K), aeval_algebraMap_apply,
      map_eq_zero_iff _ (algebraMap k K).injective, coe_aeval_eq_eval] at hx
    exact hx)
  rw [greenTau_eq_units hP φ a hx hd, ← hd, rankInner_smul_left, rankInner_rankPart_left,
    ite_eq_left rfl, rankInner_greenCuspidal_thetaChar_constOne hT φ a, ite_eq_right ha,
    neg_zero, mul_zero]

/-- **`∂_{d,τ_P} 𝟙 = 0` if `P(1) ≠ 0`.** Under the hypotheses of `rankInner_greenTau_constOne`,
the adjoint of multiplication by `τ_P` kills the constant function `𝟙`. -/
theorem mulAdjoint_greenTau_constOne (hT : Function.Injective T) (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) (hP1 : P.eval 1 ≠ 0) :
    mulAdjoint P.natDegree (greenTau T P) constOne = 0 :=
  -- The block averages of `𝟙` are `𝟙`.
  ext fun c ↦ by
    rw [mulAdjoint_apply, blockAverage_constOne, rankInner_greenTau_constOne hT hP hP0 hx hP1,
      zero_apply]

end Irreducible

end TauCeti.HallAlgebra
