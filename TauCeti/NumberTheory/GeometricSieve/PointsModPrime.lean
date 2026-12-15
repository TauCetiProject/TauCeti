/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Data.ZMod.IntCast
import TauCeti.RingTheory.Jacobson.DimensionLEOne
import TauCeti.RingTheory.KrullDimension.GenericFiber
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.NoetherNormalization

/-!
# Points of an affine scheme over `ℤ` modulo large primes

Let `Y = Spec (ℤ[x₁, …, xₙ] ⧸ I)` be a closed subscheme of `𝔸ⁿ_ℤ` of codimension at least `k`,
that is, `dim (ℤ[x₁, …, xₙ] ⧸ I) ≤ n + 1 - k`, where `k ≤ n`. Then there are constants `C` and
`M₀` such that `#Y(𝔽_p) ≤ C · p ^ (n - k)` for every prime `p > M₀`. This is the uniform bound on
residue sets that the small-prime half of the geometric sieve takes as its input.

Only large primes are covered: the vertical fibre `Y = V(p₀)` has codimension one and
`#Y(𝔽_{p₀}) = p₀ ⁿ`. The codimension is that of `Y` in `𝔸ⁿ_ℤ`, of dimension `n + 1`, and
bounds the dimension `d` of the generic fibre `Y_ℚ` by `n - k`
(`TauCeti.ringKrullDim_quotient_map_map_algebraMap_add_one_le`).

The proof needs no spreading out of the generic fibre. A linear Noether normalization
`ℚ[y₁, …, y_e] → ℚ[x₁, …, xₙ] ⧸ I ℚ[x₁, …, xₙ]`, with `e ≤ d` and the `yᵢ` linear forms in the
`xⱼ` rescaled to have integer coefficients, makes every `xⱼ` integral over `ℚ[y]`. Clearing
denominators in its equation gives `Qⱼ ∈ ℤ[y₁, …, y_e][T]` whose leading coefficient is a nonzero
integer `cⱼ`, such that a nonzero integer multiple of `Gⱼ = Qⱼ(L; xⱼ) ∈ ℤ[x₁, …, xₙ]` lies in `I`,
where `L` is the tuple of forms `yᵢ`. For `p` dividing none of these integers, a point of
`Y(𝔽_p)` is determined, up to at most `∏ⱼ deg Qⱼ` choices, by the values of the forms `yᵢ` at it,
so `#Y(𝔽_p) ≤ (∏ⱼ deg Qⱼ) · p ^ e`.

## Main results

* `TauCeti.GeometricSieve.exists_leadingCoeff_eq_C_mul_eval₂_mem`: the integral equations `Qⱼ`
  and forms `L` above, which the large-prime half of the geometric sieve also uses.
* `TauCeti.GeometricSieve.exists_ncard_zmod_points_le_of_ringKrullDim_map_le`: the bound when the
  generic fibre has dimension at most `d`.
* `TauCeti.GeometricSieve.ringKrullDim_quotient_map_map_intCastRingHom_le`: if `Y` has dimension
  at most `d + 1`, its generic fibre has dimension at most `d`.
* `TauCeti.GeometricSieve.exists_ncard_zmod_points_le`: the bound when `Y` has dimension at most
  `d + 1`, that is, codimension at least `n - d` in `𝔸ⁿ_ℤ`.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, proof of Theorem 3.3.
-/

public section

open MvPolynomial

namespace TauCeti.GeometricSieve

variable {ι : Type*}

/-- Points of `𝔽_p ^ ι` killed by polynomials `Gⱼ = Qⱼ(L; xⱼ)`, each a polynomial in `xⱼ` over
`ℤ[y₁, …, y_e]` evaluated at `y = L` with leading coefficient a nonzero integer modulo `p`, number
at most `(∏ⱼ deg Qⱼ) · p ^ e`: the values of `L` leave at most `deg Qⱼ` choices of each coordinate
`xⱼ`. -/
private theorem ncard_setOf_forall_aeval_eval₂_eq_zero_le [Fintype ι] {e : ℕ}
    (L : Fin e → MvPolynomial ι ℤ) (Q : ι → Polynomial (MvPolynomial (Fin e) ℤ)) (c : ι → ℤ)
    (hQ : ∀ j, (Q j).leadingCoeff = C (c j)) {p : ℕ} [Fact p.Prime]
    (hc : ∀ j, (c j : ZMod p) ≠ 0) :
    {a : ι → ZMod p | ∀ j, aeval a ((Q j).eval₂ (aeval L).toRingHom (X j)) = 0}.ncard ≤
      (∏ j, (Q j).natDegree) * p ^ e := by
  classical
  -- The polynomial in `xⱼ` left over once the values `b` of `L` are fixed.
  let R (b : Fin e → ZMod p) (j : ι) : Polynomial (ZMod p) :=
    (Q j).map (aeval (R := ℤ) b).toRingHom
  have hR (b) (j) : R b j ≠ 0 := by
    intro h0
    have h := congrArg (fun q ↦ q.coeff (Q j).natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hQ, Polynomial.coeff_zero] at h
    exact hc j (by simpa using h)
  have hsub : {a : ι → ZMod p | ∀ j, aeval a ((Q j).eval₂ (aeval L).toRingHom (X j)) = 0} ⊆
      ↑(Finset.univ.biUnion fun b ↦ Fintype.piFinset fun j ↦ (R b j).roots.toFinset) := by
    intro a ha
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe, Fintype.mem_piFinset, Multiset.mem_toFinset]
    refine ⟨fun i ↦ aeval a (L i), fun j ↦ (Polynomial.mem_roots (hR _ j)).mpr ?_⟩
    have h := ha j
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    simpa [R, Polynomial.eval_map, ← AlgHom.comp_toRingHom, comp_aeval] using h
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ b : Fin e → ZMod p, (Fintype.piFinset fun j ↦ (R b j).roots.toFinset).card
      ≤ ∑ _b : Fin e → ZMod p, ∏ j, (Q j).natDegree := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [Fintype.card_piFinset]
        exact Finset.prod_le_prod fun j _ ↦ (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le))
    _ = (∏ j, (Q j).natDegree) * p ^ e := by
        simp [mul_comm]

/-- **Integral equations of a Noether normalization.** Let `I` be an ideal of `ℤ[ι]` whose generic
fibre `ℚ[ι] ⧸ I ℚ[ι]` has Krull dimension at most `d`. There are integral linear forms
`Lᵢ = ∑ₖ Mᵢₖ xₖ`, `i < e`, with `e ≤ d`, and for each coordinate `xⱼ` a polynomial
`Qⱼ ∈ ℤ[y₁, …, y_e][T]` whose leading coefficient is a nonzero integer `cⱼ`, such that a nonzero
integer multiple of `Qⱼ(L; xⱼ)` lies in `I`. -/
theorem exists_leadingCoeff_eq_C_mul_eval₂_mem [Fintype ι] (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d) :
    ∃ (e : ℕ) (M : Matrix (Fin e) ι ℤ) (Q : ι → Polynomial (MvPolynomial (Fin e) ℤ))
      (c n : ι → ℤ), e ≤ d ∧ (∀ j, c j ≠ 0) ∧ (∀ j, (Q j).leadingCoeff = C (c j)) ∧
      (∀ j, n j ≠ 0) ∧ ∀ j,
        C (n j) * (Q j).eval₂ (aeval fun i ↦ ∑ k, C (M i k) * X k).toRingHom (X j) ∈ I := by
  classical
  set J := I.map (map (Int.castRingHom ℚ))
  by_cases hJ : J = ⊤
  · -- The empty generic fibre: a nonzero integer lies in `I`, and `Qⱼ = 1` will do.
    obtain ⟨m, hm, hmI⟩ := exists_C_mul_mem_of_map_mem (K := ℚ) I (g := 1)
      (by rw [map_one, algebraMap_int_eq]; exact (Ideal.eq_top_iff_one J).mp hJ)
    refine ⟨0, 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ m, Nat.zero_le _, fun _ ↦ one_ne_zero,
      fun _ ↦ by simp, fun _ ↦ nonZeroDivisors.ne_zero hm, fun _ ↦ by simpa using hmI⟩
  have : Nontrivial (MvPolynomial ι ℚ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let x : ι → MvPolynomial ι ℚ ⧸ J := fun j ↦ Ideal.Quotient.mk J (X j)
  have hx : (aeval (R := ℚ) x).Finite := by
    have heq : aeval (R := ℚ) x = Ideal.Quotient.mkₐ ℚ J :=
      MvPolynomial.algHom_ext fun _ ↦ by simp [x]
    rw [heq]
    exact AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℚ J)
  obtain ⟨e, -, Cq, -, hCq, hdim⟩ := exists_linear_normalization_of_finite x hx
  have hed : e ≤ d := by exact_mod_cast hdim ▸ hd
  obtain ⟨M, hM⟩ := exists_finite_aeval_sum_algebraMap_smul (R := ℤ) x Cq hCq
  -- The integral linear forms `L` of the normalization, read through `ℤ[ι] → ℚ[ι] ⧸ J`.
  let L : Fin e → MvPolynomial ι ℤ := fun i ↦ ∑ k, C (M i k) * X k
  have hL : ((Ideal.Quotient.mk J).comp (map (Int.castRingHom ℚ))).comp (aeval L).toRingHom =
      (aeval fun i ↦ ∑ k, algebraMap ℤ ℚ (M i k) • x k).toRingHom.comp
        (map (Int.castRingHom ℚ)) :=
    MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ by
      simp [L, x, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  choose Q c hc hQ hQz using fun j ↦
    (RingHom.Finite.to_isIntegral hM (x j)).exists_leadingCoeff_eq_C_eval₂_eq_zero (R := ℤ)
  -- Each `Qⱼ(L; xⱼ)` lies in `J`, so a nonzero integer multiple of it lies in `I`.
  have hG (j : ι) : map (Int.castRingHom ℚ) ((Q j).eval₂ (aeval L).toRingHom (X j)) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, Polynomial.hom_eval₂, hL]
    simpa [x] using hQz j
  choose n hn hnG using fun j ↦ exists_C_mul_mem_of_map_mem I (hG j)
  exact ⟨e, M, Q, c, n, hed, fun j ↦ nonZeroDivisors.ne_zero (hc j), hQ,
    fun j ↦ nonZeroDivisors.ne_zero (hn j), hnG⟩

/-- **Points modulo large primes of a scheme with small generic fibre.** Let `I` be an ideal of
`ℤ[ι]` such that the generic fibre `ℚ[ι] ⧸ I ℚ[ι]` of `Y = Spec (ℤ[ι] ⧸ I)` has Krull dimension at
most `d`. Then there are constants `K` and `M₀` such that `#Y(𝔽_p) ≤ K · p ^ d` for every prime
`p > M₀`. -/
theorem exists_ncard_zmod_points_le_of_ringKrullDim_map_le [Finite ι]
    (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0}.ncard ≤ K * p ^ d := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨e, M, Q, c, n, hed, hc, hQ, hn, hnG⟩ := exists_leadingCoeff_eq_C_mul_eval₂_mem I hd
  obtain ⟨M₀, hM₀⟩ := ZMod.exists_forall_intCast_ne_zero (c := Sum.elim c n)
    (by rintro (j | j) <;> simp [hc, hn])
  refine ⟨∏ j, (Q j).natDegree, M₀, fun p hp hpM ↦ ?_⟩
  have := Fact.mk hp
  -- A point of `Y(𝔽_p)` is killed by each `Qⱼ(L; xⱼ)`, since `p` does not divide `nⱼ`.
  refine (Set.ncard_le_ncard (fun a ha ↦ Set.mem_ofPred.mpr fun j ↦ ?_) (Set.toFinite _)).trans
    ((ncard_setOf_forall_aeval_eval₂_eq_zero_le (fun i ↦ ∑ k, C (M i k) * X k) Q c hQ
      fun j ↦ hM₀ p hpM (.inl j)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hed)))
  have h := ha _ (hnG j)
  rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast] at h
  exact (mul_eq_zero.mp h).resolve_left (hM₀ p hpM (.inr j))

/-- If `Y = Spec (ℤ[ι] ⧸ I)` has Krull dimension at most `d + 1`, its generic fibre
`ℚ[ι] ⧸ I ℚ[ι]` has Krull dimension at most `d`. -/
theorem ringKrullDim_quotient_map_map_intCastRingHom_le [Finite ι] (I : Ideal (MvPolynomial ι ℤ))
    {d : ℕ} (hd : ringKrullDim (MvPolynomial ι ℤ ⧸ I) ≤ d + 1) :
    ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d := by
  have h := (ringKrullDim_quotient_map_map_algebraMap_add_one_le (K := ℚ) Int.not_isField I).trans
    hd
  rw [algebraMap_int_eq] at h
  generalize ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) = D at h ⊢
  induction D using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe D =>
    norm_cast at h ⊢
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h

/-- **Uniform bound for points of a subscheme modulo `p`.** Let `Y = Spec (ℤ[ι] ⧸ I)` have Krull
dimension at most `d + 1`; for `ι` of cardinality `n` this says that `Y` has codimension at least
`n - d` in `𝔸ⁿ_ℤ`. Then there are constants `K` and `M₀` such that `#Y(𝔽_p) ≤ K · p ^ d` for
every prime `p > M₀`. -/
theorem exists_ncard_zmod_points_le [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℤ ⧸ I) ≤ d + 1) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0}.ncard ≤ K * p ^ d :=
  exists_ncard_zmod_points_le_of_ringKrullDim_map_le I
    (ringKrullDim_quotient_map_map_intCastRingHom_le I hd)

end TauCeti.GeometricSieve
