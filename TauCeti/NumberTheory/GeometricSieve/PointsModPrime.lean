/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Data.Rat.ZMultiples
import TauCeti.RingTheory.KrullDimension.GenericFiber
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
(`TauCeti.ringKrullDim_quotient_map_intCast_add_one_le`).

The proof needs no spreading out of the generic fibre. A linear Noether normalization
`ℚ[y₁, …, y_e] → ℚ[x₁, …, xₙ] ⧸ I ℚ[x₁, …, xₙ]`, with `e ≤ d` and the `yᵢ` linear forms in the
`xⱼ` rescaled to have integer coefficients, makes every `xⱼ` integral over `ℚ[y]`. Clearing
denominators in its equation gives `Gⱼ ∈ ℤ[x₁, …, xₙ]`, of which a nonzero integer multiple lies
in `I`, that is a polynomial in `xⱼ` over `ℤ[y]` whose leading coefficient is a nonzero integer
`cⱼ`. For `p` dividing none of these integers, a point of `Y(𝔽_p)` is determined, up to at most
`∏ⱼ deg_{xⱼ} Gⱼ` choices, by the values of the forms `yᵢ` at it, so
`#Y(𝔽_p) ≤ (∏ⱼ deg_{xⱼ} Gⱼ) · p ^ e`.

## Main results

* `TauCeti.GeometricSieve.exists_ncard_zmod_points_le_of_ringKrullDim_map_le`: the bound when the
  generic fibre has dimension at most `d`.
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
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, AlgHom.toRingHom_eq_coe,
      ← AlgHom.comp_toRingHom, comp_aeval, AlgHom.coe_toRingHom,
      aeval_X] at h
    rwa [Polynomial.IsRoot, Polynomial.eval_map]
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
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          smul_eq_mul, mul_comm]

/-- Rescaling a module-finite linear normalization by a common denominator of its coefficients
keeps it module-finite, and makes its coefficients integers. -/
private theorem exists_finite_aeval_intCast [Fintype ι] {A : Type*} [CommRing A] [Algebra ℚ A]
    {e : ℕ} (x : ι → A) (Cq : Matrix (Fin e) ι ℚ)
    (hC : (aeval (R := ℚ) fun i ↦ ∑ j, Cq i j • x j).Finite) :
    ∃ M : Matrix (Fin e) ι ℤ, (aeval (R := ℚ) fun i ↦ ∑ j, (M i j : ℚ) • x j).Finite := by
  obtain ⟨D, -, hden⟩ :=
    Rat.exists_forall_mem_zmultiples_inv_natCast fun ij : Fin e × ι ↦ Cq ij.1 ij.2
  choose m hm using fun i j ↦ AddSubgroup.mem_zmultiples_iff.mp (hden (i, j))
  refine ⟨m, AlgHom.Finite.of_comp_finite (f := aeval fun i ↦ (D : ℚ)⁻¹ • X i) ?_⟩
  convert hC using 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X, map_smul, Finset.smul_sum, smul_smul, ← hm,
    zsmul_eq_mul, mul_comm]

/-- **Points modulo `p` of the integral equations of a variety over `ℚ`.** If `ℚ[ι] ⧸ J` has
Krull dimension at most `d`, there are integral polynomials `G j` lying in `J` whose common zeros
in `𝔽_p ^ ι` number `O(p ^ d)` for all large primes `p`. -/
private theorem exists_map_mem_forall_ncard_le [Finite ι] (J : Ideal (MvPolynomial ι ℚ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ J) ≤ d) :
    ∃ (G : ι → MvPolynomial ι ℤ) (K M₀ : ℕ), (∀ j, map (Int.castRingHom ℚ) (G j) ∈ J) ∧
      ∀ p : ℕ, p.Prime → M₀ < p → {a : ι → ZMod p | ∀ j, aeval a (G j) = 0}.ncard ≤ K * p ^ d := by
  classical
  let := Fintype.ofFinite ι
  by_cases hJ : J = ⊤
  · -- The unit ideal: take `G j = 1`, which has no zeros unless `ι` is empty.
    refine ⟨fun _ ↦ 1, 1, 0, fun _ ↦ hJ ▸ Submodule.mem_top, fun p hp _ ↦ ?_⟩
    have := Fact.mk hp
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact (Set.ncard_le_one_of_subsingleton _).trans (by simpa using Nat.one_le_pow _ _ hp.pos)
    · simp
  have : Nontrivial (MvPolynomial ι ℚ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let x : ι → MvPolynomial ι ℚ ⧸ J := fun j ↦ Ideal.Quotient.mk J (X j)
  have hx : (aeval (R := ℚ) x).Finite := by
    have heq : aeval (R := ℚ) x = Ideal.Quotient.mkₐ ℚ J :=
      MvPolynomial.algHom_ext fun _ ↦ by simp [x]
    rw [heq]
    exact AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℚ J)
  obtain ⟨e, -, Cq, -, hCq, hdim⟩ := exists_linear_normalization_of_finite x hx
  have hed : e ≤ d := by exact_mod_cast hdim ▸ hd
  obtain ⟨M, hM⟩ := exists_finite_aeval_intCast x Cq hCq
  -- The integral linear forms `L` of the normalization, read through `ℤ[ι] → ℚ[ι] ⧸ J`.
  let L : Fin e → MvPolynomial ι ℤ := fun i ↦ ∑ j, C (M i j) * X j
  have hL : ((Ideal.Quotient.mk J).comp (map (Int.castRingHom ℚ))).comp (aeval L).toRingHom =
      (aeval fun i ↦ ∑ j, (M i j : ℚ) • x j).toRingHom.comp (map (Int.castRingHom ℚ)) :=
    MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ by
      simp [L, x, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  choose Q c hc hQ hQz using fun j ↦
    (RingHom.Finite.to_isIntegral hM (x j)).exists_leadingCoeff_eq_C_eval₂_eq_zero
  refine ⟨fun j ↦ (Q j).eval₂ (aeval L).toRingHom (X j), ∏ j, (Q j).natDegree,
    Finset.univ.sup fun j ↦ (c j).natAbs, fun j ↦ ?_, fun p hp hpM ↦ ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, Polynomial.hom_eval₂, hL]
    simpa [x] using hQz j
  · have := Fact.mk hp
    refine (ncard_setOf_forall_aeval_eval₂_eq_zero_le L Q c hQ fun j hcj ↦ hc j ?_).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hed))
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcj) ?_
    simpa using (Finset.le_sup (f := fun j ↦ (c j).natAbs) (Finset.mem_univ j)).trans_lt hpM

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
  obtain ⟨G, K, M₀, hG, hcount⟩ := exists_map_mem_forall_ncard_le _ hd
  -- Each `G j` has a nonzero integer multiple `n j * G j` in `I`.
  choose n hn hnG using fun j ↦ exists_C_mul_mem_of_map_mem I (hG j)
  refine ⟨K, max M₀ (Finset.univ.sup fun j ↦ (n j).natAbs), fun p hp hpM ↦ ?_⟩
  have := Fact.mk hp
  refine (Set.ncard_le_ncard (fun a ha ↦ Set.mem_ofPred.mpr fun j ↦ ?_) (Set.toFinite _)).trans
    (hcount p hp ((le_max_left _ _).trans_lt hpM))
  have h := ha _ (hnG j)
  rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast] at h
  refine (mul_eq_zero.mp h).resolve_left fun hnj ↦ hn j ?_
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnj) ?_
  simpa using ((Finset.le_sup (f := fun j ↦ (n j).natAbs) (Finset.mem_univ j)).trans
    (le_max_right _ _)).trans_lt hpM

/-- **Uniform bound for points of a subscheme modulo `p`.** Let `Y = Spec (ℤ[ι] ⧸ I)` have Krull
dimension at most `d + 1`; for `ι` of cardinality `n` this says that `Y` has codimension at least
`n - d` in `𝔸ⁿ_ℤ`. Then there are constants `K` and `M₀` such that `#Y(𝔽_p) ≤ K · p ^ d` for
every prime `p > M₀`. -/
theorem exists_ncard_zmod_points_le [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℤ ⧸ I) ≤ d + 1) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0}.ncard ≤ K * p ^ d := by
  refine exists_ncard_zmod_points_le_of_ringKrullDim_map_le I ?_
  have h := (ringKrullDim_quotient_map_intCast_add_one_le I).trans hd
  generalize ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) = D at h ⊢
  induction D using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe D =>
    norm_cast at h ⊢
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h

end TauCeti.GeometricSieve
