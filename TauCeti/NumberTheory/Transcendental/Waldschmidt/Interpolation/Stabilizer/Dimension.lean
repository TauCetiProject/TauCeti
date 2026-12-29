/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Degree
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Obstruction
import TauCeti.Data.Set.Card
import TauCeti.RingTheory.RootsOfUnity.PowFiber

/-!
# Philippon's inequality fails at every stabilizer when the residual subspace is everything

The zero estimate in the rank argument of Waldschmidt's lower bound for linear forms in logarithms
(W00 §9.2.3, Proposition 9.16) compares two inequalities. For an auxiliary polynomial `F` of
bidegree at most `T = (T₀, 2T₁)` on `G = 𝔾ₐ^(n+1) × 𝔾ₘ`, the differential-translation ideals
`I(r A, r S₀)` (`TauCeti.waldschmidtDifferentialTranslateIdeal`) with `A = S - S`, and an ideal
`p` containing the next ideal `I((r + 1) A, (r + 1) S₀)` with a zero in the torus, whose
stabilizer is `G* = U × μ_N`:

* if `dim K[z, Y] ⧸ I(r A, r S₀) ≤ dim G*`, then Philippon's inequality
  `binom(S₀ + ℓ, ℓ) · #((A + G*) / G*) · 𝓗(G*; T) ≤ 𝓗(G; T)` holds (file
  `TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Degree`), with `ℓ = 1` when the
  invariant direction is transverse to `p` and `ℓ = 0` otherwise;
* under the hypotheses of the rank argument it fails for the connected subgroups `U × 𝔾ₘ` and
  `U × {1}` on `W × 𝔾ₘ`, where `W` is spanned by the grid points of the residual subspace `V` and by
  `e₀` (file `TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Obstruction`).

The two are stated on different groups, `G` and `W × 𝔾ₘ`. They meet when the residual subspace is
the whole space, `V = Kᵐ` (`TauCeti.IsWaldschmidtResidual` for `⊤`), which is the case when no
proper subspace containing the coefficient vector satisfies the residual inequality: then
`W = Kᵐ`. This file combines them in that case, for all stabilizers, connected or not:

* for `G* = U × μ_N` with `N ≥ 1` the classes of `(π_U(s · y), α^s)` are at most `N` times as many
  as those of `(π_U(s · y), (α^s)^N)`, since `μ_N(K)` has at most `N` elements, so the bound for
  `U × {1}` transfers to `U × μ_N`;
* the tangent case `ℓ = 0` forces `e₀ ∈ U` and `N = 0`
  (`TauCeti.waldschmidtDerivation_mem_logarithmic_iff`): for `U ≠ Kᵐ` the count on the residual
  subspace rules it out, and for `U = Kᵐ` the ideal `p` lies in the coset ideal of `G` through its
  torus zero, which is zero, so `p = 0`, contradicting `F ∈ p` for `F ≠ 0`.

The result, `TauCeti.lt_ringKrullDim_quotient_waldschmidtDifferentialTranslateIdeal`, is that the
dimension hypothesis of Philippon's inequality fails at every step `r` and every such ideal `p`:
`dim G* < dim K[z, Y] ⧸ I(r A, r S₀)`. The dimension argument of the zero estimate (W00, Theorem
8.4), which produces a step `r` and an ideal `p` where this dimension inequality is reversed, is
not proved here, nor is the reduction from a proper residual subspace `V` to this case.

## Main results

* `TauCeti.waldschmidtMultidegree_top_lt_add_one_mul_ncard_mul_waldschmidtMultidegree`: for every
  `U` and `N`, `𝓗(G; T) < (S₀ + 1) · #((A + U × μ_N) / (U × μ_N)) · 𝓗(U × μ_N; T)`, the failure of
  Philippon's inequality in the transverse case.
* `TauCeti.waldschmidtMultidegree_top_lt_ncard_mul_waldschmidtMultidegree`: for every proper `U`
  containing `e₀`, `𝓗(G; T) < #((A + U × 𝔾ₘ) / (U × 𝔾ₘ)) · 𝓗(U × 𝔾ₘ; T)`, its failure in the
  tangent case.
* `TauCeti.false_of_ncard_mul_waldschmidtMultidegree_le`: Philippon's inequalities in the
  transverse and general cases do not both hold at the stabilizer of an ideal `p` as above.
* `TauCeti.lt_ringKrullDim_quotient_waldschmidtDifferentialTranslateIdeal`: the dimension of the
  stabilizer of every ideal `p` as above is smaller than `dim K[z, Y] ⧸ I(r A, r S₀)`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §8.2.3, Theorem 8.4, §8.4 (chapters by D. Roy), and §9.2.3, Proposition 9.16.
* P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355–383.
-/

public section

open MvPolynomial Module Set
open scoped Pointwise

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K]

/-- **Philippon's inequality fails in the tangent case.** Let `S ⊆ ℤᵐ` be finite, and let the
residual subspace for `S` and `T₀` be the whole space `Kᵐ`. For every proper subspace `U` containing
the direction `e₀` of the derivatives and every bidegree `T = (T₀, T₁)` with positive entries, the
subgroup `G* = U × 𝔾ₘ` violates Philippon's inequality for the tangent case:

`𝓗(G; T) < #{π_U(s · y) | s ∈ S - S} · 𝓗(U × 𝔾ₘ; T)`. -/
theorem waldschmidtMultidegree_top_lt_ncard_mul_waldschmidtMultidegree (b : Fin (n + 1) → K)
    {S : Set (Fin (n + 1) → ℤ)} (hS : S.Finite) {T : Fin 2 → ℕ} (hT₀ : 0 < T 0) (hT₁ : 0 < T 1)
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S (T 0) ⊤)
    {U : Submodule K (Fin (n + 1) → K)} (he₀ : Pi.single 0 1 ∈ U) (hU : U ≠ ⊤) :
    (⊤ : Submodule K (Fin (n + 1) → K)).waldschmidtMultidegree 0 T <
      ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' (S - S)).ncard *
        U.waldschmidtMultidegree 0 T := by
  have hW : (⊤ : Submodule K (Fin (n + 1) → K)).map (waldschmidtPointMap b) ⊔
      K ∙ Pi.single 0 1 = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_map_waldschmidtPointMap_sup b hV.mem).trans
      (finrank_top K _))
  have hlt : U < (⊤ : Submodule K (Fin (n + 1) → K)).map (waldschmidtPointMap b) ⊔
      K ∙ Pi.single 0 1 := by
    rw [hW]
    exact lt_top_iff_ne_top.mpr hU
  have h := mul_pow_lt_mul_ncard_image_mkQ_waldschmidtPoint b hS hV he₀ hlt one_ne_zero
  have hSS : (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ (⊤ : Submodule K (Fin (n + 1) → K))} = S - S :=
    by simp
  rw [one_nsmul, hSS, finrank_top, finrank_fin_fun] at h
  have hd : finrank K U ≤ n + 1 := (Submodule.finrank_le U).trans_eq (finrank_fin_fun K)
  rw [Submodule.waldschmidtMultidegree_top_zero, Submodule.waldschmidtMultidegree_zero]
  calc (n + 2) * T 0 ^ (n + 1) * T 1
      = (n + 1 + 1) * T 0 ^ (n + 1 - finrank K U) * T 0 ^ finrank K U * T 1 := by
        rw [show T 0 ^ (n + 1) = T 0 ^ (n + 1 - finrank K U) * T 0 ^ finrank K U by
          rw [← pow_add, Nat.sub_add_cancel hd]]
        ring
    _ < (finrank K U + 1) * ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' (S - S)).ncard *
          T 0 ^ finrank K U * T 1 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h (pow_pos hT₀ _)) hT₁
    _ = _ := by ring

variable [CharZero K]

/-- **Philippon's inequality fails in the transverse case.** Under the hypotheses of the rank
argument, with residual subspace the whole space `Kᵐ`: the `α_j` have multiplicative rank at least
`m - 1`, `S ⊆ ℤᵐ` has `‖s‖∞ < T₀ / 4`, `T₁ > 0`, `S₀ + 1 ≥ 2 T₀`,
`(S₀ + 1) #S > (m + 1) T₀^m (2T₁)`, and either `β₀ ≠ 0` or `(S - S)[2]` meets the line through
the coefficient vector `(β₁, …, β_{m-1}, -1)` only in `0`. Then for every subspace `U` and every
`N`, with `T = (T₀, 2T₁)`, the subgroup `G* = U × μ_N` violates Philippon's inequality for the
transverse case:

`𝓗(G; T) < (S₀ + 1) · #{(π_U(s · y), (α^s)^N) | s ∈ S - S} · 𝓗(U × μ_N; T)`. -/
theorem waldschmidtMultidegree_top_lt_add_one_mul_ncard_mul_waldschmidtMultidegree
    (b : Fin (n + 1) → K) (α : Fin (n + 1) → Kˣ)
    (hα : n + 1 ≤ finrank ℤ (Submodule.span ℤ (range fun j ↦ Additive.ofMul (α j))) + 1)
    {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ} (hS : ∀ s ∈ S, ∀ i, 4 * |s i| < T₀)
    (hT₁ : 0 < T₁) (hS₀ : 2 * T₀ ≤ S₀ + 1)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ ⊤)
    (U : Submodule K (Fin (n + 1) → K)) (N : ℕ) :
    (⊤ : Submodule K (Fin (n + 1) → K)).waldschmidtMultidegree 0 ![T₀, 2 * T₁] <
      (S₀ + 1) * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), (∏ j, α j ^ s j) ^ N)) ''
        (S - S)).ncard * U.waldschmidtMultidegree N ![T₀, 2 * T₁] := by
  have hSS : (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ (⊤ : Submodule K (Fin (n + 1) → K))} = S - S :=
    by simp
  have hpos : 0 < S.ncard := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  rw [Submodule.waldschmidtMultidegree_top_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases eq_or_ne N 0 with rfl | hN
  · -- `U × 𝔾ₘ`: the count of `Obstruction.lean` for the classes modulo `U`.
    obtain ⟨s₀, hs₀⟩ := (ncard_pos (finite_of_ncard_pos hpos)).mp hpos
    have hT₀ : 0 < T₀ := by
      have := hS s₀ hs₀ 0
      have := abs_nonneg (s₀ 0)
      omega
    have h := mul_pow_lt_add_one_mul_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint b hT₀ hT₁ hS₀
      hcard hb hV U
    rw [hSS, finrank_top, finrank_fin_fun] at h
    simp only [pow_zero, Submodule.waldschmidtMultidegree_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, ncard_image_prodMk_const]
    have h2 : 0 < 2 * T₁ := by omega
    calc (n + 1 + 1) * T₀ ^ (n + 1) * (2 * T₁)
        < (S₀ + 1) * ((finrank K U + 1) * T₀ ^ finrank K U *
            ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' (S - S)).ncard) * (2 * T₁) :=
          Nat.mul_lt_mul_of_pos_right h h2
      _ = _ := by ring
  · -- `U × μ_N`, `N ≥ 1`: the count for `U × {1}`, and at most `N` classes over each class.
    have h := mul_pow_mul_lt_add_one_mul_ncard_image_mul_pow b α hα hS hcard hb
      hV.mul_ncard_image_mkQ_le U
    rw [hSS, finrank_top, finrank_fin_fun] at h
    have hc := ncard_image_le_mul_ncard_image_pow (S - S) (fun s ↦ U.mkQ (waldschmidtPoint b s))
      (fun s ↦ ∏ j, α j ^ s j) hN
    rw [Submodule.waldschmidtMultidegree_of_ne_zero U hN, Matrix.cons_val_zero]
    calc (n + 2) * T₀ ^ (n + 1) * (2 * T₁)
        < (S₀ + 1) * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), ∏ j, α j ^ s j)) ''
            (S - S)).ncard * T₀ ^ finrank K U := h
      _ ≤ (S₀ + 1) * (N * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), (∏ j, α j ^ s j) ^ N)) ''
            (S - S)).ncard) * T₀ ^ finrank K U := by gcongr
      _ = _ := by ring

variable [IsAlgClosed K]

/-- **Philippon's inequalities fail at every stabilizer.** Let `K` be algebraically closed of
characteristic zero, and assume the hypotheses of the rank argument with residual subspace the
whole space `Kᵐ`: the `α_j` have multiplicative rank at least `m - 1`, `S ⊆ ℤᵐ` has
`‖s‖∞ < T₀ / 4`, `T₁ > 0`, `S₀ + 1 ≥ 2 T₀`, `(S₀ + 1) #S > (m + 1) T₀^m (2T₁)`, and either
`β₀ ≠ 0` or `(S - S)[2]` meets the line through `(β₁, …, β_{m-1}, -1)` only in `0`. Let `F ≠ 0`,
let `r ∈ ℕ`, and let `p` contain `I((r + 1) (S - S), (r + 1) S₀)` and have a zero `x` in the
torus; write its stabilizer as `U × μ_N` and let `c` be the number of classes
`(π_U(s · y), (α^s)^N)`, `s ∈ S - S`. Then Philippon's inequality
`c 𝓗(U × μ_N; T₀, 2T₁) ≤ 𝓗(G; T₀, 2T₁)` and, when the invariant direction is transverse to `p`,
its transverse form `(S₀ + 1) c 𝓗(U × μ_N; T₀, 2T₁) ≤ 𝓗(G; T₀, 2T₁)` do not both hold. -/
theorem false_of_ncard_mul_waldschmidtMultidegree_le (b : Fin (n + 1) → K)
    (α : Fin (n + 1) → Kˣ)
    (hα : n + 1 ≤ finrank ℤ (Submodule.span ℤ (range fun j ↦ Additive.ofMul (α j))) + 1)
    {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ} (hS : ∀ s ∈ S, ∀ i, 4 * |s i| < T₀)
    (hT₁ : 0 < T₁) (hS₀ : 2 * T₀ ≤ S₀ + 1)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ ⊤)
    {F : MvPolynomial (Option (Fin (n + 1))) K} (hF0 : F ≠ 0)
    (r : ℕ) {p : Ideal (MvPolynomial (Option (Fin (n + 1))) K)}
    (hnext : waldschmidtDifferentialTranslateIdeal α b F ((r + 1) • (S - S)) ((r + 1) * S₀) ≤ p)
    {x : Option (Fin (n + 1)) → K} (hx : x ∈ zeroLocus K p) (ha : x none ≠ 0)
    (hle₁ : (∃ Q ∈ p, waldschmidtDerivation Q ∉ p) →
      (S₀ + 1) * ((fun s ↦ (p.waldschmidtStabilizerDirections.mkQ (waldschmidtPoint b s),
        (∏ j, α j ^ s j) ^ Nat.card p.waldschmidtTorusStabilizer)) '' (S - S)).ncard *
        p.waldschmidtStabilizerDirections.waldschmidtMultidegree
          (Nat.card p.waldschmidtTorusStabilizer) ![T₀, 2 * T₁] ≤
      (⊤ : Submodule K (Fin (n + 1) → K)).waldschmidtMultidegree 0 ![T₀, 2 * T₁])
    (hle₀ : ((fun s ↦ (p.waldschmidtStabilizerDirections.mkQ (waldschmidtPoint b s),
        (∏ j, α j ^ s j) ^ Nat.card p.waldschmidtTorusStabilizer)) '' (S - S)).ncard *
        p.waldschmidtStabilizerDirections.waldschmidtMultidegree
          (Nat.card p.waldschmidtTorusStabilizer) ![T₀, 2 * T₁] ≤
      (⊤ : Submodule K (Fin (n + 1) → K)).waldschmidtMultidegree 0 ![T₀, 2 * T₁]) :
    False := by
  have hpos : 0 < S.ncard := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  have hSfin : S.Finite := finite_of_ncard_pos hpos
  obtain ⟨s₀, hs₀⟩ := (ncard_pos hSfin).mp hpos
  have hT₀ : 0 < T₀ := by
    have := hS s₀ hs₀ 0
    have := abs_nonneg (s₀ 0)
    omega
  by_cases hD : ∃ Q ∈ p, waldschmidtDerivation Q ∉ p
  · exact (hle₁ hD).not_gt
      (waldschmidtMultidegree_top_lt_add_one_mul_ncard_mul_waldschmidtMultidegree b α hα hS hT₁
        hS₀ hcard hb hV _ _)
  -- The invariant direction is tangent to `p`: its stabilizer is `U × 𝔾ₘ` with `e₀ ∈ U`.
  simp only [not_exists, not_and, not_not] at hD
  obtain ⟨he₀, hN⟩ := waldschmidtDerivation_mem_logarithmic_iff.mp
    (Derivation.mem_logarithmic_iff.mpr hD)
  rw [hN] at hle₀
  simp only [pow_zero, ncard_image_prodMk_const] at hle₀
  by_cases hU : p.waldschmidtStabilizerDirections = ⊤
  · -- For `U = Kᵐ` the ideal `p` lies in the coset ideal of `G`, which is zero.
    have hp := p.le_waldschmidtCosetIdeal_stabilizer hx ha
    rw [hU, hN, Submodule.waldschmidtCosetIdeal_top_zero, le_bot_iff] at hp
    have h0 : (0 : Fin (n + 1) → ℤ) ∈ (r + 1) • (S - S) :=
      Set.nsmul_subset_nsmul_right (by simpa using Set.sub_mem_sub hs₀ hs₀) (Nat.zero_le _)
        (by rw [zero_nsmul]; exact Set.mem_zero.mpr rfl)
    have hFp := hnext (waldschmidtTranslate_iterate_mem_waldschmidtDifferentialTranslateIdeal α b
      F h0 (Nat.zero_le _))
    rw [hp, Function.iterate_zero_apply, waldschmidtTranslate_zero, AlgHom.id_apply,
      Ideal.mem_bot] at hFp
    exact hF0 hFp
  · exact hle₀.not_gt (waldschmidtMultidegree_top_lt_ncard_mul_waldschmidtMultidegree b hSfin
      (by simpa using hT₀) (by simpa using hT₁) (by simpa using hV) he₀ hU)

/-- **The dimension hypothesis of Philippon's inequality fails at every stabilizer.** Let `K` be
algebraically closed of characteristic zero, and assume the hypotheses of the rank argument with
residual subspace the whole space `Kᵐ`: the `α_j` have multiplicative rank at least `m - 1`,
`S ⊆ ℤᵐ` has `‖s‖∞ < T₀ / 4`, `T₁ > 0`, `S₀ + 1 ≥ 2 T₀`, `(S₀ + 1) #S > (m + 1) T₀^m (2T₁)`, and
either `β₀ ≠ 0` or `(S - S)[2]` meets the line through `(β₁, …, β_{m-1}, -1)` only in `0`. Let
`F ≠ 0` have bidegree at most `(T₀, 2T₁)`, let `r ∈ ℕ`, and let `p` contain
`I((r + 1) (S - S), (r + 1) S₀)` and have a zero `x` in the torus; write its stabilizer as
`U × μ_N`. Then the dimension of the stabilizer, `dim U + 1` if `N = 0` and `dim U` otherwise, is
smaller than `dim K[z, Y] ⧸ I(r (S - S), r S₀)`. -/
theorem lt_ringKrullDim_quotient_waldschmidtDifferentialTranslateIdeal (b : Fin (n + 1) → K)
    (α : Fin (n + 1) → Kˣ)
    (hα : n + 1 ≤ finrank ℤ (Submodule.span ℤ (range fun j ↦ Additive.ofMul (α j))) + 1)
    {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ} (hS : ∀ s ∈ S, ∀ i, 4 * |s i| < T₀)
    (hT₁ : 0 < T₁) (hS₀ : 2 * T₀ ≤ S₀ + 1)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ ⊤)
    {F : MvPolynomial (Option (Fin (n + 1))) K} (hF0 : F ≠ 0)
    (hF : F ∈ MvPolynomial.multiWeightFiltration K (waldschmidtWeight (Fin (n + 1)))
      ![T₀, 2 * T₁])
    (r : ℕ) {p : Ideal (MvPolynomial (Option (Fin (n + 1))) K)}
    (hnext : waldschmidtDifferentialTranslateIdeal α b F ((r + 1) • (S - S)) ((r + 1) * S₀) ≤ p)
    {x : Option (Fin (n + 1)) → K} (hx : x ∈ zeroLocus K p) (ha : x none ≠ 0) :
    ((finrank K p.waldschmidtStabilizerDirections +
        if Nat.card p.waldschmidtTorusStabilizer = 0 then 1 else 0 : ℕ) : WithBot ℕ∞) <
      ringKrullDim (MvPolynomial (Option (Fin (n + 1))) K ⧸
        waldschmidtDifferentialTranslateIdeal α b F (r • (S - S)) (r * S₀)) := by
  have hpos : 0 < S.ncard := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  have hSfin : S.Finite := finite_of_ncard_pos hpos
  obtain ⟨s₀, hs₀⟩ := (ncard_pos hSfin).mp hpos
  have hT₀ : 0 < T₀ := by
    have := hS s₀ hs₀ 0
    have := abs_nonneg (s₀ 0)
    omega
  have hT : ∀ k, (![T₀, 2 * T₁] : Fin 2 → ℕ) k ≠ 0 := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  refine lt_of_not_ge fun hdim ↦ false_of_ncard_mul_waldschmidtMultidegree_le b α hα hS hT₁ hS₀
    hcard hb hV hF0 r hnext hx ha (fun hD ↦ ?_) ?_
  · exact add_one_mul_ncard_mul_waldschmidtMultidegree_le α b F r S₀ p (hSfin.sub hSfin) hx ha hD
      hnext hT hF hdim
  · exact ncard_mul_waldschmidtMultidegree_le α b F r S₀ p (hSfin.sub hSfin) hx ha hnext hT hF hdim

end TauCeti
