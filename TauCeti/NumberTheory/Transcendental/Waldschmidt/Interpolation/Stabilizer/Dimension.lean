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
# Philippon's inequality fails at every stabilizer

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

This file states the failure, with the degree `𝓗(W × 𝔾ₘ; T)` of `W × 𝔾ₘ`, of the transverse
inequality for every subgroup `U × μ_N`, connected or not, and of the general inequality for every
`U × 𝔾ₘ` with `e₀ ∈ U` and `U` a proper subspace of `W`. It combines this with Philippon's
inequality on `G` when the residual subspace is the whole space, `V = Kᵐ`
(`TauCeti.IsWaldschmidtResidual` for `⊤`), which is the case when no proper subspace containing the
coefficient vector satisfies the residual inequality: then `W = Kᵐ`. The steps are:

* for `G* = U × μ_N` with `N ≥ 1` the classes of `(π_U(s · y), α^s)` are at most `N` times as many
  as those of `(π_U(s · y), (α^s)^N)`, since `μ_N(K)` has at most `N` elements, so the bound for
  `U × {1}` transfers to `U × μ_N`;
* the tangent case `ℓ = 0` forces `e₀ ∈ U` and `N = 0`
  (`TauCeti.waldschmidtDerivation_mem_logarithmic_iff`): for `U ≠ Kᵐ` the count on the residual
  subspace rules it out, and for `U = Kᵐ` the ideal `p` lies in the coset ideal of `G` through its
  torus zero, which is zero, so `p = 0`, contradicting `F ∈ p` for `F ≠ 0`.

The core result, `TauCeti.false_of_ncard_mul_waldschmidtMultidegree_le_of_forall_lt`, is that
Philippon's inequalities in the transverse and general cases, with a bound `M` in place of
`𝓗(G; T)`, do not both hold at the stabilizer of such an ideal `p` when the transverse inequality
fails for every `U × μ_N` and the general one for every `U × 𝔾ₘ` with `e₀ ∈ U` and `U` proper; the
whole group is excluded separately using `F ≠ 0`.
`TauCeti.false_of_ncard_mul_waldschmidtMultidegree_le` is its case `V = Kᵐ`, `M = 𝓗(G; T)`. Its
corollary `TauCeti.lt_ringKrullDim_quotient_waldschmidtDifferentialTranslateIdeal`
is that the dimension hypothesis of Philippon's inequality fails at every step `r` and every such
ideal `p`: `dim G* < dim K[z, Y] ⧸ I(r A, r S₀)`. The zero estimate of
`TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.ZeroEstimate`, where Philippon's
inequalities are proved at a component of largest dimension without the dimension hypothesis,
applies the core result in coordinates on `W` with `M = 𝓗(W × 𝔾ₘ; T)`
(`TauCeti.eval_eq_zero_of_forall_eval_iterate_waldschmidtDerivation_eq_zero`).

## Main results

* `TauCeti.waldschmidtMultidegree_lt_add_one_mul_ncard_mul_waldschmidtMultidegree`: for every
  `U` and `N`, `𝓗(W × 𝔾ₘ; T) < (S₀ + 1) · #((A + U × μ_N) / (U × μ_N)) · 𝓗(U × μ_N; T)` with
  `A = (S - S) ∩ V`, the failure of Philippon's inequality in the transverse case.
* `TauCeti.waldschmidtMultidegree_lt_ncard_mul_waldschmidtMultidegree`: for every proper subspace
  `U` of `W` containing `e₀`, `𝓗(W × 𝔾ₘ; T) < #((A + U × 𝔾ₘ) / (U × 𝔾ₘ)) · 𝓗(U × 𝔾ₘ; T)`, its
  failure in the tangent case.
* `TauCeti.false_of_ncard_mul_waldschmidtMultidegree_le_of_forall_lt`: Philippon's inequalities
  in the transverse and general cases do not both hold at the stabilizer of an ideal `p` as above,
  for any bound `M` that the transverse inequality violates for every `U × μ_N` and the general
  one for every `U × 𝔾ₘ` with `e₀ ∈ U` and `U` proper.
* `TauCeti.false_of_ncard_mul_waldschmidtMultidegree_le`: the case `M = 𝓗(G; T)` when the
  residual subspace is the whole space.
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

/-- **Philippon's inequality fails in the tangent case.** Let `S ⊆ ℤᵐ` be finite, let `V` be a
residual subspace for `S` and `T₀` (`TauCeti.IsWaldschmidtResidual`), and let
`W = V · y + K e₀`, so that `dim W = dim V`. For every proper subspace `U` of `W` containing the
direction `e₀` of the derivatives and every bidegree `T = (T₀, T₁)` with positive entries, the
subgroup `U × 𝔾ₘ` of `W × 𝔾ₘ` violates Philippon's inequality for the tangent case:

`𝓗(W × 𝔾ₘ; T) < #{π_U(s · y) | s ∈ (S - S) ∩ V} · 𝓗(U × 𝔾ₘ; T)`. -/
theorem waldschmidtMultidegree_lt_ncard_mul_waldschmidtMultidegree (b : Fin (n + 1) → K)
    {S : Set (Fin (n + 1) → ℤ)} (hS : S.Finite) {T : Fin 2 → ℕ} (hT₀ : 0 < T 0) (hT₁ : 0 < T 1)
    {V : Submodule K (Fin (n + 1) → K)}
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S (T 0) V)
    {U : Submodule K (Fin (n + 1) → K)} (he₀ : Pi.single 0 1 ∈ U)
    (hU : U < V.map (waldschmidtPointMap b) ⊔ K ∙ Pi.single 0 1) :
    (V.map (waldschmidtPointMap b) ⊔ K ∙ Pi.single 0 1).waldschmidtMultidegree 0 T <
      ((fun s ↦ U.mkQ (waldschmidtPoint b s)) ''
        ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard * U.waldschmidtMultidegree 0 T := by
  have h := mul_pow_lt_mul_ncard_image_mkQ_waldschmidtPoint b hS hV he₀ hU one_ne_zero
  rw [one_nsmul] at h
  have hW := finrank_map_waldschmidtPointMap_sup b hV.mem
  have hd : finrank K U ≤ finrank K V := (Submodule.finrank_mono hU.le).trans_eq hW
  rw [Submodule.waldschmidtMultidegree_zero, Submodule.waldschmidtMultidegree_zero, hW]
  calc (finrank K V + 1) * T 0 ^ finrank K V * T 1
      = (finrank K V + 1) * T 0 ^ (finrank K V - finrank K U) * T 0 ^ finrank K U * T 1 := by
        rw [show T 0 ^ finrank K V = T 0 ^ (finrank K V - finrank K U) * T 0 ^ finrank K U by
          rw [← pow_add, Nat.sub_add_cancel hd]]
        ring
    _ < (finrank K U + 1) * ((fun s ↦ U.mkQ (waldschmidtPoint b s)) ''
          ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard * T 0 ^ finrank K U * T 1 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h (pow_pos hT₀ _)) hT₁
    _ = _ := by ring

variable [CharZero K]

/-- **Philippon's inequality fails in the transverse case.** Assume the hypotheses of the rank
argument: the `α_j` have multiplicative rank at least `m - 1`, `S ⊆ ℤᵐ` has `‖s‖∞ < T₀ / 4`,
`T₁ > 0`, `S₀ + 1 ≥ 2 T₀`, `(S₀ + 1) #S > (m + 1) T₀^m (2T₁)`, either `β₀ ≠ 0` or `(S - S)[2]`
meets the line through the coefficient vector `(β₁, …, β_{m-1}, -1)` only in `0`, and `V` is a
residual subspace (`TauCeti.IsWaldschmidtResidual`); let `W = V · y + K e₀`. Then for every
subspace `U` and every `N`, with `T = (T₀, 2T₁)`, the subgroup `G* = U × μ_N` violates Philippon's
inequality for the transverse case on `W × 𝔾ₘ`:

`𝓗(W × 𝔾ₘ; T) < (S₀ + 1) · #{(π_U(s · y), (α^s)^N) | s ∈ (S - S) ∩ V} · 𝓗(U × μ_N; T)`. -/
theorem waldschmidtMultidegree_lt_add_one_mul_ncard_mul_waldschmidtMultidegree
    (b : Fin (n + 1) → K) (α : Fin (n + 1) → Kˣ)
    (hα : n + 1 ≤ finrank ℤ (Submodule.span ℤ (range fun j ↦ Additive.ofMul (α j))) + 1)
    {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ} (hS : ∀ s ∈ S, ∀ i, 4 * |s i| < T₀)
    (hT₁ : 0 < T₁) (hS₀ : 2 * T₀ ≤ S₀ + 1)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    {V : Submodule K (Fin (n + 1) → K)}
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ V)
    (U : Submodule K (Fin (n + 1) → K)) (N : ℕ) :
    (V.map (waldschmidtPointMap b) ⊔ K ∙ Pi.single 0 1).waldschmidtMultidegree 0 ![T₀, 2 * T₁] <
      (S₀ + 1) * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), (∏ j, α j ^ s j) ^ N)) ''
        ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard *
        U.waldschmidtMultidegree N ![T₀, 2 * T₁] := by
  set A := (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}
  rw [Submodule.waldschmidtMultidegree_zero, finrank_map_waldschmidtPointMap_sup b hV.mem]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases eq_or_ne N 0 with rfl | hN
  · -- `U × 𝔾ₘ`: the count of `Obstruction.lean` for the classes modulo `U`.
    obtain ⟨-, -, hT₀⟩ := finite_and_nonempty_and_pos_of_lt_mul_ncard hS hcard
    have h := mul_pow_lt_add_one_mul_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint b hT₀ hT₁ hS₀
      hcard hb hV U
    simp only [pow_zero, Submodule.waldschmidtMultidegree_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, ncard_image_prodMk_const]
    have h2 : 0 < 2 * T₁ := by omega
    calc (finrank K V + 1) * T₀ ^ finrank K V * (2 * T₁)
        < (S₀ + 1) * ((finrank K U + 1) * T₀ ^ finrank K U *
            ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard) * (2 * T₁) :=
          Nat.mul_lt_mul_of_pos_right h h2
      _ = _ := by ring
  · -- `U × μ_N`, `N ≥ 1`: the count for `U × {1}`, and at most `N` classes over each class.
    have h := mul_pow_mul_lt_add_one_mul_ncard_image_mul_pow b α hα hS hcard hb
      hV.mul_ncard_image_mkQ_le U
    have hc := ncard_image_le_mul_ncard_image_pow A (fun s ↦ U.mkQ (waldschmidtPoint b s))
      (fun s ↦ ∏ j, α j ^ s j) hN
    rw [Submodule.waldschmidtMultidegree_of_ne_zero U hN, Matrix.cons_val_zero]
    calc (finrank K V + 1) * T₀ ^ finrank K V * (2 * T₁)
        < (S₀ + 1) * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), ∏ j, α j ^ s j)) ''
            A).ncard * T₀ ^ finrank K U := h
      _ ≤ (S₀ + 1) * (N * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), (∏ j, α j ^ s j) ^ N)) ''
            A).ncard) * T₀ ^ finrank K U := by gcongr
      _ = _ := by ring

variable [IsAlgClosed K]

/-- **Philippon's inequalities fail at a stabilizer violating them.** Let `K` be algebraically
closed of characteristic zero, let `A ⊆ ℤᵐ` contain `0`, let `F ≠ 0`, let `r ∈ ℕ`, and let `p`
contain `I((r + 1) A, (r + 1) S₀)` and have a zero `x` in the torus; write its stabilizer as
`U × μ_N` and let `c(U, N)` be the number of classes `(π_U(s · y), (α^s)^N)`, `s ∈ A`. Let `M` be
smaller than `(S₀ + 1) c(U, N) 𝓗(U × μ_N; T)` for all `U` and `N`, and than
`c(U, 0) 𝓗(U × 𝔾ₘ; T)` for every proper `U` containing `e₀`. Then Philippon's inequality
`c(U, N) 𝓗(U × μ_N; T) ≤ M` and, when the invariant direction is transverse to `p`, its transverse
form `(S₀ + 1) c(U, N) 𝓗(U × μ_N; T) ≤ M` do not both hold at the stabilizer of `p`. -/
theorem false_of_ncard_mul_waldschmidtMultidegree_le_of_forall_lt {b : Fin (n + 1) → K}
    {α : Fin (n + 1) → Kˣ} {A : Set (Fin (n + 1) → ℤ)} (h0 : 0 ∈ A) {S₀ : ℕ} {T : Fin 2 → ℕ}
    {M : ℕ}
    (hlt₁ : ∀ (U : Submodule K (Fin (n + 1) → K)) (N : ℕ), M <
      (S₀ + 1) * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), (∏ j, α j ^ s j) ^ N)) '' A).ncard *
        U.waldschmidtMultidegree N T)
    (hlt₀ : ∀ U : Submodule K (Fin (n + 1) → K), Pi.single 0 1 ∈ U → U ≠ ⊤ →
      M < ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard * U.waldschmidtMultidegree 0 T)
    {F : MvPolynomial (Option (Fin (n + 1))) K} (hF0 : F ≠ 0)
    (r : ℕ) {p : Ideal (MvPolynomial (Option (Fin (n + 1))) K)}
    (hnext : waldschmidtDifferentialTranslateIdeal α b F ((r + 1) • A) ((r + 1) * S₀) ≤ p)
    {x : Option (Fin (n + 1)) → K} (hx : x ∈ zeroLocus K p) (ha : x none ≠ 0)
    (hle₁ : (∃ Q ∈ p, waldschmidtDerivation Q ∉ p) →
      (S₀ + 1) * ((fun s ↦ (p.waldschmidtStabilizerDirections.mkQ (waldschmidtPoint b s),
        (∏ j, α j ^ s j) ^ Nat.card p.waldschmidtTorusStabilizer)) '' A).ncard *
        p.waldschmidtStabilizerDirections.waldschmidtMultidegree
          (Nat.card p.waldschmidtTorusStabilizer) T ≤ M)
    (hle₀ : ((fun s ↦ (p.waldschmidtStabilizerDirections.mkQ (waldschmidtPoint b s),
        (∏ j, α j ^ s j) ^ Nat.card p.waldschmidtTorusStabilizer)) '' A).ncard *
        p.waldschmidtStabilizerDirections.waldschmidtMultidegree
          (Nat.card p.waldschmidtTorusStabilizer) T ≤ M) :
    False := by
  by_cases hD : ∃ Q ∈ p, waldschmidtDerivation Q ∉ p
  · exact (hle₁ hD).not_gt (hlt₁ _ _)
  -- The invariant direction is tangent to `p`: its stabilizer is `U × 𝔾ₘ` with `e₀ ∈ U`.
  simp only [not_exists, not_and, not_not] at hD
  obtain ⟨he₀, hN⟩ := waldschmidtDerivation_mem_logarithmic_iff.mp
    (Derivation.mem_logarithmic_iff.mpr hD)
  rw [hN] at hle₀
  simp only [pow_zero, ncard_image_prodMk_const] at hle₀
  by_cases hU : p.waldschmidtStabilizerDirections = ⊤
  · -- For `U = Kᵐ` the ideal `p` lies in the coset ideal of `G` through `x`, which is zero.
    have hp := p.le_waldschmidtCosetIdeal_stabilizer hx ha
    rw [hU, hN, Submodule.waldschmidtCosetIdeal_top_zero, le_bot_iff] at hp
    have h0 : (0 : Fin (n + 1) → ℤ) ∈ (r + 1) • A :=
      Set.nsmul_subset_nsmul_right h0 (Nat.zero_le _)
        (by rw [zero_nsmul]; exact Set.mem_zero.mpr rfl)
    have hFp := hnext (waldschmidtTranslate_iterate_mem_waldschmidtDifferentialTranslateIdeal α b
      F h0 (Nat.zero_le _))
    rw [hp, Function.iterate_zero_apply, waldschmidtTranslate_zero, AlgHom.id_apply,
      Ideal.mem_bot] at hFp
    exact hF0 hFp
  · exact hle₀.not_gt (hlt₀ _ he₀ hU)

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
  obtain ⟨hSfin, ⟨s₀, hs₀⟩, hT₀⟩ := finite_and_nonempty_and_pos_of_lt_mul_ncard hS hcard
  -- For `V = Kᵐ` the group `W × 𝔾ₘ` is `G`, and the grid `(S - S) ∩ V` is `S - S`.
  have hW : (⊤ : Submodule K (Fin (n + 1) → K)).map (waldschmidtPointMap b) ⊔
      K ∙ Pi.single 0 1 = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_map_waldschmidtPointMap_sup b hV.mem).trans
      (finrank_top K _))
  have hSS : (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ (⊤ : Submodule K (Fin (n + 1) → K))} = S - S :=
    by simp
  refine false_of_ncard_mul_waldschmidtMultidegree_le_of_forall_lt
    (by simpa using Set.sub_mem_sub hs₀ hs₀) (fun U N ↦ ?_) (fun U he₀ hU ↦ ?_) hF0 r hnext hx ha
    hle₁ hle₀
  · have h := waldschmidtMultidegree_lt_add_one_mul_ncard_mul_waldschmidtMultidegree b α hα hS hT₁
      hS₀ hcard hb hV U N
    rwa [hW, hSS] at h
  · have h := waldschmidtMultidegree_lt_ncard_mul_waldschmidtMultidegree b hSfin
      (T := ![T₀, 2 * T₁]) (by simpa using hT₀) (by simpa using hT₁) (by simpa using hV) he₀
      (hW ▸ lt_top_iff_ne_top.mpr hU)
    rwa [hW, hSS] at h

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
  obtain ⟨hSfin, -, hT₀⟩ := finite_and_nonempty_and_pos_of_lt_mul_ncard hS hcard
  have hT : ∀ k, (![T₀, 2 * T₁] : Fin 2 → ℕ) k ≠ 0 := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  refine lt_of_not_ge fun hdim ↦ false_of_ncard_mul_waldschmidtMultidegree_le b α hα hS hT₁ hS₀
    hcard hb hV hF0 r hnext hx ha (fun hD ↦ ?_) ?_
  · exact add_one_mul_ncard_mul_waldschmidtMultidegree_le α b F r S₀ p (hSfin.sub hSfin) hx ha hD
      hnext hT hF hdim
  · exact ncard_mul_waldschmidtMultidegree_le α b F r S₀ p (hSfin.sub hSfin) hx ha hnext hT hF hdim

end TauCeti
