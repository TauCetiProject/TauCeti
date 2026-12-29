/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.Contradiction
public import TauCeti.NumberTheory.Transcendental.Yu.Depth

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Kummer.RootOfUnity
import TauCeti.NumberTheory.Padics.Exp.Disc

/-!
# Yu's auxiliary contradiction under his Kummer condition

`TauCeti.Yu.not_forall_auxiliary_comparison_lt` is the contradiction of Yu's auxiliary system with
abstract disc and Kummer data: the `q`-th roots `γ_j` are assumed to lie in the exponential disc,
the convergence radii `c J` of the auxiliary functions are free, and the Kummer separation is a
linear independence hypothesis over an unspecified coefficient field `F₀`. This file derives all
of these from the hypotheses that Yu states at the start of his §2 (Yu 1990, (2.15) and
(2.23)–(2.25)). Here `E` is the number field, `K` the complete `p`-adic field, `σ : F →+* K` the
embedding of the larger number field `F ⊇ E`, and Yu's generators `α_j` are the `β j : E`.

* **The radius `p ^ θ`.** Yu's Lemma 1.1 in the form (2.24),
  `TauCeti.Yu.norm_pow_prime_pow_kappa_mul_pow_sub_one_lt`, puts `σ(β_j ^ (p ^ κ) ζ ^ r_j)` at
  distance less than `p ^ (-(θ + 1 / (p - 1)))` from `1` once `σ(β_j ζ ^ r'_j)` is a principal
  unit of depth `1 / e` and `r_j ≡ p ^ κ r'_j (mod G)`. Since the logarithm is an isometry on the
  exponential disc, every combination
  `∑ j, (l_j - (b_j / b_n) l_n) log σ(β_j ^ (p ^ κ) ζ ^ r_j)` with integer `l` and
  `‖b_j‖ ≤ ‖b_n‖` has norm below that bound, and the functions `z ↦ exp (z ∑ …)` stay normal
  after rescaling `z` by `p ^ θ`. This is Yu's choice of radius in the extrapolation (the
  normality statement after (2.80)); it is `c J = p ^ θ` at every stage.
* **The `q`-th roots.** A `q`-th root `γ_j ∈ F` of `β_j ^ (p ^ κ) ζ ^ r_j` lies in the
  exponential disc under `σ` as soon as `σ(γ_j)` lies in the residue class of `1`: for `q` prime
  to `p` the `q`-th power map preserves the distance from `1` of a principal unit
  (`TauCeti.norm_pow_sub_one_eq_norm_sub_one`). This is how Yu fixes the roots in (2.25).
* **The Kummer separation.** Yu's Kummer condition (2.15) is
  `[E(x₀, x_1, …, x_n) : E] = q ^ (n + 1)` for the field generated inside `K`, where the `x_j ∈ K`
  are `q`-th roots of the `n` elements `β_j`, and Yu takes `x₀ = α₀ ^ (1 / q)` for his root of
  unity `α₀ ∈ E` (not one of the `β j`) of order `p ^ v q ^ u`. Then `ζ_q = α₀ ^ (p ^ v)` is a
  primitive `q ^ u`-th root of unity, and `α₀ = ζ_q ^ k d ^ q` for suitable `k` and `d ∈ E`
  (see `TauCeti.FieldTheory.Kummer.RootOfUnity`). The hypothesis used here is this more general
  shape `x₀ ^ q = ζ_q ^ k d ^ q`, which covers (2.15). For `q` prime, with `u ≠ 1` if `q = 2`,
  and with `ω = σ(ε) ^ G₁` satisfying `ω ^ (q ^ m) = ζ_q`, it gives through
  `TauCeti.linearIndependent_prod_pow_pow_of_pow_eq_primitiveRoot` (Yu's (2.97) and (2.110)) the
  independence of the reduced monomials in the `(x_j ^ (p ^ κ)) ^ s` over `F₀ = E(ω)`, for every
  `s` prime to `q`; here `ω = σ(ε) ^ G₁` is Yu's root of unity `ξ ^ G₁`.

## Main results

* `TauCeti.Yu.not_forall_auxiliary_comparison_lt_of_finrank_adjoin`: the auxiliary-system
  contradiction under Yu's hypotheses (2.15) and (2.23)–(2.25), with radius `p ^ θ` and
  `N = p ^ κ`. Besides these, it keeps the bounds `1 ≤ Ξ` and `p ^ (-θ) ≤ Ξ ‖b_n‖` and otherwise the
  hypotheses of `TauCeti.Yu.not_forall_auxiliary_comparison_lt`: among them the monomial
  `ℚ`-basis of `E`, the place comparison `hσ`, the condition `‖b_j‖ ≤ ‖b_n‖`, `L_n < q ^ J₀`,
  the counting inequality and the equation deficit. The conclusion, the failure of the numerical
  comparisons of the stages, is also that of `TauCeti.Yu.not_forall_auxiliary_comparison_lt`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2:
  (2.15), (2.19)–(2.25), the normality statements after (2.80), (2.97), (2.110) and the proof of
  Proposition 2.1.
-/

public section

open Finset NormedSpace NumberField Polynomial IntermediateField
open scoped Nat

namespace TauCeti.Yu

variable {ι D : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
  [NormedAlgebra ℚ_[p] K]

/-- Inside the disc of Yu's (2.24), the logarithm keeps the bound
`p ^ (-(θ + 1 / (p - 1)))` of `x - 1`. -/
private theorem norm_log_lt_of_norm_sub_one_lt [CompleteSpace K] {e : ℕ} (he : 0 < e) {x : K}
    (hx : ‖x - 1‖ < (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹))) :
    ‖log x‖ < (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹)) := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  rwa [norm_log_of_norm_sub_one_lt (hx.trans (rpow_neg_theta_add_lt_amiceRadius he))]

/-- **Yu's radius `p ^ θ`.** If every `x_j` lies at distance less than
`p ^ (-(θ + 1 / (p - 1)))` from `1`, then for integers `a_j`, `a'` and coefficients `‖c_j‖ ≤ 1`
the combination `∑ j, (a_j - c_j a') log x_j`, rescaled by `p ^ θ`, stays in the exponential
disc. -/
private theorem norm_sum_sub_mul_mul_log_mul_rpow_theta_lt [Fintype ι] [CompleteSpace K]
    {e : ℕ} (he : 0 < e) {x : ι → K}
    (hx : ∀ j, ‖x j - 1‖ < (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹)))
    (a : ι → ℤ) (a' : ℤ) {c : ι → K} (hc : ∀ j, ‖c j‖ ≤ 1) :
    ‖∑ j, ((a j : K) - c j * (a' : K)) * log (x j)‖ * (p : ℝ) ^ theta p e <
      (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹) := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set R := (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹))
  have hR : R * (p : ℝ) ^ theta p e = (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹) := by
    rw [← Real.rpow_add hp]
    ring_nf
  have hterm (j : ι) : ‖((a j : K) - c j * (a' : K)) * log (x j)‖ < R := by
    rw [norm_mul]
    have h1 : ‖(a j : K) - c j * (a' : K)‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (IsUltrametricDist.norm_intCast_le_one K _) ?_)
      rw [norm_neg, norm_mul]
      simpa using mul_le_mul (hc j) (IsUltrametricDist.norm_intCast_le_one K a') (norm_nonneg _)
        zero_le_one
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt
      (norm_log_lt_of_norm_sub_one_lt he (hx j))
  have hsum : ‖∑ j, ((a j : K) - c j * (a' : K)) * log (x j)‖ < R := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [univ_eq_empty, sum_empty, norm_zero]
      positivity
    · obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le (univ : Finset ι)
        fun j ↦ ((a j : K) - c j * (a' : K)) * log (x j)
      exact hj.trans_lt (hterm j)
  rw [← hR]
  exact mul_lt_mul_of_pos_right hsum (Real.rpow_pos_of_pos hp _)

/-- **Yu's Kummer separation.** Let `q` be prime, `ζ_q ∈ E` a primitive `q ^ u`-th root of unity
with `u ≠ 1` if `q = 2`, and `ω ∈ K` with `ω ^ (q ^ m) = ζ_q`. Under Yu's Kummer condition (2.15)
for `q`-th roots `x_j` of elements of `E` inside `K`, the reduced monomials in the `z_j ^ s`,
where `z_j = x_j ^ N` with `N` prime to `q`, are linearly independent over `E(ω)` for every `s`
prime to `q`. This is `TauCeti.linearIndependent_prod_pow_pow_of_pow_eq_primitiveRoot` with
exponent `N s`. -/
private theorem linearIndependent_prod_pow_pow_of_finrank_adjoin [Fintype ι] {E : Type*}
    [Field E] [Algebra E K] {q : ℕ} (hqp : q.Prime) {N : ℕ} (hN : N.Coprime q)
    {β : Option ι → E} {x : Option ι → K} (hx : ∀ j, algebraMap E K (β j) = x j ^ q)
    {z : Option ι → K} (hz : ∀ j, z j = x j ^ N)
    {u : ℕ} {ζq : E} (hζq : IsPrimitiveRoot ζq (q ^ u)) (hu2 : q = 2 → u ≠ 1)
    {x₀ : K} {k₀ : ℕ} {d₀ : E} (hx₀ : algebraMap E K (ζq ^ k₀ * d₀ ^ q) = x₀ ^ q)
    (hdeg : Module.finrank E (adjoin E (insert x₀ (Set.range x))) =
      q ^ (Fintype.card ι + 2))
    {ω : K} {m : ℕ} (hω : ω ^ q ^ m = algebraMap E K ζq) {s : ℕ} (hs : ¬q ∣ s) :
    LinearIndependent E⟮ω⟯ fun v : Option ι → Fin q ↦ ∏ j, (z j ^ s) ^ (v j : ℕ) := by
  have hNs : (N * s).Coprime q :=
    Nat.Coprime.mul_left hN (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hqp).2 hs))
  convert linearIndependent_prod_pow_pow_of_pow_eq_primitiveRoot hqp hζq hu2
    (fun j ↦ ⟨β j, hx j⟩) hx₀ (by rwa [Fintype.card_option]) hω hNs using 2 with v
  refine prod_congr rfl fun j _ ↦ ?_
  rw [hz, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc]

variable [Fintype ι] [Fintype D]

/-- **The contradiction from Yu's auxiliary system under his Kummer condition.** This is
`TauCeti.Yu.not_forall_auxiliary_comparison_lt` with Yu's radius `c J = p ^ θ` and exponent
`N = p ^ κ` (with `κ = TauCeti.Yu.kappa p e` and `θ = TauCeti.Yu.theta p e`), and with its disc and
Kummer data derived from the hypotheses of Yu 1990, §2:

* (2.23)–(2.24): `ζ ^ G = 1`, the elements `β_j ζ ^ r'_j` are principal units of depth `1 / e`
  under `σ`, and `r_j ≡ p ^ κ r'_j (mod G)`;
* (2.25): `γ_j ∈ F` is a `q`-th root of `β_j ^ (p ^ κ) ζ ^ r_j` whose image lies in the residue
  class of `1`, and `γ_j = y_j ε ^ r_j` where `σ(y_j) = x_j ^ (p ^ κ)` for `q`-th roots `x_j` of
  the `β_j` in `K`;
* (2.15): `q` is a prime (different from `p`), `ζ_q ∈ E` is a primitive `q ^ u`-th root of unity
  with `u ≠ 1` if `q = 2`, `x₀ ^ q = ζ_q ^ k d ^ q` with `d ∈ E`, and
  `[E(x₀, x_1, …, x_n) : E] = q ^ (n + 1)`, the field generated inside `K`. Yu takes
  `x₀ = α₀ ^ (1 / q)` for a root of unity `α₀` of order `p ^ v q ^ u`; with `ζ_q = α₀ ^ (p ^ v)`
  one has `α₀ = ζ_q ^ k d ^ q` for suitable `k` and `d`, so this shape covers (2.15)
  (see `TauCeti.FieldTheory.Kummer.RootOfUnity`);
* `(σ(ε) ^ G₁) ^ (q ^ m) = ζ_q`, so that `σ(ε) ^ G₁` is Yu's root of unity `ξ ^ G₁`.

The algebra structure of `K` over `E` is the one through `F` (`hσE`), and the bound `Ξ` of the
logarithms has to satisfy `1 ≤ Ξ` and `p ^ (-θ) ≤ Ξ ‖b_n‖`. The remaining hypotheses (the basis
of `E`, the linear form `b`, the box `L`, the stage data `N'` and `T`, the counting inequality and
the equation deficit) and the conclusion are those of
`TauCeti.Yu.not_forall_auxiliary_comparison_lt`. -/
theorem not_forall_auxiliary_comparison_lt_of_finrank_adjoin [DecidableEq ι] [CompleteSpace K]
    {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    [Algebra E K] (σ : F →+* K) (hσE : ∀ z, σ (algebraMap E F z) = algebraMap E K z)
    (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {δ : E} (hδ : IsOfFinOrder δ)
    (β : Option ι → E) {V : Option ι → ℝ} (hV : ∀ j, absLogHeight₁ (β j) ≤ V j)
    (e₀ : D → ℕ) (k : D → Option ι → ℕ) {M : ℕ} (hk : ∀ d j, k d j ≤ M)
    (hD : Fintype.card D = Module.finrank ℚ E)
    (hξ : LinearIndependent ℚ fun d ↦ algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))
    {C : ℝ} (hCξ : ∀ d, ‖σ (algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))‖ ≤ C)
    {ζ : F} {a G₀ G₁ q : ℕ}
    (hG₀ : 0 < G₀) (hG₁ : G₁ ∣ G₀) (hζG : ζ ^ G₀ = algebraMap E F δ ^ a)
    {e : ℕ} (he : 0 < e) {G : ℕ} (hζ : ζ ^ G = 1) (r r' : Option ι → ℕ)
    (hr : ∀ j, r j ≡ p ^ kappa p e * r' j [MOD G])
    (hβζ : ∀ j, ‖σ (algebraMap E F (β j)) * σ ζ ^ r' j - 1‖ ≤ (p : ℝ) ^ (-(e : ℝ)⁻¹))
    (hq : p.Coprime q) (hqp : q.Prime) {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < 1)
    (hγq : ∀ j, γ j ^ q = algebraMap E F (β j) ^ p ^ kappa p e * ζ ^ r j)
    {y : Option ι → F} {ε : F} (hγy : ∀ j, γ j = y j * ε ^ r j) (hG₁q : G₁.Coprime q)
    {x : Option ι → K} (hx : ∀ j, algebraMap E K (β j) = x j ^ q)
    (hy : ∀ j, σ (y j) = x j ^ p ^ kappa p e)
    {u : ℕ} {ζq : E} (hζq : IsPrimitiveRoot ζq (q ^ u)) (hu2 : q = 2 → u ≠ 1)
    {x₀ : K} {k₀ : ℕ} {d₀ : E} (hx₀ : algebraMap E K (ζq ^ k₀ * d₀ ^ q) = x₀ ^ q)
    (hdeg : Module.finrank E (adjoin E (insert x₀ (Set.range x))) =
      q ^ (Fintype.card ι + 2))
    {m : ℕ} (hε : (σ ε ^ G₁) ^ q ^ m = algebraMap E K ζq)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    (L₁ L₀ : ℕ) (L : Option ι → ℕ) {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {J₀ : ℕ} (hJ₀ : L none < q ^ J₀)
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hΞb : (p : ℝ) ^ (-theta p e) ≤ Ξ * ‖(b none : K)‖)
    (N' T : ℕ → ℕ) (hT : ∀ J < J₀, T (J + 1) ≤ T J)
    (hcount : (L₁ + 1) * (L₀ + 1) <
      (T J₀ + 1 - ∑ j : ι, L (some j) / q ^ J₀) * #((range (N' J₀)).filter (¬q ∣ ·)))
    {c₀ : ℝ} (hc₀ : 1 < c₀)
    (hdeficit : c₀ * G₀ * #((range (N' 0)).filter (¬q ∣ ·)) *
      (T 0 + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
        (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ))
    {Θ : ℝ} (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ) :
    let t := (range (L₁ + 1) ×ˢ range (L₀ + 1) ×ˢ
      Fintype.piFinset (fun j ↦ range (L j + 1))).filter (fun l ↦ G₁ ∣ ∑ j, r j * l.2.2 j) ×ˢ
        (univ : Finset D)
    let P := ((((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) *
      (Θ ^ T 0 * (Real.exp 1 * (2 + (N' 0 - 1 : ℕ) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
        (1 + Fintype.card ι * A / T 0) ^ T 0)) *
      Real.exp (∑ j, ((p ^ kappa p e * (N' 0 - 1) * L j + M : ℕ) : ℝ) * V j)) ^ (c₀ - 1)⁻¹
    let c : ℝ := (p : ℝ) ^ theta p e
    ¬∀ J < J₀, ∀ s < N' (J + 1), ¬q ∣ s → ∀ (τ₀ : ℕ) (τ : ι → ℕ),
      τ₀ + ∑ i, τ i ≤ T (J + 1) →
      max (max (c⁻¹ ^ τ₀ * (C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ (L₀ + 1)) *
          (‖((N' J / q)! : ℤ_[p])‖ ^ (q - 1) / c ^ ((range (N' J)).filter (¬q ∣ ·)).card) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c ^ (((range (N' J)).filter (¬q ∣ ·)).card - 1) / ‖((N' J - 1)! : ℤ_[p])‖) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)) *
              (Ξ * c * max (N' J : ℝ) 1) ^ (T J - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F *
        Real.log (max 1 ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * (L₀ + 1)) *
          ∑ i ∈ t, P *
            |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (i.1.2.1 + 1))).eval
                ((s : ℚ) / q ^ (J + 1) + i.1.1) *
              ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
                ((b none * ((i.1.2.2 (some j) : ℤ) / q ^ J) -
                  b (some j) * ((i.1.2.2 none : ℤ) / q ^ J) : ℤ) : ℚ) : ℚ) : ℝ)|)) +
        (s / q * ((p ^ kappa p e : ℕ) : ℝ) * ∑ j, ((L j / q ^ J : ℕ) : ℝ) *
            Height.logHeight₁ (algebraMap E F (β j)) +
          ∑ o : Option (Option ι), ((o.elim (univ.sup e₀) (fun _ ↦ M) : ℕ) : ℝ) *
            Height.logHeight₁ (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)))))) := by
  classical
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  intro t P c
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set N := p ^ kappa p e
  -- Yu's (2.24): the elements `β_j ^ N ζ ^ r_j` lie in the disc of margin `θ`.
  have hdisc (j : Option ι) : ‖σ (algebraMap E F (β j)) ^ N * σ ζ ^ r j - 1‖ <
      (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹)) :=
    norm_pow_prime_pow_kappa_mul_pow_sub_one_lt he (Commute.all _ _)
      (by rw [← map_pow, hζ, map_one]) (hr j) (hβζ j)
  -- Yu's (2.25): a `q`-th root in the residue class of `1` lies in the same disc.
  have hγ' (j : Option ι) : ‖σ (γ j) - 1‖ < amiceRadius p 0 := by
    have hq1 : ‖(q : K)‖ = 1 :=
      norm_natCast_eq_one_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hq)
    rw [← norm_pow_sub_one_eq_norm_sub_one (hγ j) hq1, ← map_pow, hγq j, map_mul, map_pow,
      map_pow]
    exact (hdisc j).trans (rpow_neg_theta_add_lt_amiceRadius he)
  -- The Kummer data: the coefficient field `F₀ = E(σ(ε) ^ G₁)` inside `K`.
  set ω : K := σ ε ^ G₁
  have hα₀ (j : Option ι) :
      algebraMap E⟮ω⟯ K (algebraMap E E⟮ω⟯ (β j ^ N)) = σ (y j) ^ q := by
    rw [← IsScalarTower.algebraMap_apply, map_pow, hx, hy, ← pow_mul, ← pow_mul, mul_comm]
  have hη₀ (o : Option (Option ι)) :
      algebraMap E⟮ω⟯ K (algebraMap E E⟮ω⟯ (o.elim δ β)) =
        σ (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)) := by
    rw [← IsScalarTower.algebraMap_apply]
    cases o <;> simp [hσE]
  refine not_forall_auxiliary_comparison_lt σ w hσ hδ β hV e₀ k hk hD hξ hCξ hG₀ hG₁ hζG hq r
    hγ' hγq hγy hG₁q (F₀ := E⟮ω⟯) hα₀ (AdjoinSimple.algebraMap_gen E ω) hη₀
    (fun s hs ↦ linearIndependent_prod_pow_pow_of_finrank_adjoin hqp (Nat.Coprime.pow_left _ hq)
      hx hy hζq hu2 hx₀ hdeg hε hs) hb hb_le
    L₁ L₀ L hA hJ₀ (c := fun _ ↦ c)
    (fun _ _ ↦ Real.one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_le)
      (theta_pos he).le)
    (fun J _ l _ ↦ norm_sum_sub_mul_mul_log_mul_rpow_theta_lt he (fun j ↦ hdisc (some j)) _ _
      fun j ↦ by
        rw [norm_div]
        exact div_le_one_of_le₀ (hb_le j) (norm_nonneg _))
    hΞ (fun j ↦ ?_) N' T hT hcount hc₀ hdeficit hΘ hΘe
  -- The bound of the logarithms: `p ^ (-(θ + 1 / (p - 1))) = p ^ (-θ) p ^ (-1 / (p - 1))`.
  refine (norm_log_lt_of_norm_sub_one_lt he (hdisc (some j))).le.trans ?_
  rw [neg_add, Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right hΞb (Real.rpow_nonneg hp.le _)

end TauCeti.Yu
