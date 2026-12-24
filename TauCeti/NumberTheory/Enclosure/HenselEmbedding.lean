/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Algebra.Hom.Rat
public import TauCeti.NumberTheory.Enclosure.Padic
public import TauCeti.NumberTheory.Padics.Hensel
public import TauCeti.NumberTheory.Padics.NumberFieldEmbedding
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# `p`-adic embeddings of a number field pinned by Hensel data

Let `K` be a field over `ℚ` with a power basis `pb` whose generator `θ` is integral over `ℤ`, so
that its minimal polynomial `f = minpoly ℤ θ` is a monic integer polynomial, and let `p` be prime.
A ring homomorphism `σ : K →+* ℚ_[p]` is determined by the root `σ θ` of `f`. A *`p`-adic embedding
datum* (`TauCeti.PadicEmbeddingDatum pb p`) records such a root exactly by an integer `a` passing
the Hensel check

`f′(a) ≠ 0` and (`f(a) = 0` or `2 · v_p(f′(a)) < v_p(f(a))`),

a finite test on two integers. Here `v_p` is Mathlib's `padicValInt`, whose value at `0` is `0`;
an exact zero residual is handled by the explicit disjunction. The check says
`‖f(a)‖ < ‖f′(a)‖²` in `ℤ_[p]`, so Hensel's lemma gives a unique root `z ∈ ℤ_[p]` of `f` with
`‖z - a‖ < ‖f′(a)‖` (`TauCeti.PadicEmbeddingDatum.root`). The embedding `σ_a` of the datum is
`PowerBasis.lift pb z`, the unique embedding with `σ_a θ = z`; it is also the only embedding
sending `θ` into the open disc of radius `‖f′(a)‖` about `a`. Every embedding `K →+* ℚ_[p]` is
pinned by a datum.

The root is approximated by integers with certified precision: if an integer `b` lies in the
Hensel disc and `f(b) = 0` or `N + v_p(f′(a)) ≤ v_p(f(b))`, then `‖z - b‖ ≤ p ^ (-N)`, and such a
`b` exists for every `N`. For `α ∈ K` with power-basis coordinates `(a_0, …, a_{d-1})` and an
integer `e` with `-e ≤ v_p(a_j)` for every nonzero `a_j`, the pair `(Σ_j a_j b^j, N - e)` is then a
`TauCeti.PadicEnclosure` of `σ_a α`. Hence `σ_a α` has enclosures of every absolute precision whose
centres are computed from the coordinates of `α` and one integer `b`.

These enclosures decide whether `α` vanishes. If the ball of an enclosure `(c, N)` of `σ_a α`
excludes `0`, that is `c ≠ 0` and `v_p(c) < N`, then `α ≠ 0`; conversely, for `α ≠ 0` every
enclosure of precision above `v_p(σ_a α)` excludes `0`, and the computed enclosures reach such
precisions. Such an enclosure `(c, N)`, with `c ≠ 0` and `v_p(c) < N`, is a *valuation datum*: it
certifies `v_p(σ_a α) = v_p(c)`, and valuation data of `σ_a α` and `σ_a β` multiply to a valuation
datum of `σ_a α · σ_a β = σ_a (α β)` (`TauCeti.PadicEnclosure.mul`). For a number field `K`, the
prime `𝔭_a = σ_a.padicPrime p` of `𝓞 K` (the integers `x` with `‖σ_a x‖ < 1`) has ramification
index and residue degree one over `p`, and a valuation datum `(c, N)` of `σ_a α` certifies that the
valuation of `α` at `𝔭_a` is `exp (-v_p(c))`
(`RingHom.valuation_padicPrime_eq_exp_neg_normalizedVal`, for any embedding into `ℚ_[p]`).

## Main definitions

* `TauCeti.PadicEmbeddingDatum pb p`: an integer `a` passing the Hensel check for the integral
  minimal polynomial of `pb.gen`.
* `TauCeti.PadicEmbeddingDatum.ofNormAevalLtSq`, `TauCeti.PadicEmbeddingDatum.ofDvd`: an integer
  `a` with `‖f(a)‖ < ‖f′(a)‖²`, and a simple root of `f` modulo `p`, are data.
* `TauCeti.PadicEmbeddingDatum.root`, `TauCeti.PadicEmbeddingDatum.embedding`: the Hensel root
  `z ∈ ℤ_[p]` of a datum and the embedding `PowerBasis.lift pb z : K →+* ℚ_[p]`.
* `TauCeti.PadicEmbeddingDatum.enclosure`: the enclosure `(Σ_j a_j b^j, N - e)` of `σ_a α`.

## Main results

* `TauCeti.PadicEmbeddingDatum.norm_aeval_lt_sq`: the point of a datum satisfies
  `‖f(a)‖ < ‖f′(a)‖²`, by `Polynomial.norm_aeval_intCast_lt_sq_iff`.
* `TauCeti.PadicEmbeddingDatum.eq_embedding_iff`: an embedding `σ : K →+* ℚ_[p]` is `σ_a` exactly
  when `‖σ θ - a‖ < ‖f′(a)‖`.
* `TauCeti.PadicEmbeddingDatum.exists_embedding_eq`: every embedding `K →+* ℚ_[p]` is pinned by a
  datum.
* `TauCeti.PadicEmbeddingDatum.embedding_ne_embedding`: data `a`, `a'` with
  `max (‖f′(a)‖, ‖f′(a')‖) ≤ ‖a - a'‖` pin different embeddings.
* `TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le_iff`: an integer `b` in the Hensel disc
  satisfies `‖z - b‖ ≤ p ^ (-N)` exactly when `f(b) = 0` or `N + v_p(f′(a)) ≤ v_p(f(b))`;
  `TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le` is the converse direction.
* `TauCeti.PadicEmbeddingDatum.exists_intCast_approx`: such an integer exists for every `N`.
* `TauCeti.PadicEmbeddingDatum.norm_embedding_sub_sum_le`: the error bound
  `‖σ_a α - Σ_j a_j b^j‖ ≤ p ^ (-(N - e))`.
* `TauCeti.PadicEmbeddingDatum.exists_enclosure_prec_eq`: `σ_a α` has enclosures of every
  absolute precision with centres `Σ_j a_j b^j` for integers `b`.
* `TauCeti.PadicEmbeddingDatum.exists_enclosure_normalizedVal_lt_prec_iff`: a valuation
  certificate with such a centre exists at precision `n` exactly for nonzero `α` with
  `v_p(σ_a α) < n`.
* `TauCeti.PadicEmbeddingDatum.ne_zero_of_zero_notMem_closedBall`: an enclosure of `σ_a α`
  whose ball excludes `0` certifies `α ≠ 0`.
* `TauCeti.PadicEmbeddingDatum.ne_zero_iff_exists_zero_notMem_closedBall`: this test is complete:
  `α ≠ 0` exactly when some enclosure of `σ_a α` with centre `Σ_j a_j b^j` excludes `0`.
* `TauCeti.PadicEmbeddingDatum.exists_enclosure_normalizedVal_lt_prec`: for `α ≠ 0`, valuation
  data of `σ_a α` with these centres exist at every precision above `v_p(σ_a α)`.
* `RingHom.valuation_padicPrime_eq_exp_neg_normalizedVal`: for any embedding `φ : K →+* ℚ_[p]` of
  a number field, an enclosure of `φ x` whose record has valuation component below its precision
  certifies the valuation of `x` at the prime `φ.padicPrime p`.

The examples at the end check the data `a = 3` and `a = 4` of the two embeddings of `ℚ(√2)` into
`ℚ_[7]`, the congruences `σ_3 θ ≡ 10 (mod 49)` and `σ_3 θ ≡ 108 (mod 343)`, the valuations of
`θ - 3`, `θ - 10` and their product, and that no datum exists at `p = 5`.

## References

* N. Tzanakis, B. M. M. de Weger, *How to explicitly solve a Thue–Mahler equation*, Compositio
  Math. 84 (1992), §3, printed p. 226, and §4, printed pp. 227–228.
* B. M. M. de Weger, *Algorithms for Diophantine equations*, CWI Tract 65, 1989, §3.13, printed
  p. 66.
-/

public section

open Polynomial

open WithZero in
/-- **The valuation at the prime of an embedding, certified by an enclosure.** If a number field
`K` embeds into `ℚ_[p]` by `φ`, and the record of an enclosure `(c, N)` of `φ x` has valuation
component `v < N` (that is, `c ≠ 0` and `v = v_p(c) < N`), then the valuation of `x` at the prime
`φ.padicPrime p` is `exp (-v)`. -/
theorem RingHom.valuation_padicPrime_eq_exp_neg_normalizedVal {K : Type*} [Field K]
    [NumberField K] {p : ℕ} [Fact p.Prime] (φ : K →+* ℚ_[p]) {x : K}
    (E : TauCeti.PadicEnclosure p (φ x)) (h : E.normalizedVal < E.prec) :
    (φ.padicPrime p).valuation K x = exp (-E.normalizedVal) := by
  have hx : x ≠ 0 := (_root_.map_ne_zero φ).mp (E.normalizedVal_lt_prec_iff_valuation_lt.mp h).1
  rw [φ.valuation_padicPrime hx, E.valuation_eq_normalizedVal h]

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- A *`p`-adic embedding datum* for a power basis `pb` of `K` over `ℚ`: an integer `point`
passing the Hensel check for the integral minimal polynomial `f = minpoly ℤ pb.gen`, namely
`f′(point) ≠ 0` and either `f(point) = 0` or `2 · v_p(f′(point)) < v_p(f(point))`. It pins down
the embedding of `K` into `ℚ_[p]` sending `pb.gen` to the root of `f` given by Hensel's lemma
(`TauCeti.PadicEmbeddingDatum.embedding`). A datum exists only when `pb.gen` is integral over `ℤ`
(`TauCeti.PadicEmbeddingDatum.isIntegral_gen`). -/
@[ext]
structure PadicEmbeddingDatum (pb : PowerBasis ℚ K) (p : ℕ) [Fact p.Prime] where
  /-- The integer approximating the root. -/
  point : ℤ
  /-- The derivative of the integral minimal polynomial does not vanish at the point. -/
  eval_derivative_ne_zero : (minpoly ℤ pb.gen).derivative.eval point ≠ 0
  /-- The residual vanishes or has valuation more than twice that of the derivative. -/
  eval_eq_zero_or_lt : (minpoly ℤ pb.gen).eval point = 0 ∨
    2 * padicValInt p ((minpoly ℤ pb.gen).derivative.eval point) <
      padicValInt p ((minpoly ℤ pb.gen).eval point)

namespace PadicEmbeddingDatum

variable {pb : PowerBasis ℚ K} {p : ℕ} [hp : Fact p.Prime] (c c' : PadicEmbeddingDatum pb p)

/-! ### Integer checks and `p`-adic norms -/

/-- The Hensel check of a datum is the hypothesis `‖f(a)‖ < ‖f′(a)‖²` of Hensel's lemma in
`ℤ_[p]`. -/
theorem norm_aeval_lt_sq :
    ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen)‖ <
      ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ^ 2 :=
  (norm_aeval_intCast_lt_sq_iff _ c.point).mpr ⟨c.eval_derivative_ne_zero, c.eval_eq_zero_or_lt⟩

/-- The datum given by an integer `a` satisfying the Hensel hypothesis `‖f(a)‖ < ‖f′(a)‖²`. -/
def ofNormAevalLtSq (a : ℤ)
    (h : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen)‖ <
      ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ^ 2) :
    PadicEmbeddingDatum pb p where
  point := a
  eval_derivative_ne_zero := ((norm_aeval_intCast_lt_sq_iff _ a).mp h).1
  eval_eq_zero_or_lt := ((norm_aeval_intCast_lt_sq_iff _ a).mp h).2

@[simp]
theorem ofNormAevalLtSq_point (a : ℤ)
    (h : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen)‖ <
      ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ^ 2) :
    (ofNormAevalLtSq a h).point = a :=
  (rfl)

/-- A simple root of the integral minimal polynomial `f` modulo `p` is a datum: if `p ∣ f(a)` and
`p ∤ f′(a)`, then `a` passes the Hensel check. -/
def ofDvd (a : ℤ) (h : (p : ℤ) ∣ (minpoly ℤ pb.gen).eval a)
    (h' : ¬(p : ℤ) ∣ (minpoly ℤ pb.gen).derivative.eval a) : PadicEmbeddingDatum pb p where
  point := a
  eval_derivative_ne_zero := by
    rintro h0
    exact h' (h0 ▸ dvd_zero _)
  eval_eq_zero_or_lt := by
    rw [padicValInt.eq_zero_of_not_dvd h', mul_zero]
    simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using
      (padicValInt_dvd_iff 1 ((minpoly ℤ pb.gen).eval a)).mp (by simpa using h)

@[simp]
theorem ofDvd_point (a : ℤ) (h : (p : ℤ) ∣ (minpoly ℤ pb.gen).eval a)
    (h' : ¬(p : ℤ) ∣ (minpoly ℤ pb.gen).derivative.eval a) : (ofDvd a h h').point = a :=
  (rfl)

include c in
/-- The generator of a power basis carrying a datum is integral over `ℤ`: otherwise its integral
minimal polynomial is `0` and so is its derivative. -/
theorem isIntegral_gen : IsIntegral ℤ pb.gen := by
  by_contra h
  exact c.eval_derivative_ne_zero (by simp [minpoly.eq_zero h])

/-! ### The Hensel root -/

private theorem exists_root :
    ∃ z : ℤ_[p], aeval z (minpoly ℤ pb.gen) = 0 ∧
      ‖z - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ∧
      (∀ b : ℤ_[p], aeval b (minpoly ℤ pb.gen) = 0 →
        ‖b - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ → b = z) ∧
      ∀ b : ℤ_[p], ‖b - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ →
        ‖aeval b (minpoly ℤ pb.gen).derivative‖ =
            ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ∧
          ‖z - b‖ = ‖aeval b (minpoly ℤ pb.gen)‖ /
            ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
  hensels_lemma_with_dist (minpoly ℤ pb.gen) c.norm_aeval_lt_sq

/-- The Hensel root `z ∈ ℤ_[p]` of a datum: the unique root of `minpoly ℤ pb.gen` with
`‖z - a‖ < ‖f′(a)‖`. -/
noncomputable def root : ℤ_[p] :=
  c.exists_root.choose

/-- The root of a datum is a root of the integral minimal polynomial `minpoly ℤ pb.gen`. -/
@[simp]
theorem aeval_root : aeval c.root (minpoly ℤ pb.gen) = 0 :=
  c.exists_root.choose_spec.1

/-- The root of a datum lies in the open Hensel disc of radius `‖f′(a)‖` about the point. -/
theorem norm_root_sub_lt :
    ‖c.root - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
  c.exists_root.choose_spec.2.1

/-- Every root of `minpoly ℤ pb.gen` in `ℤ_[p]` lying in the open Hensel disc is the root of the
datum. -/
theorem eq_root_of_norm_sub_lt {z : ℤ_[p]} (hz : aeval z (minpoly ℤ pb.gen) = 0)
    (h : ‖z - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖) :
    z = c.root :=
  c.exists_root.choose_spec.2.2.1 z hz h

/-- **The distance to the root.** For every `b` in the open Hensel disc, the distance from `b` to
the root is `‖f(b)‖ / ‖f′(a)‖`. -/
theorem norm_root_sub_eq {b : ℤ_[p]}
    (hb : ‖b - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖) :
    ‖c.root - b‖ = ‖aeval b (minpoly ℤ pb.gen)‖ /
      ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
  (c.exists_root.choose_spec.2.2.2 b hb).2

/-- The radius `‖f′(a)‖` of the Hensel disc is `p ^ (-v_p(f′(a)))`. -/
private theorem norm_aeval_derivative_point :
    ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ =
      (p : ℝ) ^ (-(padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) : ℤ)) := by
  rw [aeval_intCast_eq_intCast_eval, PadicInt.norm_intCast_eq_padic_norm,
    Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr c.eval_derivative_ne_zero),
    Padic.valuation_intCast]

/-- **Certified integer approximations, characterised.** For an integer `b` in the open Hensel
disc, `‖z - b‖ ≤ p ^ (-N)` holds exactly when `f(b) = 0` or `N + v_p(f′(a)) ≤ v_p(f(b))`. -/
theorem norm_root_sub_intCast_le_iff {b N : ℤ}
    (hb : ‖(b : ℤ_[p]) - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖) :
    ‖c.root - b‖ ≤ (p : ℝ) ^ (-N) ↔ ((minpoly ℤ pb.gen).eval b = 0 ∨
      N + padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) ≤
        padicValInt p ((minpoly ℤ pb.gen).eval b)) := by
  have hpos : 0 < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
    (norm_nonneg _).trans_lt c.norm_root_sub_lt
  rw [c.norm_root_sub_eq hb, div_le_iff₀ hpos, c.norm_aeval_derivative_point,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), ← neg_add, aeval_intCast_eq_intCast_eval,
    PadicInt.norm_intCast_le_zpow_neg_iff]

/-- **Certified integer approximations.** If an integer `b` lies in the open Hensel disc and
either `f(b) = 0` or `N + v_p(f′(a)) ≤ v_p(f(b))`, then `‖z - b‖ ≤ p ^ (-N)`, that is,
`z ≡ b (mod p ^ N)` when `N ≥ 0`. -/
theorem norm_root_sub_intCast_le {b N : ℤ}
    (hb : ‖(b : ℤ_[p]) - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖)
    (hN : (minpoly ℤ pb.gen).eval b = 0 ∨
      N + padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) ≤
        padicValInt p ((minpoly ℤ pb.gen).eval b)) :
    ‖c.root - b‖ ≤ (p : ℝ) ^ (-N) :=
  (c.norm_root_sub_intCast_le_iff hb).mpr hN

/-- **Integer approximations of every precision.** For every `N` some integer `b` in the open
Hensel disc satisfies `f(b) = 0` or `N + v_p(f′(a)) ≤ v_p(f(b))`, so that
`‖z - b‖ ≤ p ^ (-N)` (`TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le`). -/
theorem exists_intCast_approx (N : ℤ) :
    ∃ b : ℤ, ‖(b : ℤ_[p]) - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ∧
      ((minpoly ℤ pb.gen).eval b = 0 ∨
        N + padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) ≤
          padicValInt p ((minpoly ℤ pb.gen).eval b)) := by
  obtain ⟨b, hb⟩ := PadicInt.denseRange_intCast.exists_dist_lt c.root
    (lt_min ((norm_nonneg _).trans_lt c.norm_root_sub_lt)
      (zpow_pos (Nat.cast_pos.mpr hp.out.pos) (-N)))
  rw [dist_eq_norm, lt_min_iff] at hb
  have hdisc : ‖(b : ℤ_[p]) - c.point‖ <
      ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
    calc ‖(b : ℤ_[p]) - c.point‖ = ‖(b - c.root) + (c.root - c.point)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ max ‖(b : ℤ_[p]) - c.root‖ ‖c.root - c.point‖ := PadicInt.nonarchimedean _ _
      _ < _ := max_lt (by rw [norm_sub_rev]; exact hb.1) c.norm_root_sub_lt
  exact ⟨b, hdisc, (c.norm_root_sub_intCast_le_iff hdisc).mp hb.2.le⟩

/-! ### The embedding -/

/-- For `pb.gen` integral over `ℤ` and `σ : K →+* ℚ_[p]` with `‖σ pb.gen‖ ≤ 1`, the element
`σ pb.gen` of `ℤ_[p]` is a root of `minpoly ℤ pb.gen`. -/
private theorem aeval_mk_gen (hθ : IsIntegral ℤ pb.gen) (σ : K →+* ℚ_[p]) (h : ‖σ pb.gen‖ ≤ 1) :
    aeval (⟨σ pb.gen, h⟩ : ℤ_[p]) (minpoly ℤ pb.gen) = 0 :=
  -- `ℤ_[p]` is the subtype of `ℚ_[p]` cut out by `‖x‖ ≤ 1`, so the element coerces back to
  -- `σ pb.gen`
  (PadicInt.aeval_coe_minpoly_eq_zero_iff hθ _).mp
    (minpoly.aeval_algHom (f := σ.toRatAlgHom) (x := pb.gen))

/-- The embedding `σ_a = PowerBasis.lift pb root : K →+* ℚ_[p]` pinned by a datum: the unique ring
homomorphism sending `pb.gen` to the Hensel root of the datum. -/
noncomputable def embedding : K →+* ℚ_[p] :=
  (pb.lift (c.root : ℚ_[p])
    ((PadicInt.aeval_coe_minpoly_eq_zero_iff c.isIntegral_gen c.root).mpr
      c.aeval_root)).toRingHom

/-- The embedding of a datum sends the power-basis generator `pb.gen` to the root of the datum. -/
@[simp]
theorem embedding_gen : c.embedding pb.gen = c.root :=
  pb.lift_gen _ _

/-- The image of `α` under the embedding of a datum, in terms of the power-basis coordinates
`a_j` of `α` and the root `z` of the datum: `σ_a α = Σ_j a_j z^j`. -/
theorem embedding_apply (α : K) :
    c.embedding α = ∑ j : Fin pb.dim, (pb.basis.repr α j : ℚ_[p]) * (c.root : ℚ_[p]) ^ (j : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr α]
  simp [embedding, PowerBasis.coe_basis, Rat.smul_def]

/-- The embedding of a datum is the only one sending `pb.gen` into the open disc of radius
`‖f′(a)‖` about the point `a` of the datum. -/
theorem eq_embedding_iff {σ : K →+* ℚ_[p]} :
    σ = c.embedding ↔
      ‖σ pb.gen - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, embedding_gen, PadicInt.norm_coe_sub_intCast]
    exact c.norm_root_sub_lt
  · have hle : ‖σ pb.gen‖ ≤ 1 :=
      calc ‖σ pb.gen‖ = ‖(σ pb.gen - c.point) + ((c.point : ℤ_[p]) : ℚ_[p])‖ := by simp
        _ ≤ max ‖σ pb.gen - c.point‖ ‖((c.point : ℤ_[p]) : ℚ_[p])‖ := Padic.nonarchimedean _ _
        _ ≤ 1 := max_le (h.le.trans (PadicInt.norm_le_one _)) (PadicInt.norm_le_one _)
    set z : ℤ_[p] := ⟨σ pb.gen, hle⟩
    -- `ℤ_[p]` is the subtype of `ℚ_[p]` cut out by `‖x‖ ≤ 1`, so `z` coerces back to `σ pb.gen`
    have hz : (z : ℚ_[p]) = σ pb.gen := rfl
    have hzr : z = c.root := c.eq_root_of_norm_sub_lt (aeval_mk_gen c.isIntegral_gen σ hle) (by
      rw [← PadicInt.norm_coe_sub_intCast, hz]
      exact h)
    refine (RingHom.equivRatAlgHom K ℚ_[p]).injective (pb.algHom_ext ?_)
    simp [← hz, hzr]

/-- Two data define the same embedding exactly when they have the same root. -/
theorem embedding_eq_embedding_iff : c.embedding = c'.embedding ↔ c.root = c'.root :=
  ⟨fun h => PadicInt.ext (by rw [← embedding_gen, h, embedding_gen]),
    fun h => (RingHom.equivRatAlgHom K ℚ_[p]).injective (pb.algHom_ext (by simp [h]))⟩

/-- **Distinct data.** Two data whose points `a`, `a'` satisfy
`max (‖f′(a)‖, ‖f′(a')‖) ≤ ‖a - a'‖` pin different embeddings. -/
theorem embedding_ne_embedding
    (h : max ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖
      ‖aeval (c'.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ≤
        ‖(c.point : ℤ_[p]) - c'.point‖) :
    c.embedding ≠ c'.embedding := by
  rw [Ne, embedding_eq_embedding_iff]
  intro hroot
  refine h.not_gt ?_
  calc ‖(c.point : ℤ_[p]) - c'.point‖ = ‖(c.point - c.root) + (c'.root - c'.point)‖ := by
        rw [hroot, sub_add_sub_cancel]
    _ ≤ max ‖(c.point : ℤ_[p]) - c.root‖ ‖c'.root - c'.point‖ := PadicInt.nonarchimedean _ _
    _ < _ := max_lt_max (by rw [norm_sub_rev]; exact c.norm_root_sub_lt) c'.norm_root_sub_lt

variable (pb p) in
/-- Every embedding of `K` into `ℚ_[p]` is pinned by a datum, when `pb.gen` is integral over
`ℤ`: an integer close enough to the root `σ pb.gen ∈ ℤ_[p]` passes the Hensel check. -/
theorem exists_embedding_eq (hθ : IsIntegral ℤ pb.gen) (σ : K →+* ℚ_[p]) :
    ∃ c : PadicEmbeddingDatum pb p, c.embedding = σ := by
  -- `σ pb.gen` is integral over `ℤ`, so it lies in `ℤ_[p]`.
  have hle : ‖σ pb.gen‖ ≤ 1 := IsUltrametricDist.norm_le_one_of_isIntegral
    (fun _ _ _ ↦ norm_pow _ _) (hθ.map σ.toIntAlgHom)
  set z : ℤ_[p] := ⟨σ pb.gen, hle⟩
  -- `ℤ_[p]` is the subtype of `ℚ_[p]` cut out by `‖x‖ ≤ 1`, so `z` coerces back to `σ pb.gen`
  have hz : (z : ℚ_[p]) = σ pb.gen := rfl
  have hroot : aeval z (minpoly ℤ pb.gen) = 0 := aeval_mk_gen hθ σ hle
  -- The root `z` is simple, since the minimal polynomial is separable.
  have hderiv : aeval z (minpoly ℤ pb.gen).derivative ≠ 0 := by
    have hsep := (minpoly.irreducible pb.isIntegral_gen).separable.aeval_derivative_ne_zero
      ((PadicInt.aeval_coe_minpoly_eq_zero_iff hθ z).mpr hroot)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ, derivative_map,
      PadicInt.aeval_coe_map, Ne, PadicInt.coe_eq_zero] at hsep
  have hpos : 0 < ‖aeval z (minpoly ℤ pb.gen).derivative‖ := norm_pos_iff.mpr hderiv
  -- Any integer `a` with `‖a - z‖ < ‖f′(z)‖` passes the Hensel check.
  obtain ⟨a, ha⟩ := PadicInt.denseRange_intCast.exists_dist_lt z hpos
  rw [dist_comm, dist_eq_norm] at ha
  have hda : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ =
      ‖aeval z (minpoly ℤ pb.gen).derivative‖ := by
    have hdiff := (padic_polynomial_dist (minpoly ℤ pb.gen).derivative (a : ℤ_[p]) z).trans_lt ha
    rw [← sub_add_cancel (aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative)
      (aeval z (minpoly ℤ pb.gen).derivative), PadicInt.norm_add_eq_max_of_ne hdiff.ne,
      max_eq_right hdiff.le]
  have hfa : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen)‖ =
      ‖aeval z (minpoly ℤ pb.gen).derivative‖ * ‖(a : ℤ_[p]) - z‖ := by
    simpa [hroot] using (minpoly ℤ pb.gen).norm_aeval_sub_eq_of_lt ha
  let c : PadicEmbeddingDatum pb p := ofNormAevalLtSq a (by
    rw [hda, hfa, sq]
    exact mul_lt_mul_of_pos_left ha hpos)
  refine ⟨c, (c.eq_embedding_iff.mpr ?_).symm⟩
  rw [ofNormAevalLtSq_point, hda, ← hz, PadicInt.norm_coe_sub_intCast, norm_sub_rev]
  exact ha

/-! ### Enclosures of the embedded values -/

/-- **Error bound.** Let `b` be an integer with `‖z - b‖ ≤ p ^ (-N)`, and `e` an integer with
`-e ≤ v_p(a_j)` for every nonzero power-basis coordinate `a_j` of `α`. Then
`‖σ_a α - Σ_j a_j b^j‖ ≤ p ^ (-(N - e))`. -/
theorem norm_embedding_sub_sum_le (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    ‖c.embedding α - ((∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) : ℚ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(N - e)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [embedding_apply, Rat.cast_sum, ← Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg,
    zpow_add₀ hp0.ne']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, ← mul_sub, norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (zpow_nonneg hp0.le _)
  · rw [← neg_neg e, Padic.norm_ratCast_le_zpow_neg_iff]
    exact he j
  · refine (norm_pow_sub_pow_le_norm_sub (by rw [← PadicInt.norm_def]; exact c.root.norm_le_one)
      (Padic.norm_int_le_one b) _).trans ?_
    rwa [PadicInt.norm_coe_sub_intCast]

/-- The enclosure `(Σ_j a_j b^j, N - e)` of `σ_a α`, for an integer `b` with `‖z - b‖ ≤ p ^ (-N)`
(certified by `TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le`) and an integer `e` with
`-e ≤ v_p(a_j)` for every nonzero power-basis coordinate `a_j` of `α`. -/
noncomputable def enclosure (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    PadicEnclosure p (c.embedding α) where
  center := ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ)
  prec := N - e
  norm_sub_le := c.norm_embedding_sub_sum_le α hb he

@[simp]
theorem enclosure_center (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    (c.enclosure α hb he).center = ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) :=
  (rfl)

@[simp]
theorem enclosure_prec (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    (c.enclosure α hb he).prec = N - e :=
  (rfl)

/-- **Enclosures of every precision.** For every `α ∈ K` and every integer `n`, some integer `b`
gives an enclosure of `σ_a α` of absolute precision `n` with centre `Σ_j a_j b^j`. -/
theorem exists_enclosure_prec_eq (α : K) (n : ℤ) :
    ∃ (b : ℤ) (E : PadicEnclosure p (c.embedding α)),
      E.center = ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) ∧ E.prec = n := by
  set e : ℕ := Finset.univ.sup fun j : Fin pb.dim => (-padicValRat p (pb.basis.repr α j)).toNat
  have he : ∀ j, pb.basis.repr α j = 0 ∨ -(e : ℤ) ≤ padicValRat p (pb.basis.repr α j) :=
    fun j => Or.inr (by
      have : (-padicValRat p (pb.basis.repr α j)).toNat ≤ e :=
        Finset.le_sup (f := fun j : Fin pb.dim => (-padicValRat p (pb.basis.repr α j)).toNat)
          (Finset.mem_univ j)
      omega)
  obtain ⟨b, hb, hN⟩ := c.exists_intCast_approx (n + e)
  exact ⟨b, c.enclosure α (c.norm_root_sub_intCast_le hb hN) he, rfl, by simp⟩

/-! ### The exact zero test -/

/-- **The `p`-adic exclusion test.** If the ball of an enclosure `(c, N)` of `σ_a α` excludes `0`,
that is `c ≠ 0` and `v_p(c) < N` (`TauCeti.PadicEnclosure.zero_notMem_closedBall_iff`,
`TauCeti.PadicEnclosure.normalizedVal_lt_prec_iff`), then `α ≠ 0`. -/
theorem ne_zero_of_zero_notMem_closedBall {α : K} (E : PadicEnclosure p (c.embedding α))
    (h : (0 : ℚ_[p]) ∉ Metric.closedBall (E.center : ℚ_[p]) ((p : ℝ) ^ (-E.prec))) : α ≠ 0 :=
  (_root_.map_ne_zero c.embedding).mp (E.ne_zero_of_zero_notMem_closedBall h)

/-- **Valuation data at every precision.** For `α ≠ 0` and every integer `n > v_p(σ_a α)`, some
integer `b` gives an enclosure `(Σ_j a_j b^j, n)` of `σ_a α` whose record has valuation component
below the precision, that is `Σ_j a_j b^j ≠ 0` and `v_p(Σ_j a_j b^j) < n`
(`TauCeti.PadicEnclosure.normalizedVal_lt_prec_iff`). Such an enclosure certifies
`v_p(σ_a α) = v_p(Σ_j a_j b^j)` (`TauCeti.PadicEnclosure.valuation_eq_normalizedVal`,
`TauCeti.PadicEnclosure.normalizedVal_eq_padicValRat`). Conversely an enclosure whose valuation
component is below its precision excludes `0`, so it exists only for `α ≠ 0`
(`TauCeti.PadicEmbeddingDatum.ne_zero_of_zero_notMem_closedBall`). -/
theorem exists_enclosure_normalizedVal_lt_prec {α : K} (hα : α ≠ 0) {n : ℤ}
    (hn : (c.embedding α).valuation < n) :
    ∃ (b : ℤ) (E : PadicEnclosure p (c.embedding α)),
      E.center = ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) ∧ E.prec = n ∧
        E.normalizedVal < E.prec := by
  obtain ⟨b, E, hc, hN⟩ := c.exists_enclosure_prec_eq α n
  exact ⟨b, E, hc, hN, E.normalizedVal_lt_prec_iff_valuation_lt.mpr
    ⟨(_root_.map_ne_zero _).mpr hα, hN ▸ hn⟩⟩

/-- At prescribed precision `n`, an enclosure with power-basis centre certifies the valuation
of `σ_a α` exactly when `α` is nonzero and `n` exceeds that valuation. The check
`E.normalizedVal < E.prec` means that the centre is nonzero and its valuation is below `n`.
In that case `PadicEnclosure.valuation_eq_normalizedVal` gives the certified value. -/
theorem exists_enclosure_normalizedVal_lt_prec_iff (α : K) (n : ℤ) :
    (∃ (b : ℤ) (E : PadicEnclosure p (c.embedding α)),
      E.center = ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) ∧
        E.prec = n ∧ E.normalizedVal < E.prec) ↔
      α ≠ 0 ∧ (c.embedding α).valuation < n := by
  refine ⟨?_, fun ⟨hα, hn⟩ => c.exists_enclosure_normalizedVal_lt_prec hα hn⟩
  rintro ⟨_, E, _, rfl, h⟩
  obtain ⟨hx, hv⟩ := E.normalizedVal_lt_prec_iff_valuation_lt.mp h
  exact ⟨(_root_.map_ne_zero _).mp hx, hv⟩

/-- **The `p`-adic zero test is complete.** An element `α` is nonzero exactly when the ball of some
enclosure of `σ_a α` with centre `Σ_j a_j b^j`, for an integer `b`, excludes `0`. For `α ≠ 0`,
every enclosure of `σ_a α` of precision above `v_p(σ_a α)` excludes `0`
(`TauCeti.PadicEnclosure.normalizedVal_lt_prec_iff_valuation_lt`), and such enclosures with these
centres exist. -/
theorem ne_zero_iff_exists_zero_notMem_closedBall (α : K) :
    α ≠ 0 ↔ ∃ (b : ℤ) (E : PadicEnclosure p (c.embedding α)),
      E.center = ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) ∧
        (0 : ℚ_[p]) ∉ Metric.closedBall (E.center : ℚ_[p]) ((p : ℝ) ^ (-E.prec)) := by
  refine ⟨fun hα => ?_, fun ⟨_, E, _, h⟩ => c.ne_zero_of_zero_notMem_closedBall E h⟩
  obtain ⟨b, E, hc, -, hlt⟩ := c.exists_enclosure_normalizedVal_lt_prec hα
    (lt_add_one (c.embedding α).valuation)
  exact ⟨b, E, hc, E.zero_notMem_closedBall_iff.mpr hlt⟩

/-! ### Examples

In `ℚ(√2) = ℚ[X]/(X² - 2)`, with the power basis `1, θ` of `AdjoinRoot`, the integral minimal
polynomial of `θ` is `f = X² - 2`. At `p = 7` the integers `3` and `4` are simple roots of `f`
modulo `7`, so they are data; they pin the two embeddings of `ℚ(√2)` into `ℚ_[7]`. Since
`10 ≡ 3 (mod 7)` and `f(10) = 98 = 2 · 7²`, the root pinned by `3` is `≡ 10 (mod 49)`, and likewise
`≡ 108 (mod 343)`. The enclosure `(7, 2)` of `σ_3 (θ - 3)` then excludes `0`, certifying
`θ - 3 ≠ 0` and `v_7(σ_3 (θ - 3)) = 1`. Multiplying by the enclosure `(98, 3)` of `σ_3 (θ - 10)`
gives `(686, 4)`, certifying valuation `3`. At `p = 5` no integer is a datum, since `2` is not a
square modulo `5`. -/

section Examples

private local instance : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) :=
  ⟨by simpa using Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two⟩

private local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The power basis `1, θ` of `ℚ(√2) = ℚ[X]/(X² - 2)`. -/
private noncomputable def pbSqrtTwo : PowerBasis ℚ (AdjoinRoot (X ^ 2 - C 2 : ℚ[X])) :=
  AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos 2)

/-- The integral minimal polynomial of `θ` is `X² - 2`. It is stated for the `ℤ`-algebra structure
`Ring.toIntAlgebra` that `TauCeti.PadicEmbeddingDatum` uses; `AdjoinRoot` carries its own
`ℤ`-algebra structure, equal to it because `ℤ`-algebra structures are unique. -/
private theorem minpoly_int_pbSqrtTwo_gen :
    @minpoly ℤ _ _ _ (Ring.toIntAlgebra _) pbSqrtTwo.gen = X ^ 2 - C 2 := by
  rw [Subsingleton.elim (Ring.toIntAlgebra _) (AdjoinRoot.instAlgebra (X ^ 2 - C 2 : ℚ[X]))]
  have hmin : minpoly ℚ pbSqrtTwo.gen = X ^ 2 - C 2 :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C 2 two_ne_zero)
  have hsq : pbSqrtTwo.gen ^ 2 - 2 = 0 := by
    simpa [hmin] using minpoly.aeval ℚ pbSqrtTwo.gen
  have hint : IsIntegral ℤ pbSqrtTwo.gen :=
    ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 two_ne_zero, by simpa using hsq⟩
  apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hmin]
  simp [C_ofNat]

/-- The datum `a = 3` of `ℚ(√2)` at `p = 7`: `f(3) = 7` and `f′(3) = 6`. -/
private noncomputable def datumThree : PadicEmbeddingDatum pbSqrtTwo 7 :=
  ofDvd 3 (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)
    (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)

/-- The datum `a = 4` of `ℚ(√2)` at `p = 7`: `f(4) = 14` and `f′(4) = 8`. -/
private noncomputable def datumFour : PadicEmbeddingDatum pbSqrtTwo 7 :=
  ofDvd 4 (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)
    (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)

/-- The data `3` and `4` pin different embeddings of `ℚ(√2)` into `ℚ_[7]`. -/
example : datumThree.embedding ≠ datumFour.embedding := by
  refine embedding_ne_embedding _ _ ((max_le (PadicInt.norm_le_one _)
    (PadicInt.norm_le_one _)).trans_eq ?_)
  simp only [datumThree, datumFour, ofDvd_point, Int.cast_ofNat]
  rw [show (3 : ℤ_[7]) - 4 = -1 by ring, norm_neg, norm_one]

/-- The root pinned by `3` is `≡ b (mod 7 ^ N)` for every integer `b` with `7 ∣ b - 3` and
`7 ^ N ∣ b² - 2`, since `f′(3) = 6` is prime to `7`. -/
private theorem norm_datumThree_embedding_gen_sub_le {b : ℤ} {N : ℕ} (h7 : (7 : ℤ) ∣ b - 3)
    (hN : (7 : ℤ) ^ N ∣ b ^ 2 - 2) :
    ‖datumThree.embedding pbSqrtTwo.gen - b‖ ≤ (7 : ℝ) ^ (-(N : ℤ)) := by
  rw [embedding_gen, PadicInt.norm_coe_sub_intCast]
  -- `f′(3) = 6` is prime to `7`.
  have hd : padicValInt 7 ((X ^ 2 - C 2 : ℤ[X]).derivative.eval 3) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by norm_num)
  have h := datumThree.norm_root_sub_intCast_le (b := b) (N := N) ?_ ?_
  · exact_mod_cast h
  · rw [datumThree, ofDvd_point, aeval_intCast_eq_intCast_eval, ← Int.cast_sub,
      PadicInt.norm_intCast_lt_norm_intCast_iff, minpoly_int_pbSqrtTwo_gen, hd]
    exact ⟨by norm_num, (padicValInt_dvd_iff (p := 7) 1 (b - 3)).mp (by simpa using h7)⟩
  · rw [datumThree, ofDvd_point, minpoly_int_pbSqrtTwo_gen, hd, Nat.cast_zero, add_zero]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    exact_mod_cast (padicValInt_dvd_iff (p := 7) N (b ^ (2 : ℕ) - 2)).mp (by simpa using hN)

/-- The root pinned by `3` is `≡ 10 (mod 49)`. -/
example : ‖datumThree.embedding pbSqrtTwo.gen - 10‖ ≤ (7 : ℝ) ^ (-2 : ℤ) := by
  exact_mod_cast norm_datumThree_embedding_gen_sub_le (b := 10) (N := 2) (by norm_num)
    (by norm_num)

/-- The root pinned by `3` is `≡ 108 (mod 343)`: `108 ≡ 3 (mod 7)` and
`f(108) = 11662 = 34 · 7³`. -/
example : ‖datumThree.embedding pbSqrtTwo.gen - 108‖ ≤ (7 : ℝ) ^ (-3 : ℤ) := by
  exact_mod_cast norm_datumThree_embedding_gen_sub_le (b := 108) (N := 3) (by norm_num)
    (by norm_num)

/-- The enclosures `(7, 2)` and `(98, 3)` certify valuations `1` and `2`. Their product
still has one digit of relative precision. -/
example : pbSqrtTwo.gen - 3 ≠ 0 ∧ (datumThree.embedding (pbSqrtTwo.gen - 3)).valuation = 1 ∧
    (datumThree.embedding (pbSqrtTwo.gen - 10)).valuation = 2 ∧
    (datumThree.embedding ((pbSqrtTwo.gen - 3) * (pbSqrtTwo.gen - 10))).valuation = 3 := by
  have hsub (a d : ℤ) (N : ℕ) (h7 : (7 : ℤ) ∣ a + d - 3) (hN : (7 : ℤ) ^ N ∣ (a + d) ^ 2 - 2) :
      ‖datumThree.embedding (pbSqrtTwo.gen - a) - d‖ ≤ (7 : ℝ) ^ (-(N : ℤ)) := by
    rw [map_sub, map_intCast, sub_sub, ← Int.cast_add]
    exact norm_datumThree_embedding_gen_sub_le h7 hN
  let E : PadicEnclosure 7 (datumThree.embedding (pbSqrtTwo.gen - 3)) :=
    ⟨7, 2, by exact_mod_cast hsub 3 7 2 (by norm_num) (by norm_num)⟩
  let F : PadicEnclosure 7 (datumThree.embedding (pbSqrtTwo.gen - 10)) :=
    ⟨98, 3, by exact_mod_cast hsub 10 98 3 (by norm_num) (by norm_num)⟩
  have h7 : padicValRat 7 7 = 1 := by exact_mod_cast padicValRat.self (p := 7) (by norm_num)
  have h2 : padicValRat 7 2 = 0 := by
    exact_mod_cast padicValInt.eq_zero_of_not_dvd (p := 7) (z := 2) (by norm_num)
  have hE : E.normalizedVal = 1 := by
    rw [E.normalizedVal_of_center_ne_zero (by norm_num)]
    norm_num [E, h7]
  have hF : F.normalizedVal = 2 := by
    rw [F.normalizedVal_of_center_ne_zero (by norm_num),
      show F.center = 2 * 7 ^ 2 by norm_num [F], padicValRat.mul (by norm_num) (by norm_num)]
    rw [padicValRat.pow, h7, h2]
    norm_num [F]
  have he : E.normalizedVal < E.prec := by rw [hE]; norm_num [E]
  have hf : F.normalizedVal < F.prec := by rw [hF]; norm_num [F]
  refine ⟨datumThree.ne_zero_of_zero_notMem_closedBall E (E.zero_notMem_closedBall_iff.mpr he),
    (E.valuation_eq_normalizedVal he).trans hE, (F.valuation_eq_normalizedVal hf).trans hF, ?_⟩
  rw [map_mul, (E.mul F).valuation_eq_normalizedVal
    ((E.normalizedVal_mul_lt_prec_iff F).mpr ⟨he, hf⟩)]
  norm_num [hE, hF]

/-- The embedding pinned by a datum restricts to the canonical map `ℚ → ℚ_[7]`. -/
example (q : ℚ) : datumThree.embedding (algebraMap ℚ _ q) = q := by
  simp

/-- No integer is a datum of `ℚ(√2)` at `p = 5`: `a² - 2` is never divisible by `5`. -/
example : IsEmpty (PadicEmbeddingDatum pbSqrtTwo 5) := by
  refine ⟨fun c => ?_⟩
  have h := c.eval_eq_zero_or_lt
  rw [minpoly_int_pbSqrtTwo_gen] at h
  have hndvd : ¬(5 : ℤ) ∣ c.point ^ 2 - 2 := by
    rw [Int.dvd_iff_emod_eq_zero]
    rcases (by omega : c.point % 5 = 0 ∨ c.point % 5 = 1 ∨ c.point % 5 = 2 ∨ c.point % 5 = 3 ∨
      c.point % 5 = 4) with h5 | h5 | h5 | h5 | h5 <;>
      simp [pow_two, Int.sub_emod, Int.mul_emod, h5]
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h
  rcases h with h | h
  · exact hndvd (h ▸ dvd_zero _)
  · have h0 := padicValInt.eq_zero_of_not_dvd (p := 5) (by exact_mod_cast hndvd)
    omega

end Examples

end PadicEmbeddingDatum

end TauCeti
