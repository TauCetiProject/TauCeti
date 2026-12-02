/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Real stable polynomials

A real multivariate polynomial `p` is *real stable* (`MvPolynomial.IsRealStable`) when it does not
vanish at any complex point all of whose coordinates lie in the open upper half-plane. With this
convention the zero polynomial is not real stable.

This file proves the three closure properties of real stability that Marcus, Spielman and
Srivastava use to show that expected characteristic polynomials of independent rank-one updates
of a real symmetric matrix are real-rooted:

* determinantal polynomials `det(x I + D + Σᵢ yᵢ aᵢ aᵢᵀ)`, with `D` real symmetric and `aᵢ` real
  vectors, are real stable in the variables `x` and `yᵢ`;
* if `p` is real stable and `α, β ≥ 0`, then so is `p + α ∂p/∂zⱼ + β ∂p/∂zₖ`;
* if `p` is real stable and monic in a distinguished variable `x`, then specialising the other
  variables to real numbers leaves a real-rooted polynomial in `x`.

Marcus, Spielman and Srivastava derive these from results of Borcea and Brändén (for
`det(Σ zᵢ Aᵢ)` with positive semidefinite `Aᵢ`, and for linear stability preservers) and from
Hurwitz's theorem. The forms here allow `D` to be any real symmetric matrix, and are those needed
for the real-rootedness of expected characteristic polynomials; their proofs use neither of those
theorems (see the implementation notes).

## Main definitions

* `MvPolynomial.IsRealStable`: `p` does not vanish on the product of open upper half-planes.

## Main results

* `Matrix.IsSymm.isRealStable_det`: determinantal polynomials are real stable.
* `MvPolynomial.IsRealStable.add_pderiv`: real stability is preserved by
  `p ↦ p + α ∂p/∂zⱼ + β ∂p/∂zₖ` for `α, β ≥ 0`.
* `MvPolynomial.IsRealStable.splits_map_eval`: a real stable polynomial monic in `x` specialises
  at real values of the other variables to a real-rooted polynomial in `x`.
* `Polynomial.eval_add_derivative_ne_zero`: if a complex polynomial `h` has no root in the closed
  upper half-plane, neither has `h + h'`.

## Implementation notes

* At a point of the upper half-plane the determinantal matrix is `R + i S` with `R` and `S` real
  symmetric and `S` positive definite, so `w* (R + i S) w` has positive imaginary part for `w ≠ 0`.
* Restricted to the line `z + u (α eⱼ + β eₖ)`, the polynomial `p` becomes a one-variable
  polynomial `h` with no root in the closed upper half-plane, and the new polynomial at `z` is
  `h(0) + h'(0) = h(0) (1 + Σ_r 1 / (0 - r))`, where each `1 / (0 - r)` has negative imaginary part.
* If every complex root of the monic polynomial `x ↦ p(x, c + iε)` lies in the closed lower
  half-plane, its value at `x₀` has absolute value at least `(Im x₀)ᴺ`; letting `ε → 0` gives the
  same bound for `x ↦ p(x, c)`, which therefore has only real roots.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132, Definition 6.1,
  Lemma 6.2, Corollary 6.4 and the restriction to real values after it (§6, p. 10).
-/

public section

open Complex ComplexConjugate

namespace Polynomial

/-- If a complex polynomial `h` has no root in the closed upper half-plane, then neither has
`h + h'`. -/
theorem eval_add_derivative_ne_zero {h : ℂ[X]} (hh : ∀ u : ℂ, 0 ≤ u.im → h.eval u ≠ 0) {u : ℂ}
    (hu : 0 ≤ u.im) : (h + derivative h).eval u ≠ 0 := by
  have h0 := hh u hu
  rw [eval_add, (IsAlgClosed.splits h).eval_derivative_eq_eval_mul_sum h0, ← mul_one_add]
  refine mul_ne_zero h0 fun hS ↦ ?_
  have him : ∀ r ∈ h.roots, (1 / (u - r)).im < 0 := by
    intro r hr
    have hr : r.im < 0 := by
      by_contra! hr'
      exact hh r hr' (isRoot_of_mem_roots hr)
    have hur : 0 < (u - r).im := by rw [sub_im]; linarith
    rw [one_div, inv_im, neg_div, neg_lt_zero]
    exact div_pos hur (normSq_pos.2 fun h' ↦ by simp [h'] at hur)
  rcases eq_or_ne h.roots 0 with hr | hr
  · simp [hr] at hS
  · have hlt : (h.roots.map fun z ↦ 1 / (u - z)).sum.im < 0 := by
      have := map_multiset_sum imAddGroupHom (h.roots.map fun z ↦ 1 / (u - z))
      simp only [coe_imAddGroupHom, Multiset.map_map, Function.comp_def] at this
      rw [this]
      exact (Multiset.sum_lt_sum_of_nonempty hr him).trans_eq (by simp)
    have := congrArg im hS
    simp only [add_im, one_im, zero_im, zero_add] at this
    linarith

end Polynomial

namespace MvPolynomial

variable {σ : Type*} {p q : MvPolynomial σ ℝ}

/-- A real multivariate polynomial is *real stable* if it does not vanish at any complex point
whose coordinates all have positive imaginary part. The zero polynomial is not real stable. -/
def IsRealStable (p : MvPolynomial σ ℝ) : Prop :=
  ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → aeval z p ≠ 0

/-- Unfolding lemma for `MvPolynomial.IsRealStable`. -/
theorem isRealStable_iff :
    p.IsRealStable ↔ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → aeval z p ≠ 0 :=
  Iff.rfl

/-- A real stable polynomial does not vanish on the product of open upper half-planes. -/
theorem IsRealStable.aeval_ne_zero (hp : p.IsRealStable) {z : σ → ℂ} (hz : ∀ i, 0 < (z i).im) :
    aeval z p ≠ 0 :=
  hp z hz

/-- A real stable polynomial is not zero. -/
theorem IsRealStable.ne_zero (hp : p.IsRealStable) : p ≠ 0 := by
  rintro rfl
  exact hp (fun _ ↦ I) (fun _ ↦ by simp) (map_zero _)

/-- A constant is real stable exactly when it is nonzero. -/
@[simp]
theorem isRealStable_C_iff {c : ℝ} : (C c : MvPolynomial σ ℝ).IsRealStable ↔ c ≠ 0 :=
  ⟨fun h hc ↦ h.ne_zero (by simp [hc]), fun hc _ _ ↦ by simpa using hc⟩

/-- A variable is real stable. -/
@[simp]
theorem isRealStable_X (i : σ) : (X i : MvPolynomial σ ℝ).IsRealStable :=
  fun z hz h ↦ (hz i).ne' (by simp [← aeval_X (R := ℝ) z i, h])

/-- A product of real stable polynomials is real stable. -/
theorem IsRealStable.mul (hp : p.IsRealStable) (hq : q.IsRealStable) : (p * q).IsRealStable :=
  fun z hz ↦ by simpa only [map_mul] using mul_ne_zero (hp z hz) (hq z hz)

/-- Let `L` be a derivation of real polynomials sending each variable `Xᵢ` to the constant `vᵢ`.
Along the complex line `u ↦ z + u v`, the derivative of the restriction of `p` is the restriction
of `L p`. -/
private theorem derivative_aeval_line (z : σ → ℂ) (v : σ → ℝ)
    (L : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ)) (hL : ∀ i, L (X i) = C (v i))
    (p : MvPolynomial σ ℝ) :
    Polynomial.derivative (aeval (fun i ↦ Polynomial.C (z i) +
        Polynomial.C (v i : ℂ) * Polynomial.X) p) =
      aeval (fun i ↦ Polynomial.C (z i) + Polynomial.C (v i : ℂ) * Polynomial.X) (L p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, hL]
    simp [Polynomial.algebraMap_apply]
    ring

/-- Real stability is preserved by the operator `p ↦ p + α ∂p/∂zⱼ + β ∂p/∂zₖ` for `α, β ≥ 0`. -/
theorem IsRealStable.add_pderiv (hp : p.IsRealStable) (j k : σ) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) :
    (p + C α * pderiv j p + C β * pderiv k p).IsRealStable := by
  classical
  intro z hz
  set v : σ → ℝ := Pi.single j α + Pi.single k β
  have hv (i : σ) : 0 ≤ v i := add_nonneg
    (by by_cases h : i = j <;> simp [h, hα]) (by by_cases h : i = k <;> simp [h, hβ])
  set φ := aeval (R := ℝ) fun i ↦ Polynomial.C (z i) + Polynomial.C (v i : ℂ) * Polynomial.X
  have heval (r : MvPolynomial σ ℝ) (u : ℂ) : (φ r).eval u = aeval (fun i ↦ z i + v i * u) r := by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.restrictScalars_apply ℝ, comp_aeval_apply]
    simp
  have hL (i : σ) : (α • pderiv j + β • pderiv k : Derivation ℝ _ _) (X i) = C (v i) := by
    simp only [add_apply, smul_apply, pderiv_X, v, Pi.add_apply, Pi.single_apply, smul_eq_C_mul]
    split_ifs <;> simp
  have key := Polynomial.eval_add_derivative_ne_zero (h := φ p) (u := 0) (fun u hu ↦ by
    rw [heval]
    refine hp _ fun i ↦ ?_
    simpa using add_pos_of_pos_of_nonneg (hz i) (mul_nonneg (hv i) hu)) (by simp)
  rw [derivative_aeval_line z v _ hL, ← map_add, heval] at key
  simpa [add_assoc, smul_eq_C_mul] using key

/-- A monic complex polynomial whose roots all lie in the closed lower half-plane has absolute
value at least `(Im x)ⁿ` at every point `x` of the upper half-plane, `n` being its degree. -/
private theorem pow_natDegree_le_norm_eval {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hroots : ∀ r ∈ Q.roots, r.im ≤ 0) {x : ℂ} (hx : 0 < x.im) :
    x.im ^ Q.natDegree ≤ ‖Q.eval x‖ := by
  have hspl := IsAlgClosed.splits Q
  rw [hspl.eval_eq_prod_roots_of_monic hQ, Multiset.norm_prod_map, hspl.natDegree_eq_card_roots,
    ← Multiset.prod_replicate, ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hx.le) fun r hr ↦ ?_
  calc x.im ≤ (x - r).im := by rw [sub_im]; linarith [hroots r hr]
    _ ≤ ‖x - r‖ := im_le_norm _

/-- Specialisation at real values: if `p` in the variables `x = X none` and `yₜ = X (some t)` is
real stable and monic as a polynomial in `x`, then setting every `yₜ` to a real number `c t`
leaves a real-rooted polynomial in `x`. -/
theorem IsRealStable.splits_map_eval {τ : Type*} {p : MvPolynomial (Option τ) ℝ}
    (hp : p.IsRealStable) (hmon : (optionEquivLeft ℝ τ p).Monic) (c : τ → ℝ) :
    ((optionEquivLeft ℝ τ p).map (eval c)).Splits := by
  set P := optionEquivLeft ℝ τ p
  -- the point `(x, c + iε)`
  set w : ℂ → ℝ → Option τ → ℂ := fun x ε o ↦ o.elim x fun t ↦ (c t : ℂ) + ε * I
  have hq (x : ℂ) : Polynomial.aeval x (P.map (eval c)) = aeval (w x 0) p := by
    have hs : (algebraMap ℝ ℂ).comp (eval c) =
        (aeval (R := ℝ) fun t ↦ (c t : ℂ) + ((0 : ℝ) : ℂ) * I).toRingHom := by
      ext <;> simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, hs]
    exact (optionEquivLeft_elim_aeval _ _ p).symm
  have hupper (x : ℂ) (hx : 0 < x.im) : Polynomial.aeval x (P.map (eval c)) ≠ 0 := by
    have hbound (ε : ℝ) (hε : 0 < ε) : x.im ^ P.natDegree ≤ ‖aeval (w x ε) p‖ := by
      have hw (y : ℂ) (hy : 0 < y.im) (o : Option τ) : 0 < (w y ε o).im := by
        cases o <;> simpa [w]
      set φ := (aeval (R := ℝ) fun t ↦ (c t : ℂ) + ε * I).toRingHom
      have hQ : (P.map φ).Monic := hmon.map φ
      have hev (y : ℂ) : aeval (w y ε) p = (P.map φ).eval y := optionEquivLeft_elim_aeval _ _ p
      rw [hev, ← hmon.natDegree_map φ]
      refine pow_natDegree_le_norm_eval hQ (fun r hr ↦ ?_) hx
      by_contra! h
      exact hp _ (hw r h) ((hev r).trans ((Polynomial.mem_roots hQ.ne_zero).1 hr))
    have hcont : Continuous fun ε : ℝ ↦ aeval (w x ε) p := by
      simp only [aeval_def, eval₂_eq_eval_map]
      refine (continuous_eval _).comp (continuous_pi fun o ↦ ?_)
      cases o <;> simp only [w, Option.elim] <;> fun_prop
    have hlim : x.im ^ P.natDegree ≤ ‖aeval (w x 0) p‖ :=
      ge_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).norm
        (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) hbound)
    rw [hq, ← norm_pos_iff]
    exact (pow_pos hx _).trans_le hlim
  refine Polynomial.Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _) fun a ha ↦ ?_
  rw [Polynomial.mem_rootSet'] at ha
  have him : a.im = 0 := by
    rcases lt_trichotomy a.im 0 with h | h | h
    · refine absurd ?_ (hupper (conj a) (by simpa using h))
      rw [Polynomial.aeval_conj, ha.2, map_zero]
    · exact h
    · exact absurd ha.2 (hupper a h)
  exact ⟨a.re, Complex.ext (by simp) (by simp [him])⟩

end MvPolynomial

namespace Matrix

open MvPolynomial

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- For a real symmetric matrix `D` and real vectors `aᵢ`, the determinantal polynomial
`det(x I + D + Σᵢ yᵢ aᵢ aᵢᵀ)` in the variables `x = X none` and `yᵢ = X (some i)` is real
stable. -/
theorem IsSymm.isRealStable_det {D : Matrix n n ℝ} (hD : D.IsSymm) (a : ι → n → ℝ) :
    (det ((X none : MvPolynomial (Option ι) ℝ) • (1 : Matrix n n (MvPolynomial (Option ι) ℝ)) +
      D.map C + ∑ i, (X (some i) : MvPolynomial (Option ι) ℝ) •
        (vecMulVec (a i) (a i)).map C)).IsRealStable := by
  intro z hz
  set b : ι → n → ℂ := fun i k ↦ a i k
  have hM : (aeval z).mapMatrix ((X none : MvPolynomial (Option ι) ℝ) •
      (1 : Matrix n n (MvPolynomial (Option ι) ℝ)) + D.map C +
      ∑ i, (X (some i) : MvPolynomial (Option ι) ℝ) • (vecMulVec (a i) (a i)).map C) =
      z none • 1 + D.map (↑) + ∑ i, z (some i) • vecMulVec (b i) (b i) := by
    ext j k
    simp [Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply, b, apply_ite (aeval z)]
  rw [AlgHom.map_det, hM]
  intro hdet
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hDh : (D.map ((↑) : ℝ → ℂ)).IsHermitian := by
    ext j k
    simp [hD.apply j k]
  have hb (i : ι) : star w ⬝ᵥ b i = star (b i ⬝ᵥ w) := by
    rw [star_dotProduct]
    congr 2
    ext k
    simp [b]
  have hww : star w ⬝ᵥ w = ((∑ k, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have hexp := congrArg (fun v ↦ (star w ⬝ᵥ v).im) hw
  simp only [add_mulVec, smul_mulVec, one_mulVec, sum_mulVec, vecMulVec_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sum, hb, hww] at hexp
  have hD0 : (star w ⬝ᵥ D.map (↑) *ᵥ w).im = 0 := hDh.im_star_dotProduct_mulVec_self w
  simp only [add_im, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, star_def,
    conj_mul', ← ofReal_pow, im_sum, im_mul_ofReal, hD0, dotProduct_zero, zero_im,
    add_zero] at hexp
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw0
  have hpos : 0 < ∑ k, ‖w k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ by positivity)
      ⟨k, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hk) 2⟩
  have := mul_pos (hz none) hpos
  have : 0 ≤ ∑ i, (z (some i)).im * ‖b i ⬝ᵥ w‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz (some i)).le (by positivity)
  linarith

end Matrix
