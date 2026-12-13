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
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Analysis.Complex.Polynomial.LowerHalfPlane
import TauCeti.Analysis.Polynomial.RootLocation
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Real stable polynomials

A real multivariate polynomial `p` is *real stable* (`MvPolynomial.IsRealStable`) when it does not
vanish at any complex point all of whose coordinates lie in the open upper half-plane. With this
convention the zero polynomial is not real stable.

This file proves the three closure properties of real stability and their consequence for expected
characteristic polynomials of independent rank-one updates of a real symmetric matrix:

* determinantal polynomials `det(x I + D + Σᵢ yᵢ aᵢ aᵢᵀ)`, with `D` real symmetric and `aᵢ` real
  vectors, are real stable in the variables `x` and `yᵢ`;
* if `p` is real stable and `α, β ≥ 0`, then so is `p + α ∂p/∂zⱼ + β ∂p/∂zₖ`;
* if `p` is real stable and monic in a distinguished variable `x`, then specialising the other
  variables to real numbers leaves a real-rooted polynomial in `x`;
* for real symmetric `D`, real vectors `aᵢ, bᵢ`, and weights `pᵢ ∈ [0, 1]`, the weighted sum
  `Σ_S (Π_{i ∈ S} pᵢ)(Π_{i ∉ S} (1 - pᵢ)) det(x I + D + Σ_{i ∈ S} aᵢ aᵢᵀ + Σ_{i ∉ S} bᵢ bᵢᵀ)`
  splits over `ℝ`.

Marcus, Spielman and Srivastava derive the three closure properties from results of Borcea and
Brändén (for `det(Σ zᵢ Aᵢ)` with positive semidefinite `Aᵢ`, and for linear stability preservers)
and from Hurwitz's theorem. The forms here allow `D` to be any real symmetric matrix and avoid both
of those theorems (see the implementation notes).

## Main definitions

* `MvPolynomial.IsRealStable`: `p` does not vanish on the product of open upper half-planes.

## Main results

* `Matrix.IsSymm.isRealStable_det`: determinantal polynomials are real stable.
* `MvPolynomial.IsRealStable.add_pderiv`: real stability is preserved by
  `p ↦ p + α ∂p/∂zⱼ + β ∂p/∂zₖ` for `α, β ≥ 0`.
* `MvPolynomial.IsRealStable.splits_map_eval`: a real stable polynomial monic in `x` specialises
  at real values of the other variables to a real-rooted polynomial in `x`.
* `Matrix.IsSymm.splits_sum_prod_charpoly`: expected characteristic polynomials of independent
  rank-one updates of a real symmetric matrix split over `ℝ`.

## Implementation notes

* At a point of the upper half-plane the determinantal matrix is `R + i S` with `R` and `S` real
  symmetric and `S` positive definite, so `w* (R + i S) w` has positive imaginary part for `w ≠ 0`.
* Restricted to the line `z + u (α eⱼ + β eₖ)`, the polynomial `p` becomes a one-variable
  polynomial `h` with no root in the closed upper half-plane, and the new polynomial at `z` is
  `h(0) + h'(0) = h(0) (1 + Σ_r 1 / (0 - r))`, where each `1 / (0 - r)` has negative imaginary part.
* If every complex root of the monic polynomial `x ↦ p(x, c + iε)` lies in the closed lower
  half-plane, its value at `x₀` has absolute value at least `(Im x₀)ᴺ`; letting `ε → 0` gives the
  same bound for `x ↦ p(x, c)`, which therefore has only real roots.
* By the adjugate matrix determinant lemma (`Matrix.det_add_smul_vecMulVec`), the determinantal
  polynomial `det(x I + D + Σᵢ (uᵢ aᵢ aᵢᵀ + vᵢ bᵢ bᵢᵀ))` has degree at most `1` in each `uᵢ` and
  `vᵢ`. Iterating `1 + pᵢ ∂/∂uᵢ + (1 - pᵢ) ∂/∂vᵢ` preserves real stability, degree at most `1` in
  every update variable, and monicity in `x`; specialising all update variables to `0` yields the
  expected characteristic polynomial.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132, Definition 6.1,
  Lemma 6.2, Corollary 6.4, Lemma 6.5, and Theorem 6.6 (§6, pp. 10–11).
-/

public section

open Complex ComplexConjugate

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
  have hderiv := derivative_aeval_C_add_C_mul_X_eq_aeval_of_derivation z v _ hL p
  simp only [Complex.coe_algebraMap] at hderiv
  rw [hderiv, ← map_add, heval] at key
  simpa [add_assoc, smul_eq_C_mul] using key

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
      simpa [hQ.leadingCoeff] using
        (IsAlgClosed.splits (P.map φ)).norm_leadingCoeff_mul_pow_le_norm_eval hx.le fun r hr ↦ by
          have hr' : r.im ≤ 0 := by
            by_contra! h
            exact hp _ (hw r h) ((hev r).trans ((Polynomial.mem_roots hQ.ne_zero).1 hr))
          calc x.im ≤ (x - r).im := by rw [sub_im]; linarith
            _ ≤ ‖x - r‖ := im_le_norm _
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

section ExpectedCharpoly

open Finset

private theorem coeff_optionEquivLeft_pderiv_some {τ : Type*} (t : τ)
    (f : MvPolynomial (Option τ) ℝ) (k : ℕ) :
    (optionEquivLeft ℝ τ (pderiv (some t) f)).coeff k =
      pderiv t ((optionEquivLeft ℝ τ f).coeff k) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    simp only [pderiv_monomial, optionEquivLeft_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    have hnone : (m - Finsupp.single (some t) (1 : ℕ)) none = m none := by
      simp [Finsupp.tsub_apply]
    rw [hnone]
    by_cases h : m none = k
    · subst h
      simp only [↓reduceIte, pderiv_monomial]
      have hsome : (m - Finsupp.single (some t) (1 : ℕ)).some = m.some - Finsupp.single t 1 := by
        ext s
        simp [Finsupp.tsub_apply, Finsupp.single_apply]
      rw [hsome]
      rfl
    · simp [h]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]

private theorem monic_optionEquivLeft_add_pderiv {τ : Type*} {f : MvPolynomial (Option τ) ℝ}
    (hmon : (optionEquivLeft ℝ τ f).Monic) (j k : τ) (α β : ℝ) :
    (optionEquivLeft ℝ τ
      (f + C α * pderiv (some j) f + C β * pderiv (some k) f)).Monic := by
  set P := optionEquivLeft ℝ τ f
  set Qj := optionEquivLeft ℝ τ (pderiv (some j) f)
  set Qk := optionEquivLeft ℝ τ (pderiv (some k) f)
  have hzero (t : τ) {m : ℕ} (hm : P.natDegree ≤ m) :
      (optionEquivLeft ℝ τ (pderiv (some t) f)).coeff m = 0 := by
    rw [coeff_optionEquivLeft_pderiv_some]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [hmon.coeff_natDegree, pderiv_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have hdeg : (P + Polynomial.C (C α) * Qj + Polynomial.C (C β) * Qk).natDegree ≤ P.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hm, Qj, Qk, hzero j hm.le, hzero k hm.le,
      mul_zero, add_zero]
  have hcoeff : (P + Polynomial.C (C α) * Qj + Polynomial.C (C β) * Qk).coeff P.natDegree = 1 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, hmon.coeff_natDegree, Qj, Qk,
      hzero j le_rfl, hzero k le_rfl, mul_zero, add_zero]
  have hdeg_eq : (P + Polynomial.C (C α) * Qj + Polynomial.C (C β) * Qk).natDegree = P.natDegree :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmap : optionEquivLeft ℝ τ (f + C α * pderiv (some j) f + C β * pderiv (some k) f) =
      P + Polynomial.C (C α) * Qj + Polynomial.C (C β) * Qk := by
    simp [P, Qj, Qk]
  rw [hmap, Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff]

private theorem degreeOf_pderiv_le {σ : Type*} (i j : σ) (f : MvPolynomial σ ℝ) :
    (pderiv j f).degreeOf i ≤ f.degreeOf i := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [f.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [pderiv_monomial, coeff_monomial] at hne
  split_ifs at hne with hmeq
  · subst hmeq
    have hsub : (m' - Finsupp.single j (1 : ℕ)) i ≤ m' i := by
      simp [Finsupp.tsub_apply]
    exact hsub.trans (degreeOf_le_iff.1 le_rfl m' hm')
  · exact (hne rfl).elim

private theorem degreeOf_add_pderiv_le {σ : Type*} {f : MvPolynomial σ ℝ} {i : σ}
    (hf : f.degreeOf i ≤ 1) (j k : σ) (α β : ℝ) :
    (f + C α * pderiv j f + C β * pderiv k f).degreeOf i ≤ 1 := by
  refine (degreeOf_add_le i _ _).trans (max_le ((degreeOf_add_le i _ _).trans (max_le hf ?_)) ?_)
  · exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pderiv_le i j f).trans hf)
  · exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pderiv_le i k f).trans hf)

private theorem map_eval_optionEquivLeft {τ : Type*} (z : τ → ℝ) (f : MvPolynomial (Option τ) ℝ) :
    (optionEquivLeft ℝ τ f).map (eval z) =
      aeval (fun o : Option τ ↦ o.elim Polynomial.X (fun t ↦ Polynomial.C (z t))) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p o ih =>
    cases o <;> simp [ih]

private theorem prod_sub_single_eq_update {σ S : Type*} [CommRing S] [DecidableEq σ]
    (m : σ →₀ ℕ) (z : σ → S) {w : σ} (hmw : m w = 1) :
    ((m - Finsupp.single w (1 : ℕ)).prod fun s k ↦ z s ^ k) =
      m.prod fun s k ↦ (Function.update z w 1 s) ^ k := by
  rw [Finsupp.prod_of_support_subset (m - Finsupp.single w (1 : ℕ)) (s := m.support)
    (fun s hs ↦ by
      rw [Finsupp.mem_support_iff] at hs ⊢
      intro h0
      exact hs (by simp [Finsupp.tsub_apply, h0]))
    (fun s k ↦ z s ^ k) (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  by_cases hsw : s = w
  · subst hsw
    simp [hmw]
  · simp [Finsupp.tsub_apply, hsw]

private theorem monomial_aeval_add_pderiv_of_le_one {σ S : Type*} [CommRing S] [Algebra ℝ S]
    [DecidableEq σ] (m : σ →₀ ℕ) (r : ℝ) {u v : σ} (huv : u ≠ v)
    (hmu : m u ≤ 1) (hmv : m v ≤ 1) {α β : ℝ} (hαβ : α + β = 1)
    {z : σ → S} (hzu : z u = 0) (hzv : z v = 0) :
    aeval z (monomial m r + C α * pderiv u (monomial m r) + C β * pderiv v (monomial m r)) =
      algebraMap ℝ S α * aeval (Function.update z u 1) (monomial m r) +
        algebraMap ℝ S β * aeval (Function.update z v 1) (monomial m r) := by
  have hprod_zero (w : σ) (z' : σ → S) (hmw : m w = 1) (hzw : z' w = 0) :
      (m.prod fun s k ↦ z' s ^ k) = 0 :=
    Finset.prod_eq_zero (i := w) (by rw [Finsupp.mem_support_iff]; omega) (by simp [hmw, hzw])
  have hprod_eq (w : σ) (hmw : m w = 0) :
      (m.prod fun s k ↦ (Function.update z w 1 s) ^ k) = m.prod fun s k ↦ z s ^ k :=
    Finset.prod_congr rfl fun s hs ↦ by
      have hsw : s ≠ w := fun h ↦ (Finsupp.mem_support_iff.1 hs) (h ▸ hmw)
      simp [hsw]
  simp only [map_add, map_mul, aeval_C, pderiv_monomial, aeval_monomial]
  rcases (by omega : m u = 0 ∨ m u = 1) with hmu0 | hmu1 <;>
    rcases (by omega : m v = 0 ∨ m v = 1) with hmv0 | hmv1
  · rw [hmu0, hmv0, hprod_eq u hmu0, hprod_eq v hmv0]
    have h1 : algebraMap ℝ S α + algebraMap ℝ S β = 1 := by rw [← map_add, hαβ, map_one]
    simp only [Nat.cast_zero, map_zero, mul_zero, zero_mul, add_zero]
    calc algebraMap ℝ S r * m.prod (fun s k ↦ z s ^ k)
        = (algebraMap ℝ S α + algebraMap ℝ S β) *
            (algebraMap ℝ S r * m.prod (fun s k ↦ z s ^ k)) := by rw [h1, one_mul]
      _ = _ := by ring
  · rw [hmu0, hmv1, hprod_zero v z hmv1 hzv,
      hprod_zero v (Function.update z u 1) hmv1 (by simp [huv.symm, hzv]),
      prod_sub_single_eq_update m z hmv1]
    simp [mul_comm, mul_left_comm]
  · rw [hmu1, hmv0, hprod_zero u z hmu1 hzu,
      hprod_zero u (Function.update z v 1) hmu1 (by simp [huv, hzu]),
      prod_sub_single_eq_update m z hmu1]
    simp [mul_comm, mul_left_comm]
  · have h0_du : ((m - Finsupp.single u (1 : ℕ)).prod fun s k ↦ z s ^ k) = 0 := by
      have hv1 : (m - Finsupp.single u (1 : ℕ)) v = 1 := by
        simp [Finsupp.tsub_apply, huv.symm, hmv1]
      exact Finset.prod_eq_zero (i := v) (by rw [Finsupp.mem_support_iff]; omega)
        (by simp [hv1, hzv])
    have h0_dv : ((m - Finsupp.single v (1 : ℕ)).prod fun s k ↦ z s ^ k) = 0 := by
      have hu1 : (m - Finsupp.single v (1 : ℕ)) u = 1 := by
        simp [Finsupp.tsub_apply, huv, hmu1]
      exact Finset.prod_eq_zero (i := u) (by rw [Finsupp.mem_support_iff]; omega)
        (by simp [hu1, hzu])
    rw [hprod_zero u z hmu1 hzu, h0_du, h0_dv,
      hprod_zero v (Function.update z u 1) hmv1 (by simp [huv.symm, hzv]),
      hprod_zero u (Function.update z v 1) hmu1 (by simp [huv, hzu])]
    simp

private theorem aeval_add_pderiv_of_degreeOf_le_one {σ S : Type*} [CommRing S] [Algebra ℝ S]
    [DecidableEq σ] {f : MvPolynomial σ ℝ} {u v : σ} (huv : u ≠ v)
    (hu : f.degreeOf u ≤ 1) (hv : f.degreeOf v ≤ 1) {α β : ℝ} (hαβ : α + β = 1)
    {z : σ → S} (hzu : z u = 0) (hzv : z v = 0) :
    aeval z (f + C α * pderiv u f + C β * pderiv v f) =
      algebraMap ℝ S α * aeval (Function.update z u 1) f +
        algebraMap ℝ S β * aeval (Function.update z v 1) f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simpa only [map_add, map_mul] using
    monomial_aeval_add_pderiv_of_le_one m (f.coeff m) huv
      (degreeOf_le_iff.1 hu m hm) (degreeOf_le_iff.1 hv m hm) hαβ hzu hzv

private theorem degreeOf_det_eq_zero {σ : Type*} (s : σ)
    (M : Matrix n n (MvPolynomial σ ℝ)) (hM : ∀ i j, (M i j).degreeOf s = 0) :
    M.det.degreeOf s = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le s _ _).trans (Finset.sup_le fun π _ ↦ ?_))
  have hsmul : (Equiv.Perm.sign π • ∏ i, M (π i) i).degreeOf s ≤
      (∏ i, M (π i) i).degreeOf s := by
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : ℝ →+* MvPolynomial σ ℝ)]
    exact degreeOf_C_mul_le _ _ _
  refine hsmul.trans ((degreeOf_prod_le s _ _).trans ?_)
  simp [hM]

omit [Fintype n] in
private theorem degreeOf_baseMatrix_eq_zero [DecidableEq ι] (D : Matrix n n ℝ) (c : ι → n → ℝ)
    (t₀ : ι) (i j : n) :
    ((((X none : MvPolynomial (Option ι) ℝ) • 1 + D.map C +
      ∑ t ∈ Finset.univ.erase t₀, (X (some t) : MvPolynomial (Option ι) ℝ) •
        (vecMulVec (c t) (c t)).map C : Matrix n n (MvPolynomial (Option ι) ℝ)) i j).degreeOf
      (some t₀)) = 0 := by
  set A : Matrix n n (MvPolynomial (Option ι) ℝ) :=
    (X none : MvPolynomial (Option ι) ℝ) • 1 + D.map C +
      ∑ t ∈ Finset.univ.erase t₀, (X (some t) : MvPolynomial (Option ι) ℝ) •
        (vecMulVec (c t) (c t)).map C
  have hsum : (∑ t ∈ Finset.univ.erase t₀,
      ((X (some t) : MvPolynomial (Option ι) ℝ) • (vecMulVec (c t) (c t)).map C) i j).degreeOf
      (some t₀) = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t ht ↦ ?_))
    have hne : t₀ ≠ t := (Finset.mem_erase.1 ht).1.symm
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X, hne, degreeOf_C])
  have h1 : (((X none : MvPolynomial (Option ι) ℝ) •
      (1 : Matrix n n (MvPolynomial (Option ι) ℝ))) i j).degreeOf (some t₀) = 0 := by
    by_cases hij : i = j <;> simp [hij, degreeOf_X]
  have hAij : A i j =
      ((X none : MvPolynomial (Option ι) ℝ) • (1 : Matrix n n (MvPolynomial (Option ι) ℝ))) i j +
      C (D i j) + ∑ t ∈ Finset.univ.erase t₀,
        ((X (some t) : MvPolynomial (Option ι) ℝ) • (vecMulVec (c t) (c t)).map C) i j := by
    simp [A, Matrix.sum_apply]
  rw [hAij]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le (by omega) (by simp [degreeOf_C])))
      (by omega)))

private theorem degreeOf_det_rankOne_le_one (D : Matrix n n ℝ) (c : ι → n → ℝ) (t₀ : ι) :
    (det ((X none : MvPolynomial (Option ι) ℝ) • (1 : Matrix n n (MvPolynomial (Option ι) ℝ)) +
      D.map C + ∑ t, (X (some t) : MvPolynomial (Option ι) ℝ) •
        (vecMulVec (c t) (c t)).map C)).degreeOf (some t₀) ≤ 1 := by
  classical
  let A : Matrix n n (MvPolynomial (Option ι) ℝ) :=
    (X none : MvPolynomial (Option ι) ℝ) • 1 + D.map C +
      ∑ t ∈ Finset.univ.erase t₀, (X (some t) : MvPolynomial (Option ι) ℝ) •
        (vecMulVec (c t) (c t)).map C
  let u : n → MvPolynomial (Option ι) ℝ := fun i ↦ C (c t₀ i)
  have hsplit : (X none : MvPolynomial (Option ι) ℝ) •
        (1 : Matrix n n (MvPolynomial (Option ι) ℝ)) +
      D.map C + ∑ t, (X (some t) : MvPolynomial (Option ι) ℝ) • (vecMulVec (c t) (c t)).map C =
      A + (X (some t₀) : MvPolynomial (Option ι) ℝ) • vecMulVec u u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
    have hvu : (vecMulVec (c t₀) (c t₀)).map (C : ℝ → MvPolynomial (Option ι) ℝ) =
        vecMulVec u u := by ext i j; simp [vecMulVec_apply, u]
    rw [hvu]; simp only [A]; abel
  have hA : ∀ i j, (A i j).degreeOf (some t₀) = 0 := degreeOf_baseMatrix_eq_zero D c t₀
  have hAu : ∀ i j, ((A + vecMulVec u u) i j).degreeOf (some t₀) = 0 := fun i j ↦ by
    rw [Matrix.add_apply, Matrix.vecMulVec_apply]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
      (max_le (by rw [hA]) (by simp only [u, ← map_mul, degreeOf_C, le_rfl])))
  rw [hsplit, det_add_smul_vecMulVec]
  have h0A := degreeOf_det_eq_zero (some t₀) A hA
  have h0Au := degreeOf_det_eq_zero (some t₀) (A + vecMulVec u u) hAu
  have hdiff : ((A + vecMulVec u u).det - A.det).degreeOf (some t₀) = 0 := by
    have hneg : (-1 : MvPolynomial (Option ι) ℝ) = C (-1) := by simp
    rw [sub_eq_add_neg, neg_eq_neg_one_mul, hneg]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
      (max_le (by omega) ((degreeOf_C_mul_le _ _ _).trans (by omega))))
  exact (degreeOf_add_le _ _ _).trans (max_le (by omega) ((degreeOf_mul_le _ _ _).trans
    (by simp [hdiff])))

private theorem monic_optionEquivLeft_det_rankOne (D : Matrix n n ℝ) (c : ι → n → ℝ) :
    (optionEquivLeft ℝ ι
      (det ((X none : MvPolynomial (Option ι) ℝ) • (1 : Matrix n n (MvPolynomial (Option ι) ℝ)) +
        D.map C + ∑ t, (X (some t) : MvPolynomial (Option ι) ℝ) •
          (vecMulVec (c t) (c t)).map C))).Monic := by
  let M : Matrix n n (MvPolynomial ι ℝ) :=
    -(D.map C + ∑ t, (X t : MvPolynomial ι ℝ) • (vecMulVec (c t) (c t)).map C)
  have hEq : optionEquivLeft ℝ ι
      (det ((X none : MvPolynomial (Option ι) ℝ) • (1 : Matrix n n (MvPolynomial (Option ι) ℝ)) +
        D.map C + ∑ t, (X (some t) : MvPolynomial (Option ι) ℝ) •
          (vecMulVec (c t) (c t)).map C)) = M.charpoly := by
    rw [Matrix.charpoly, Matrix.charmatrix, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
    congr 1
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.one_apply, M, Matrix.neg_apply, map_add, map_sum, map_mul, map_neg, smul_eq_mul,
      AlgEquiv.coe_toAlgHom, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]
    split_ifs <;> simp [sub_eq_add_neg, add_assoc]
  rw [hEq]
  exact M.charpoly_monic

private theorem map_eval_optionEquivLeft_det_rankOne (D : Matrix n n ℝ) (c : ι → n → ℝ)
    (z : ι → ℝ) :
    (optionEquivLeft ℝ ι
      (det ((X none : MvPolynomial (Option ι) ℝ) • (1 : Matrix n n (MvPolynomial (Option ι) ℝ)) +
        D.map C + ∑ t, (X (some t) : MvPolynomial (Option ι) ℝ) •
          (vecMulVec (c t) (c t)).map C))).map (eval z) =
      (-(D + ∑ t, z t • vecMulVec (c t) (c t))).charpoly := by
  rw [map_eval_optionEquivLeft, AlgHom.map_det, Matrix.charpoly, Matrix.charmatrix]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Matrix.neg_apply, map_add, map_sum, map_mul, map_neg, smul_eq_mul,
    aeval_X, aeval_C, Option.elim_none, Option.elim_some, Algebra.algebraMap_eq_smul_one,
    Polynomial.smul_eq_C_mul, mul_one]
  split_ifs <;> simp [sub_eq_add_neg, add_assoc]

private def assignOn {κ : Type*} [DecidableEq κ] (s S : Finset κ) (z : κ ⊕ κ → ℝ) :
    κ ⊕ κ → ℝ
  | Sum.inl i => if i ∈ s then (if i ∈ S then 1 else 0) else z (Sum.inl i)
  | Sum.inr i => if i ∈ s then (if i ∈ S then 0 else 1) else z (Sum.inr i)

private theorem sum_powerset_insert_eval {κ : Type*} [DecidableEq κ]
    (Q : MvPolynomial (Option (κ ⊕ κ)) ℝ) (p : κ → ℝ) {k : κ} {s : Finset κ} (hk : k ∉ s)
    {z : κ ⊕ κ → ℝ} (hzk : z (Sum.inl k) = 0 ∧ z (Sum.inr k) = 0) :
    Polynomial.C (p k) *
      (∑ S ∈ s.powerset, Polynomial.C ((∏ i ∈ S, p i) * ∏ i ∈ s \ S, (1 - p i)) *
        (optionEquivLeft ℝ (κ ⊕ κ) Q).map (eval (assignOn s S (Function.update z (Sum.inl k) 1)))) +
    Polynomial.C (1 - p k) *
      (∑ S ∈ s.powerset, Polynomial.C ((∏ i ∈ S, p i) * ∏ i ∈ s \ S, (1 - p i)) *
        (optionEquivLeft ℝ (κ ⊕ κ) Q).map (eval (assignOn s S (Function.update z (Sum.inr k) 1)))) =
    ∑ S ∈ (insert k s).powerset, Polynomial.C ((∏ i ∈ S, p i) * ∏ i ∈ insert k s \ S, (1 - p i)) *
      (optionEquivLeft ℝ (κ ⊕ κ) Q).map (eval (assignOn (insert k s) S z)) := by
  rw [powerset_insert,
    sum_union (by
      rw [disjoint_left]; intro T hT hT'
      obtain ⟨U, _, rfl⟩ := mem_image.1 hT'
      exact hk (mem_powerset.1 hT (mem_insert_self k U))),
    sum_image (fun U hU V hV hUV ↦ by
      have hkU : k ∉ U := fun h ↦ hk (mem_powerset.1 hU h)
      have hkV : k ∉ V := fun h ↦ hk (mem_powerset.1 hV h)
      simpa [hkU, hkV] using congrArg (fun X ↦ X.erase k) hUV),
    add_comm, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun S hS ↦ ?_) (sum_congr rfl fun S hS ↦ ?_)
  · have hkS : k ∉ S := fun h ↦ hk (mem_powerset.1 hS h)
    have hsd : insert k s \ S = insert k (s \ S) := by
      ext x; simp only [mem_sdiff, mem_insert]; grind
    rw [hsd, prod_insert (by simp [hk]), ← mul_assoc, ← Polynomial.C_mul]
    refine congrArg₂ (· * ·) (congrArg Polynomial.C (by ring))
      (congrArg (fun w ↦ (optionEquivLeft ℝ (κ ⊕ κ) Q).map (eval w)) ?_)
    ext t; cases t with
    | inl i => by_cases hik : i = k <;> simp [assignOn, hik, hk, hkS, hzk.1]
    | inr i => by_cases hik : i = k <;> simp [assignOn, hik, hk, hkS]
  · have hkS : k ∉ S := fun h ↦ hk (mem_powerset.1 hS h)
    have hsd : insert k s \ insert k S = s \ S := by ext x; simp only [mem_sdiff, mem_insert]; grind
    rw [prod_insert hkS, hsd, ← mul_assoc, ← Polynomial.C_mul]
    refine congrArg₂ (· * ·) (congrArg Polynomial.C (by ring))
      (congrArg (fun w ↦ (optionEquivLeft ℝ (κ ⊕ κ) Q).map (eval w)) ?_)
    ext t; cases t with
    | inl i => by_cases hik : i = k <;> simp [assignOn, hik, hk, hkS]
    | inr i => by_cases hik : i = k <;> simp [assignOn, hik, hk, hkS, hzk.2]

private theorem exists_realStable_eval_powerset {κ : Type*} [DecidableEq κ]
    (Q : MvPolynomial (Option (κ ⊕ κ)) ℝ) (hQ_stab : Q.IsRealStable)
    (hQ_deg : ∀ t : κ ⊕ κ, Q.degreeOf (some t) ≤ 1)
    (hQ_mon : (optionEquivLeft ℝ (κ ⊕ κ) Q).Monic)
    (p : κ → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (s : Finset κ) :
    ∃ P : MvPolynomial (Option (κ ⊕ κ)) ℝ,
      P.IsRealStable ∧ (∀ t : κ ⊕ κ, P.degreeOf (some t) ≤ 1) ∧
      (optionEquivLeft ℝ (κ ⊕ κ) P).Monic ∧
      ∀ z : κ ⊕ κ → ℝ, (∀ i ∈ s, z (Sum.inl i) = 0 ∧ z (Sum.inr i) = 0) →
        (optionEquivLeft ℝ (κ ⊕ κ) P).map (eval z) =
          ∑ S ∈ s.powerset, Polynomial.C ((∏ i ∈ S, p i) * ∏ i ∈ s \ S, (1 - p i)) *
            (optionEquivLeft ℝ (κ ⊕ κ) Q).map (eval (assignOn s S z)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Q, hQ_stab, hQ_deg, hQ_mon, fun z _ ↦ ?_⟩
    simp only [powerset_empty, sum_singleton, prod_empty, sdiff_empty, mul_one, map_one, one_mul]
    refine congrArg (fun w ↦ (optionEquivLeft ℝ (κ ⊕ κ) Q).map (eval w)) ?_
    ext t; cases t <;> simp [assignOn]
  | @insert k s hk ih =>
    obtain ⟨P, hP_stab, hP_deg, hP_mon, hP_eval⟩ := ih
    let P' := P + C (p k) * pderiv (some (Sum.inl k)) P +
      C (1 - p k) * pderiv (some (Sum.inr k)) P
    refine ⟨P',
      hP_stab.add_pderiv (some (Sum.inl k)) (some (Sum.inr k)) (hp k).1 (sub_nonneg.2 (hp k).2),
      fun t ↦ degreeOf_add_pderiv_le (hP_deg t) _ _ _ _,
      monic_optionEquivLeft_add_pderiv hP_mon (Sum.inl k) (Sum.inr k) (p k) (1 - p k),
      fun z hz ↦ ?_⟩
    have hzk := hz k (mem_insert_self k s)
    have hupd (u : κ ⊕ κ) :
        (fun o : Option (κ ⊕ κ) ↦
          o.elim Polynomial.X (fun t ↦ Polynomial.C (Function.update z u 1 t))) =
        Function.update (fun o : Option (κ ⊕ κ) ↦
          o.elim Polynomial.X (fun t ↦ Polynomial.C (z t))) (some u) 1 := by
      ext o; cases o with
      | none => simp
      | some t => by_cases ht : t = u <;> simp [ht]
    have hsplit : (optionEquivLeft ℝ (κ ⊕ κ) P').map (eval z) =
        Polynomial.C (p k) *
          (optionEquivLeft ℝ (κ ⊕ κ) P).map (eval (Function.update z (Sum.inl k) 1)) +
        Polynomial.C (1 - p k) *
          (optionEquivLeft ℝ (κ ⊕ κ) P).map (eval (Function.update z (Sum.inr k) 1)) := by
      rw [map_eval_optionEquivLeft, map_eval_optionEquivLeft, map_eval_optionEquivLeft,
        hupd (Sum.inl k), hupd (Sum.inr k)]
      exact aeval_add_pderiv_of_degreeOf_le_one (by simp) (hP_deg (Sum.inl k))
        (hP_deg (Sum.inr k)) (add_sub_cancel _ _) (by simp [hzk.1]) (by simp [hzk.2])
    have hz_upd (u : κ ⊕ κ) (hu : u = Sum.inl k ∨ u = Sum.inr k) :
        ∀ i ∈ s, Function.update z u 1 (Sum.inl i) = 0 ∧ Function.update z u 1 (Sum.inr i) = 0 := by
      intro i hi; have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      rcases hu with rfl | rfl <;> simpa [hik] using hz i (mem_insert_of_mem hi)
    rw [hsplit, hP_eval _ (hz_upd _ (.inl rfl)), hP_eval _ (hz_upd _ (.inr rfl))]
    exact sum_powerset_insert_eval Q p hk hzk

/-- **Expected characteristic polynomials of independent rank-one updates are real-rooted.** For a
real symmetric matrix `D`, real vectors `a i` and `b i`, and probabilities `p i ∈ [0, 1]`, the
weighted sum
`∑ S, (∏ i ∈ S, p i) (∏ i ∈ Sᶜ, (1 - p i)) * (-(D + ∑ i ∈ S, aᵢ aᵢᵀ + ∑ i ∈ Sᶜ, bᵢ bᵢᵀ)).charpoly`
splits over `ℝ`. -/
theorem IsSymm.splits_sum_prod_charpoly [DecidableEq ι] {D : Matrix n n ℝ} (hD : D.IsSymm)
    (a b : ι → n → ℝ) (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ S : Finset ι, Polynomial.C ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)) *
      (-(D + ∑ i ∈ S, vecMulVec (a i) (a i) +
        ∑ i ∈ Sᶜ, vecMulVec (b i) (b i))).charpoly).Splits := by
  let c : ι ⊕ ι → n → ℝ := Sum.elim a b
  let Q : MvPolynomial (Option (ι ⊕ ι)) ℝ :=
    det ((X none : MvPolynomial (Option (ι ⊕ ι)) ℝ) •
        (1 : Matrix n n (MvPolynomial (Option (ι ⊕ ι)) ℝ)) +
      D.map C + ∑ t, (X (some t) : MvPolynomial (Option (ι ⊕ ι)) ℝ) •
        (vecMulVec (c t) (c t)).map C)
  obtain ⟨P, hP_stab, _, hP_mon, hP_eval⟩ :=
    exists_realStable_eval_powerset Q (hD.isRealStable_det c)
      (degreeOf_det_rankOne_le_one D c) (monic_optionEquivLeft_det_rankOne D c) p hp Finset.univ
  have hsplits := hP_stab.splits_map_eval hP_mon 0
  rw [hP_eval 0 (fun _ _ ↦ ⟨rfl, rfl⟩)] at hsplits
  convert hsplits using 1
  rw [powerset_univ]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sdiff_eq_inter_compl, univ_inter, map_eval_optionEquivLeft_det_rankOne]
  congr 3
  rw [Fintype.sum_sum_type, add_assoc]
  congr 1
  congr 1
  · simp only [c, assignOn, Sum.elim_inl, mem_univ, ↓reduceIte, ite_smul, one_smul, zero_smul,
      ← sum_filter, filter_mem_eq_inter, univ_inter]
  · simp only [c, assignOn, Sum.elim_inr, mem_univ, ↓reduceIte, ite_smul, one_smul, zero_smul]
    have hcompl : (∑ x, if x ∈ S then (0 : Matrix n n ℝ) else vecMulVec (b x) (b x)) =
        ∑ x, if x ∉ S then vecMulVec (b x) (b x) else 0 :=
      sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
    rw [hcompl, ← sum_filter, filter_notMem_eq_sdiff, sdiff_eq_inter_compl, univ_inter]

end ExpectedCharpoly

end Matrix
