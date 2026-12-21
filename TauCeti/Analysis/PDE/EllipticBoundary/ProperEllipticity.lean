/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Analysis.Polynomial.UpperRootCount
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Triple
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Topology.Algebra.MvPolynomial.DirectionalOrder

/-!
# Proper ellipticity of scalar symbols

Let `P` be a complex homogeneous polynomial of degree `k` in the variables `σ`, the principal symbol
of a scalar linear differential operator with constant coefficients written with `D = -i∂`. It is
*elliptic* when `P(ξ) ≠ 0` for every real `ξ ≠ 0`. For linearly independent real vectors `ξ` and
`ζ`, the one-variable polynomial `τ ↦ P(ξ + τζ)` then has degree `k`, with leading coefficient
`P(ζ)`, and no real root, since `ξ + τζ ≠ 0` (`TauCeti.eval_aeval_C_add_C_mul_X_ne_zero`). The
operator is *properly elliptic* when, for all such `ξ` and `ζ`, exactly half of these `k` roots lie
in the upper half-plane. The number of roots in the upper half-plane is the number of boundary
conditions an elliptic boundary problem for the operator takes, which is why it must not depend on
the pair `(ξ, ζ)`. Both half-plane counts are locally constant at each independent pair
(`TauCeti.eventually_upperRootCount_eq_and_lowerRootCount_eq_aeval_C_add_C_mul_X`).

This file proves that proper ellipticity is automatic in two cases.

* **Real coefficients** (`TauCeti.two_mul_upperRootCount_of_im_coeff_eq_zero`): the roots of
  `P(ξ + τζ)` come in conjugate pairs.
* **Dimension three and higher** (`TauCeti.two_mul_upperRootCount_of_three_le`): when `σ` has at
  least three elements, `(ξ, ζ)` and `(ξ, -ζ)` are joined by a path of linearly independent pairs,
  rotating `ζ` to `-ζ` through a third independent direction. Along it no root crosses the real
  axis, so the number of roots in the upper half-plane is constant
  (`Polynomial.upperRootCount_eq_of_isPreconnected`). Replacing `ζ` by `-ζ` replaces `τ` by `-τ`
  and exchanges the two half-planes, so each holds half of the roots.

In the plane both cases are sharp. Bitsadze's operator `∂_{\bar z}² = -(D_x + iD_y)² / 4` on
`ℂ = ℝ²` has the symbol `-(ξ₀ + iξ₁)² / 4` (`TauCeti.bitsadzeSymbol`), with complex coefficients.
It is elliptic (`TauCeti.eval_bitsadzeSymbol_ne_zero`), but for linearly independent `ξ, ζ` the
double root of `P(ξ + τζ)` lies in the upper or the lower half-plane according to the orientation
of the pair `(ξ, ζ)` (`TauCeti.upperRootCount_aeval_bitsadzeSymbol`), so it is not properly
elliptic. On the line through `(ξ, 0)` in the direction `(0, 1)`, normal to the boundary `y = 0`,
the restriction is `TauCeti.bitsadzeNormalSymbol ξ = (τ - iξ)² / 4`, with the double root `iξ`
(`TauCeti.upperRootCount_bitsadzeNormalSymbol`).

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
* A. V. Bitsadze, *On the uniqueness of solutions of the Dirichlet problem for elliptic partial
  differential equations*, Uspekhi Mat. Nauk 3 (1948), 211–212.
* J. Wloka, B. Rowley, B. Lawruk, *Boundary value problems for elliptic systems*, Cambridge
  University Press (1995), Chapter 9.
-/

public section

open Polynomial Topology

namespace TauCeti

variable {σ : Type*}

/-- **No real roots.** If the symbol `P` is elliptic and `ξ, ζ` are linearly independent, then
`τ ↦ P(ξ + τζ)` has no real root. -/
theorem eval_aeval_C_add_C_mul_X_ne_zero {P : MvPolynomial σ ℂ}
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) (τ : ℝ) :
    (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).eval (τ : ℂ) ≠ 0 := by
  rw [MvPolynomial.eval_aeval_C_add_C_mul_X]
  have hne : ξ + τ • ζ ≠ 0 := fun h ↦
    one_ne_zero (LinearIndependent.pair_iff.1 hξζ 1 τ (by rwa [one_smul])).1
  have hpt : ((fun i ↦ (ξ i : ℂ)) + (τ : ℂ) • fun i ↦ (ζ i : ℂ)) = fun i ↦ ((ξ + τ • ζ) i : ℂ) := by
    ext i
    simp
  rw [hpt]
  exact hell _ hne

/-- If the symbol `P` is elliptic and `ξ, ζ` are linearly independent, then `P(ζ) ≠ 0`: the
leading coefficient of `τ ↦ P(ξ + τζ)` is nonzero. -/
theorem eval_ne_zero_of_linearIndependent {P : MvPolynomial σ ℂ}
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    MvPolynomial.eval (fun i ↦ (ζ i : ℂ)) P ≠ 0 :=
  hell ζ (by simpa using hξζ.ne_zero 1)

open Filter Metric in
/-- For a homogeneous elliptic symbol `P`, both half-plane root counts of `τ ↦ P(ξ + τζ)` are
locally constant at every linearly independent pair `(ξ, ζ)`, even in dimension two. -/
theorem eventually_upperRootCount_eq_and_lowerRootCount_eq_aeval_C_add_C_mul_X [Finite σ]
    {k : ℕ} {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous k)
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    ∀ᶠ p in 𝓝 (ξ, ζ),
      (MvPolynomial.aeval (fun i ↦ C (p.1 i : ℂ) + C (p.2 i : ℂ) * X) P).upperRootCount =
        (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).upperRootCount ∧
      (MvPolynomial.aeval (fun i ↦ C (p.1 i : ℂ) + C (p.2 i : ℂ) * X) P).lowerRootCount =
        (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).lowerRootCount := by
  let := Fintype.ofFinite σ
  let F (p : (σ → ℝ) × (σ → ℝ)) :=
    MvPolynomial.aeval (fun i ↦ C (p.1 i : ℂ) + C (p.2 i : ℂ) * X) P
  have hpair : Continuous (fun p : (σ → ℝ) × (σ → ℝ) ↦ ![p.1, p.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hpair.tendsto (ξ, ζ)).eventually hξζ.eventually)
  have hdeg (p) (hp : p ∈ ball (ξ, ζ) r) : (F p).degree = (k : WithBot ℕ) := by
    have hne := eval_ne_zero_of_linearIndependent hell (hball hp)
    rw [degree_eq_natDegree (MvPolynomial.aeval_C_add_C_mul_X_ne_zero_of_isHomogeneous hP _ hne),
      MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP _ hne]
  have hreal (p) (hp : p ∈ ball (ξ, ζ) r) (τ : ℝ) : (F p).eval (τ : ℂ) ≠ 0 :=
    eval_aeval_C_add_C_mul_X_ne_zero hell (hball hp) τ
  filter_upwards [ball_mem_nhds (ξ, ζ) hr] with p hp
  have h₀ := mem_ball_self (x := (ξ, ζ)) hr
  have hu := upperRootCount_eq_of_isPreconnected (F := F) (n := k) isPreconnected_ball
    (fun _ _ i _ ↦ ((P.continuous_coeff_aeval_C_add_C_mul_X i).comp
      (f := fun p : (σ → ℝ) × (σ → ℝ) ↦ ((fun j ↦ (p.1 j : ℂ)), fun j ↦ (p.2 j : ℂ)))
      (by fun_prop)).continuousAt)
    (fun _ hx ↦ eventually_of_mem (isOpen_ball.mem_nhds hx) (fun y hy ↦ hdeg y hy))
    hreal hp h₀
  have heq := natDegree_eq_of_degree_eq ((hdeg p hp).trans (hdeg _ h₀).symm)
  rw [← upperRootCount_add_lowerRootCount (hreal p hp),
    ← upperRootCount_add_lowerRootCount (hreal _ h₀), hu] at heq
  exact ⟨hu, Nat.add_left_cancel heq⟩

/-- **Real coefficients.** If the elliptic symbol `P`, homogeneous of degree `k`, has real
coefficients, then for linearly independent `ξ, ζ` exactly `k / 2` roots of `τ ↦ P(ξ + τζ)` lie in
the upper half-plane; in particular `k` is even. -/
theorem two_mul_upperRootCount_of_im_coeff_eq_zero {k : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous k) (hcoeff : ∀ γ, (P.coeff γ).im = 0)
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    2 * (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).upperRootCount = k := by
  rw [two_mul_upperRootCount_of_map_conj_eq ?_ (eval_aeval_C_add_C_mul_X_ne_zero hell hξζ),
    MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP _
      (eval_ne_zero_of_linearIndependent hell hξζ)]
  -- conjugating the coefficients fixes `P` and the real points `ξ, ζ`
  have hPconj : MvPolynomial.map (starRingEnd ℂ) P = P := by
    ext γ
    rw [MvPolynomial.coeff_map]
    exact Complex.conj_eq_iff_im.2 (hcoeff γ)
  rw [MvPolynomial.map_aeval_C_add_C_mul_X, hPconj]
  simp

/-- **Dimension three and higher.** If the elliptic symbol `P`, homogeneous of degree `k`, is a
polynomial in at least three variables, then for linearly independent `ξ, ζ` exactly `k / 2` roots
of `τ ↦ P(ξ + τζ)` lie in the upper half-plane; in particular `k` is even. -/
theorem two_mul_upperRootCount_of_three_le [Fintype σ] (hd : 3 ≤ Fintype.card σ) {k : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous k)
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    2 * (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).upperRootCount = k := by
  -- a third direction `w` independent of `ξ` and `ζ`
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_lt (Submodule.lt_top_of_finrank_lt_finrank
    (s := Submodule.span ℝ (Set.range ![ξ, ζ])) <| by
      rw [finrank_span_eq_card hξζ, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega)
  have htriple : LinearIndependent ℝ ![ξ, ζ, w] := by
    convert linearIndependent_finSnoc.2 ⟨hξζ, hw⟩ using 1
    ext i
    fin_cases i <;> simp
  -- rotating `ζ` to `-ζ` in the plane of `ζ` and `w` keeps the pair independent
  set ζs : ℝ → σ → ℝ := fun s ↦ Real.cos s • ζ + Real.sin s • w with hζs
  have hind (s : ℝ) : LinearIndependent ℝ ![ξ, ζs s] :=
    htriple.pair_smul_add_smul <| by
      by_contra! h
      simpa [h.1, h.2] using Real.sin_sq_add_cos_sq s
  have hell' (s : ℝ) : MvPolynomial.eval (fun i ↦ (ζs s i : ℂ)) P ≠ 0 :=
    eval_ne_zero_of_linearIndependent hell (hind s)
  -- the number of roots in the upper half-plane is constant along the rotation
  have hconst := upperRootCount_eq_of_isPreconnected (S := Set.univ) (n := k)
    (F := fun s ↦ MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζs s i : ℂ) * X) P)
    isPreconnected_univ
    (fun _ _ i _ ↦ ((MvPolynomial.continuous_coeff_aeval_C_add_C_mul_X P i).comp
      (f := fun s ↦ ((fun j ↦ (ξ j : ℂ)), fun j ↦ (ζs s j : ℂ))) <| by
        simp only [hζs]
        fun_prop).continuousAt)
    (fun s _ ↦ Filter.Eventually.of_forall fun s ↦ by
      rw [degree_eq_natDegree (MvPolynomial.aeval_C_add_C_mul_X_ne_zero_of_isHomogeneous hP _
        (hell' s)), MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP _ (hell' s)])
    (fun s _ ↦ eval_aeval_C_add_C_mul_X_ne_zero hell (hind s))
    (Set.mem_univ 0) (Set.mem_univ Real.pi)
  -- at the ends of the rotation the polynomials are `p(τ)` and `p(-τ)`
  set p := MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P
  have hcomp : p.comp (-X) =
      MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζs Real.pi i : ℂ) * X) P := by
    rw [MvPolynomial.aeval_C_add_C_mul_X_comp_neg_X]
    simp [hζs]
  simp only [hζs, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at hconst
  rw [← hcomp, upperRootCount_comp_neg_X] at hconst
  rw [two_mul, ← MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP
    (fun i ↦ (ξ i : ℂ)) (eval_ne_zero_of_linearIndependent hell hξζ),
    ← upperRootCount_add_lowerRootCount (eval_aeval_C_add_C_mul_X_ne_zero hell hξζ)]
  exact congrArg (p.upperRootCount + ·) hconst

/-! ### Bitsadze's operator -/

/-- The principal symbol `-(ξ₀ + iξ₁)² / 4` of Bitsadze's operator
`∂_{\bar z}² = -(D_x + iD_y)² / 4` on `ℂ = ℝ²`, with `D = -i∂`. -/
noncomputable def bitsadzeSymbol : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (-1 / 4) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ 2

/-- Unfolding `TauCeti.bitsadzeSymbol`. -/
theorem bitsadzeSymbol_def : bitsadzeSymbol = MvPolynomial.C (-1 / 4) *
    (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ 2 :=
  (rfl)

/-- The value of Bitsadze's symbol at a point `ξ` of `ℂ²`. -/
@[simp]
theorem eval_bitsadzeSymbol (ξ : Fin 2 → ℂ) :
    MvPolynomial.eval ξ bitsadzeSymbol = -(ξ 0 + Complex.I * ξ 1) ^ 2 / 4 := by
  simp only [bitsadzeSymbol_def, map_mul, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  ring

/-- Bitsadze's symbol is homogeneous of degree `2`, the order of `∂_{\bar z}²`. -/
theorem isHomogeneous_bitsadzeSymbol : bitsadzeSymbol.IsHomogeneous 2 := by
  have h := ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).add
    ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).C_mul Complex.I)).pow 2
  simpa [bitsadzeSymbol_def] using (MvPolynomial.isHomogeneous_C (Fin 2) (-1 / 4 : ℂ)).mul h

/-- Bitsadze's operator is elliptic: its symbol vanishes at no real `ξ ≠ 0`. -/
theorem eval_bitsadzeSymbol_ne_zero {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) :
    MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) bitsadzeSymbol ≠ 0 := by
  rw [eval_bitsadzeSymbol]
  refine div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 fun h ↦ hξ ?_)) (by norm_num)
  have h0 : ξ 0 = 0 := by simpa using congrArg Complex.re h
  have h1 : ξ 1 = 0 := by simpa using congrArg Complex.im h
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Bitsadze's operator is not properly elliptic: the double root `τ` of `P(ξ + τζ)` lies in the
upper half-plane when the pair `(ξ, ζ)` is positively oriented and in the lower one when it is
negatively oriented. When `ξ, ζ` are linearly dependent the root is real, or there is none if
`ζ = 0`; in all cases but the first the count is `0`. -/
theorem upperRootCount_aeval_bitsadzeSymbol (ξ ζ : Fin 2 → ℝ) :
    (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) bitsadzeSymbol).upperRootCount =
      if 0 < ξ 0 * ζ 1 - ξ 1 * ζ 0 then 2 else 0 := by
  set a : ℂ := ξ 0 + Complex.I * ξ 1
  set b : ℂ := ζ 0 + Complex.I * ζ 1
  have hP : MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) bitsadzeSymbol =
      C (-1 / 4) * (C a + C b * X) ^ 2 := by
    simp only [bitsadzeSymbol_def, map_mul, map_pow, map_add, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      a, b]
    ring
  rw [hP]
  by_cases hb : b = 0
  · have h0 : ζ 0 = 0 := by simpa [b] using congrArg Complex.re hb
    have h1 : ζ 1 = 0 := by simpa [b] using congrArg Complex.im hb
    rw [hb, map_zero, zero_mul, add_zero, ← C_pow, ← C_mul, upperRootCount_C]
    simp [h0, h1]
  · have hlin : C a + C b * X = C b * (X - C (-a / b)) := by
      have hba : b * (-a / b) = -a := by field_simp
      rw [mul_sub, ← C_mul, hba, C_neg]
      ring
    have hnorm : 0 < Complex.normSq b := Complex.normSq_pos.2 hb
    have him : (-a / b).im = (ξ 0 * ζ 1 - ξ 1 * ζ 0) / Complex.normSq b := by
      simp only [Complex.div_im, Complex.neg_im, Complex.neg_re, Complex.add_im, Complex.add_re,
        Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, a, b]
      ring
    rw [hlin, mul_pow, ← mul_assoc, ← C_pow, ← C_mul,
      upperRootCount_C_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)), upperRootCount_pow,
      upperRootCount_X_sub_C]
    simp only [him, div_pos_iff_of_pos_right hnorm]
    split_ifs <;> rfl

/-- Bitsadze's symbol on the line normal to the boundary `y = 0`: the polynomial `(τ - iξ)² / 4`
in `τ`, for the tangential frequency `ξ`. It is the restriction of `TauCeti.bitsadzeSymbol` to the
line through `(ξ, 0)` in the direction `(0, 1)`
(`TauCeti.aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol`). -/
noncomputable def bitsadzeNormalSymbol (ξ : ℝ) : ℂ[X] :=
  C (1 / 4 : ℂ) * (X - C (Complex.I * ξ)) ^ 2

/-- Unfolding `TauCeti.bitsadzeNormalSymbol`. -/
theorem bitsadzeNormalSymbol_def (ξ : ℝ) :
    bitsadzeNormalSymbol ξ = C (1 / 4 : ℂ) * (X - C (Complex.I * ξ)) ^ 2 :=
  (rfl)

/-- The value of Bitsadze's normal symbol at `z` is `(z - iξ)² / 4`. -/
@[simp]
theorem eval_bitsadzeNormalSymbol (ξ : ℝ) (z : ℂ) :
    (bitsadzeNormalSymbol ξ).eval z = (z - Complex.I * ξ) ^ 2 / 4 := by
  simp [bitsadzeNormalSymbol_def, div_eq_inv_mul]

/-- Restricting Bitsadze's symbol to the line through `(ξ, 0)` in the direction `(0, 1)` gives
`(τ - iξ)² / 4 = -(ξ + iτ)² / 4`. -/
theorem aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol (ξ : ℝ) :
    MvPolynomial.aeval (fun i ↦ C ((![ξ, 0] : Fin 2 → ℝ) i : ℂ) +
      C ((![0, 1] : Fin 2 → ℝ) i : ℂ) * X) bitsadzeSymbol = bitsadzeNormalSymbol ξ := by
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq, C_neg, C_1]
  simp only [bitsadzeSymbol_def, bitsadzeNormalSymbol_def, map_mul, map_pow, map_add,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
    C_0, C_1, zero_mul, add_zero, one_mul, neg_div, C_neg]
  linear_combination (-C (1 / 4 : ℂ) * (C (ξ : ℂ) ^ 2 + X ^ 2)) * hI

/-- Bitsadze's normal symbol vanishes at no real `τ` unless `ξ = τ = 0`. -/
theorem eval_bitsadzeNormalSymbol_ne_zero {ξ τ : ℝ} (h : ξ ≠ 0 ∨ τ ≠ 0) :
    (bitsadzeNormalSymbol ξ).eval (τ : ℂ) ≠ 0 := by
  rw [← aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol, MvPolynomial.eval_aeval_C_add_C_mul_X]
  have hpt : ((fun i ↦ ((![ξ, 0] : Fin 2 → ℝ) i : ℂ)) +
      (τ : ℂ) • fun i ↦ ((![0, 1] : Fin 2 → ℝ) i : ℂ)) = fun i ↦ ((![ξ, τ] : Fin 2 → ℝ) i : ℂ) := by
    ext i
    fin_cases i <;> simp
  rw [hpt]
  refine eval_bitsadzeSymbol_ne_zero fun hz ↦ ?_
  rcases h with h | h
  · exact h (by simpa using congrFun hz 0)
  · exact h (by simpa using congrFun hz 1)

/-- The double root `iξ` of Bitsadze's normal symbol lies in the upper half-plane for `ξ > 0` and
in the lower one for `ξ < 0`, so the number of roots in the upper half-plane is `2` or `0`. -/
theorem upperRootCount_bitsadzeNormalSymbol (ξ : ℝ) :
    (bitsadzeNormalSymbol ξ).upperRootCount = if 0 < ξ then 2 else 0 := by
  rw [← aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol, upperRootCount_aeval_bitsadzeSymbol]
  simp

end TauCeti
