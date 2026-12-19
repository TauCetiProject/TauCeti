/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Zonal.Harmonic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.Laplacian.Zonal
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.Matrix.SpecialOrthogonal
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.Polynomial.CyclicInvariants.SemiInvariant

/-!
# Uniqueness of the zonal harmonic

For `n ≥ 3` and a unit vector `η` of `ℝⁿ`, the harmonic homogeneous polynomials of degree `l`
that are invariant under the stabilizer `K_η` of `η` in `SO(n)` form the line spanned by the zonal
harmonic `Z_{l,η}` (`TauCeti.zonalHarmonic`): such a polynomial `p` equals `p(η) Z_{l,η}`
(`TauCeti.eq_smul_zonalHarmonic`). This is the class-one property of the representation of
`SO(n)` on the spherical harmonics of degree `l`, the identification behind the addition theorem
and the zonal spherical functions of `(SO(n), SO(n - 1))`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §10.2.1, Lemma,
p. 173, and §9.2.6, pp. 35–36; Dieudonné, *Special Functions and Linear Representations of Lie
Groups*, §7, p. 23; Wawrzyńczyk, *Group Representations and Special Functions*, Theorem 9.2.4,
pp. 326–327, and (9.2.10)–(9.2.11), p. 330).

For `n = 2` the stabilizer of `η` is trivial and the statement fails: every element of the
two-dimensional space `H_l(ℝ²)`, `l ≥ 1`, is invariant.

## Main results

* `TauCeti.eq_smul_zonalHarmonic`: for `n ≥ 3` and a unit vector `η`, a `K_η`-invariant harmonic
  homogeneous polynomial `p` of degree `l` is `p(η) Z_{l,η}`.

## Implementation notes

Fix a unit vector `ζ` orthogonal to `η`. For `n ≥ 3`, `K_η` is transitive on each set
`{x : ⟪η, x⟫ = a, |x| = r}` (`TauCeti.exists_mem_stabilizer_smul_eq`), so an invariant `p`
is determined by its values on the half-plane spanned by `η` and `ζ`. Its restriction
`G(u) = p(ζ + u η)` has degree at most `l` and, since `ζ + u η` and `-(ζ - u η)` lie in one
`K_η`-orbit, only coefficients `g_j` with `j ≡ l (mod 2)`. Off the axis `ℝ η` homogeneity
then gives `p(x) = |x|ˡ P(⟪η, x⟫ / |x|)` with the polynomial
`P(t) = ∑_{j ≡ l (2)} g_j tʲ (1 - t²)^{(l - j)/2}`. Because `p` is harmonic, the Laplacian
of `|x|ˡ P(⟪η, x⟫ / |x|)` (`TauCeti.laplacian_norm_rpow_mul_comp_inner_div_norm`) vanishes, so
`P` satisfies the differential equation of `ω_{n,l}` on `(-1, 1)`, hence identically, and is
`P(1) ω_{n,l}` (`TauCeti.eq_C_mul_zonalPolynomial_of_ode`). So `p = P(1) Z_{l,η}` off the axis,
and multiplying by `|x|² - ⟪η, x⟫²`, which vanishes exactly on the axis, gives the identity of
polynomials.
-/

public section

open Polynomial

open scoped InnerProductSpace Topology

namespace TauCeti

variable {n l : ℕ} {η ζ : EuclideanSpace ℝ (Fin n)} {p : MvPolynomial (Fin n) ℝ}

/-- A `K_η`-invariant polynomial takes the same value at two points with the same inner
product with `η` and the same norm, for `n ≥ 3`. -/
private theorem eval_eq_of_inner_eq_of_norm_eq (hn : 3 ≤ n)
    (hinv : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun i ↦ (k • x) i) p = MvPolynomial.eval (fun i ↦ x i) p)
    {x y : EuclideanSpace ℝ (Fin n)} (hinner : ⟪η, x⟫_ℝ = ⟪η, y⟫_ℝ) (hnorm : ‖x‖ = ‖y‖) :
    MvPolynomial.eval (fun i ↦ x i) p = MvPolynomial.eval (fun i ↦ y i) p := by
  obtain ⟨k, hk, rfl⟩ := exists_mem_stabilizer_smul_eq (by simpa using hn) hinner hnorm
  exact (hinv k hk x).symm

/-- The restriction `u ↦ p(ζ + u η)` of `p` to the line through `ζ` in the direction `η`. -/
private noncomputable def lineRestriction (p : MvPolynomial (Fin n) ℝ)
    (η ζ : EuclideanSpace ℝ (Fin n)) : ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ C (ζ i) + C (η i) * X) p

/-- The line restriction evaluates `p` at `ζ + u η`. -/
private theorem eval_lineRestriction (p : MvPolynomial (Fin n) ℝ)
    (η ζ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    (lineRestriction p η ζ).eval u = MvPolynomial.eval (fun i ↦ (ζ + u • η) i) p := by
  rw [lineRestriction, MvPolynomial.eval_aeval_C_add_C_mul_X]
  rw [WithLp.ofLp_add, WithLp.ofLp_smul]

/-- The **axial profile** `∑_{j ≡ l (2)} g_j tʲ (1 - t²)^{(l - j)/2}` of `p`, where `g_j` are
the coefficients of the restriction of `p` to the line `ζ + u η`. -/
private noncomputable def axialProfile (p : MvPolynomial (Fin n) ℝ)
    (η ζ : EuclideanSpace ℝ (Fin n)) (l : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (l + 1), if Even (l - j) then
    C ((lineRestriction p η ζ).coeff j) * X ^ j * (1 - X ^ 2) ^ ((l - j) / 2) else 0

/-- For `p` invariant and homogeneous of degree `l`, the restriction of `p` to the line `ζ + u η`
with `ζ ⊥ η` has only coefficients of the parity of `l`: `ζ + u η` and `-(ζ - u η)` lie in one
`K_η`-orbit. -/
private theorem coeff_lineRestriction_eq_zero_of_not_even (hn : 3 ≤ n) (hηζ : ⟪η, ζ⟫_ℝ = 0)
    (hp : p.IsHomogeneous l)
    (hinv : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun i ↦ (k • x) i) p = MvPolynomial.eval (fun i ↦ x i) p)
    {j : ℕ} (hj : ¬Even (l - j)) : (lineRestriction p η ζ).coeff j = 0 := by
  have hcomp : (lineRestriction p η ζ).comp (C (-1) * X) =
      C ((-1 : ℝ) ^ l) * lineRestriction p η ζ := Polynomial.funext fun u ↦ by
    rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C, eval_lineRestriction,
      eval_lineRestriction]
    have hsmul : (fun i ↦ (ζ + (-1 * u) • η) i) =
        (-1 : ℝ) • fun i ↦ (-(ζ + (-1 * u) • η)) i := by
      ext i
      simp
    rw [hsmul, hp.eval_smul, eval_eq_of_inner_eq_of_norm_eq hn hinv (y := ζ + u • η)]
    · simp [inner_add_right, inner_neg_right, inner_smul_right, hηζ]
    · rw [norm_neg, neg_one_mul, neg_smul, ← sub_eq_add_neg]
      exact norm_sub_eq_norm_add (by rw [inner_smul_left, hηζ, mul_zero])
  apply ((lineRestriction p η ζ).comp_C_mul_X_eq_C_pow_mul_iff (by decide : 0 < 2)
    (IsPrimitiveRoot.neg_one 0 (by decide))).mp hcomp j
  intro hmod
  apply hj
  rw [Nat.even_iff]
  omega

/-- For unit vectors `η ⊥ ζ` and `x` off the axis `ℝ η`, the point `b (ζ + (a / b) η)` with
`a = ⟪η, x⟫` and `b = √(|x|² - a²)` has the inner product with `η` and the norm of `x`. -/
private theorem inner_eq_and_norm_eq_smul_add (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hηζ : ⟪η, ζ⟫_ℝ = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : ⟪η, x⟫_ℝ ^ 2 < ‖x‖ ^ 2) :
    ⟪η, x⟫_ℝ = ⟪η, √(‖x‖ ^ 2 - ⟪η, x⟫_ℝ ^ 2) •
        (ζ + (⟪η, x⟫_ℝ / √(‖x‖ ^ 2 - ⟪η, x⟫_ℝ ^ 2)) • η)⟫_ℝ ∧
      ‖x‖ = ‖√(‖x‖ ^ 2 - ⟪η, x⟫_ℝ ^ 2) •
        (ζ + (⟪η, x⟫_ℝ / √(‖x‖ ^ 2 - ⟪η, x⟫_ℝ ^ 2)) • η)‖ := by
  set a := ⟪η, x⟫_ℝ
  set b := √(‖x‖ ^ 2 - a ^ 2)
  have hb2 : b ^ 2 = ‖x‖ ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hb : b ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hζη : ⟪ζ, η⟫_ℝ = 0 := by rw [real_inner_comm, hηζ]
  constructor
  · rw [inner_smul_right, inner_add_right, inner_smul_right, hηζ, real_inner_self_eq_norm_sq, hη]
    field_simp
    ring
  · have h2 : ‖ζ + (a / b) • η‖ ^ 2 = 1 + (a / b) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, hζη, mul_zero, mul_zero, add_zero, norm_smul, hζ,
        hη, Real.norm_eq_abs, mul_one, sq_abs, one_pow]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_smul, mul_pow, h2, Real.norm_eq_abs, sq_abs]
    field_simp
    linarith

/-- Off the axis `ℝ η`, a `K_η`-invariant homogeneous polynomial of degree `l` is
`|x|ˡ P(⟪η, x⟫ / |x|)` for its axial profile `P`. -/
private theorem eval_eq_norm_pow_mul_axialProfile (hn : 3 ≤ n) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hηζ : ⟪η, ζ⟫_ℝ = 0) (hp : p.IsHomogeneous l)
    (hinv : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun i ↦ (k • x) i) p = MvPolynomial.eval (fun i ↦ x i) p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ⟪η, x⟫_ℝ ^ 2 < ‖x‖ ^ 2) :
    MvPolynomial.eval (fun i ↦ x i) p =
      ‖x‖ ^ l * (axialProfile p η ζ l).eval (⟪η, x⟫_ℝ / ‖x‖) := by
  obtain ⟨hinner, hnorm⟩ := inner_eq_and_norm_eq_smul_add hη hζ hηζ hx
  set a := ⟪η, x⟫_ℝ
  set r := ‖x‖
  set b := √(r ^ 2 - a ^ 2)
  have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hb : b ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hr : r ≠ 0 := fun h ↦ by nlinarith [sq_nonneg a]
  have hdeg : (lineRestriction p η ζ).natDegree < l + 1 :=
    Nat.lt_succ_of_le (MvPolynomial.natDegree_aeval_C_add_C_mul_X_le_of_isHomogeneous hp _ _)
  -- move `x` to `b (ζ + (a / b) η)` and expand `p` there by homogeneity
  have hsmul : (fun i ↦ (b • (ζ + (a / b) • η)) i) = b • fun i ↦ (ζ + (a / b) • η) i := by
    ext i
    simp [mul_add]
  rw [eval_eq_of_inner_eq_of_norm_eq hn hinv hinner hnorm, hsmul, hp.eval_smul,
    ← eval_lineRestriction, eval_eq_sum_range' hdeg, axialProfile, eval_finsetSum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hj' : Even (l - j)
  · obtain ⟨m, hm⟩ := hj'
    have hjl : j ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hl : l = j + 2 * m := by omega
    have hm' : (l - j) / 2 = m := by omega
    rw [ite_eq_left ⟨m, hm⟩, hm', eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_pow,
      eval_sub, eval_one, eval_pow, eval_X, hl, pow_add, pow_add, pow_mul, pow_mul, hb2]
    have h1 : 1 - (a / r) ^ 2 = (r ^ 2 - a ^ 2) / r ^ 2 := by field_simp
    rw [h1, div_pow, div_pow, div_pow]
    field_simp
  · rw [ite_eq_right hj', coeff_lineRestriction_eq_zero_of_not_even hn hηζ hp hinv hj', zero_mul,
      mul_zero, eval_zero, mul_zero]

/-- The axial profile of a `K_η`-invariant harmonic polynomial of degree `l` satisfies the
differential equation of `ω_{n,l}`, for `n ≥ 3`. -/
private theorem axialProfile_ode (hn : 3 ≤ n) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hηζ : ⟪η, ζ⟫_ℝ = 0) (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ l)
    (hinv : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun i ↦ (k • x) i) p = MvPolynomial.eval (fun i ↦ x i) p) :
    (1 - X ^ 2) * derivative (derivative (axialProfile p η ζ l)) -
        C ((n : ℝ) - 1) * X * derivative (axialProfile p η ζ l) +
      C ((l : ℝ) * ((l : ℝ) + n - 2)) * axialProfile p η ζ l = 0 := by
  set P := axialProfile p η ζ l
  obtain ⟨hhom, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.1 hp
  -- the equation holds at every `t ∈ (-1, 1)`: `t` is `⟪η, x⟫` for a unit vector `x` off the
  -- axis, near which `p` is `|y|ˡ P(⟪η, y⟫ / |y|)` and has vanishing Laplacian
  refine Polynomial.eq_of_infinite_eval_eq _ 0
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht ↦ ?_)
  set x : EuclideanSpace ℝ (Fin n) := √(1 - t ^ 2) • ζ + t • η
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have hxη : ⟪η, x⟫_ℝ = t := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hηζ, real_inner_self_eq_norm_sq, hη]
    ring
  have hxn : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, real_inner_comm, hηζ, norm_smul,
      norm_smul, hζ, hη, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      Real.sq_sqrt (by linarith)]
    simp
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxn
  have hU : IsOpen {y : EuclideanSpace ℝ (Fin n) | ⟪η, y⟫_ℝ ^ 2 < ‖y‖ ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hxU : x ∈ {y : EuclideanSpace ℝ (Fin n) | ⟪η, y⟫_ℝ ^ 2 < ‖y‖ ^ 2} := by
    simp only [Set.mem_ofPred_eq, hxη, hxn, one_pow, ht2]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) =ᶠ[𝓝 x]
      fun y ↦ ‖y‖ ^ (l : ℝ) * P.eval (⟪η, y⟫_ℝ / ‖y‖) :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ by
      dsimp only
      rw [Real.rpow_natCast]
      exact eval_eq_norm_pow_mul_axialProfile hn hη hζ hηζ hhom hinv hy
  have h0 : Laplacian.laplacian
      (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) p) x = 0 := by
    have h := congrFun (MvPolynomial.laplacian_eval_euclidean p) x
    rw [hlap, map_zero] at h
    exact h
  have hd : ContDiffAt ℝ 2 (fun s : ℝ ↦ P.eval s) (⟪η, x⟫_ℝ / ‖x‖) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using (P.contDiff_aeval (𝕜 := ℝ) 2).contDiffAt
  have hderiv : deriv (fun s : ℝ ↦ P.eval s) = fun s ↦ P.derivative.eval s :=
    funext fun s ↦ P.deriv
  rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds,
    laplacian_norm_rpow_mul_comp_inner_div_norm hη hx0 (l : ℝ) hd, hxη, hxn, div_one,
    Real.one_rpow, one_mul, hderiv, finrank_euclideanSpace_fin] at h0
  simp only [Polynomial.deriv] at h0
  simp only [Set.mem_ofPred_eq, eval_zero, eval_add, eval_sub, eval_mul, eval_pow, eval_one,
    eval_X, eval_C]
  linear_combination h0

/-- A polynomial that agrees with `c Z_{l,η}` off the axis `ℝ η` is `c Z_{l,η}`, for a unit
vector `η` and `n ≥ 2`: the product with `|x|² - ⟪η, x⟫²`, which vanishes exactly on the axis,
is zero. -/
private theorem eq_smul_zonalHarmonic_of_eval_eq (hn : 2 ≤ n) (hη : ‖η‖ = 1) {c : ℝ}
    (hoff : ∀ x : EuclideanSpace ℝ (Fin n), ⟪η, x⟫_ℝ ^ 2 < ‖x‖ ^ 2 →
      MvPolynomial.eval (fun i ↦ x i) p =
        c * MvPolynomial.eval (fun i ↦ x i) (zonalHarmonic n l η)) :
    p = c • zonalHarmonic n l η := by
  obtain ⟨ζ, hζ, hηζ⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)) η
  have hD : (p - c • zonalHarmonic n l η) *
      (MvPolynomial.normSq (Fin n) ℝ - linearForm η ^ 2) = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : EuclideanSpace ℝ (Fin n), (fun i ↦ y i) = x :=
      ⟨WithLp.toLp 2 x, WithLp.ofLp_toLp 2 x⟩
    simp only [map_mul, map_sub, map_pow, MvPolynomial.smul_eval, MvPolynomial.eval_normSq,
      eval_linearForm, map_zero, ← EuclideanSpace.real_norm_sq_eq]
    by_cases hy : ⟪η, y⟫_ℝ ^ 2 < ‖y‖ ^ 2
    · rw [hoff y hy, sub_self, zero_mul]
    · -- on the axis, Cauchy–Schwarz is an equality
      have hcs : |⟪η, y⟫_ℝ| ≤ ‖y‖ := by simpa [hη] using abs_real_inner_le_norm η y
      have hle : ⟪η, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [show ‖y‖ ^ 2 = ⟪η, y⟫_ℝ ^ 2 by linarith [not_lt.1 hy], sub_self, mul_zero]
  refine sub_eq_zero.1 ((mul_eq_zero.1 hD).resolve_right fun h ↦ ?_)
  have h1 := congrArg (MvPolynomial.eval fun i ↦ ζ i) h
  simp only [map_sub, map_pow, MvPolynomial.eval_normSq, eval_linearForm, map_zero, hηζ,
    ← EuclideanSpace.real_norm_sq_eq, hζ] at h1
  norm_num at h1

/-- **Uniqueness of the zonal harmonic.** For `n ≥ 3` and a unit vector `η`, a harmonic
homogeneous polynomial `p` of degree `l` invariant under the rotations fixing `η` is the multiple
`p(η) Z_{l,η}` of the zonal harmonic. -/
theorem eq_smul_zonalHarmonic (hn : 3 ≤ n) (hη : ‖η‖ = 1)
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ l)
    (hinv : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun i ↦ (k • x) i) p = MvPolynomial.eval (fun i ↦ x i) p) :
    p = MvPolynomial.eval (fun i ↦ η i) p • zonalHarmonic n l η := by
  obtain ⟨ζ, hζ, hηζ⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)) η
  -- the axial profile is `c ω_{n,l}`, so `p = c Z_{l,η}` off the axis, hence everywhere
  have hPω (t : ℝ) : (axialProfile p η ζ l).eval t =
      (axialProfile p η ζ l).eval 1 * (zonalPolynomial n l).eval t := by
    conv_lhs => rw [eq_C_mul_zonalPolynomial_of_ode (by omega)
      (axialProfile_ode hn hη hζ hηζ hp hinv)]
    rw [eval_mul, eval_C]
  have hpZ : p = (axialProfile p η ζ l).eval 1 • zonalHarmonic n l η := by
    refine eq_smul_zonalHarmonic_of_eval_eq (by omega) hη fun x hx ↦ ?_
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    rw [eval_eq_norm_pow_mul_axialProfile hn hη hζ hηζ
      (MvPolynomial.mem_harmonicSubmodule_iff.1 hp).1 hinv hx, hPω,
      eval_zonalHarmonic_of_ne_zero (by omega) l η hx0]
    ring
  -- the constant is the value at `η`, where `Z_{l,η}` is `1`
  have hc : MvPolynomial.eval (fun i ↦ η i) p = (axialProfile p η ζ l).eval 1 := by
    conv_lhs => rw [hpZ]
    rw [MvPolynomial.smul_eval, eval_zonalHarmonic_self (by omega) l hη, mul_one]
  rw [hc]
  exact hpZ

end TauCeti
