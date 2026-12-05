/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The Christoffel–Darboux identity for the Dirac system

For a potential `q` integrable on `[0, t]` (or `[t, 0]`) and two spectral parameters `λ, z ∈ ℂ`,
the fundamental matrix `M = M_q` of the Dirac system `Ω X' = z X - Q_q X`
(`TauCeti.diracFundamentalMatrix`) satisfies the Christoffel–Darboux identity
`M(t, λ)* Ω M(t, z) - Ω = (z - conj λ) ∫₀ᵗ M(s, λ)* M(s, z) ds`
(`TauCeti.diracFundamentalMatrix_christoffelDarboux`). It is stated for the operators on
`EuclideanSpace ℂ (Fin 2)` (`Matrix.toEuclideanCLM`), where `*` is the adjoint. On the real axis
the right side vanishes, so the matrix `M(t, x)` is `Ω`-unitary
(`TauCeti.conjTranspose_diracFundamentalMatrix_mul_mul_ofReal`).

Entrywise (`TauCeti.diracFundamentalMatrix_christoffelDarboux_apply`), the diagonal entries give
the kernel identity of each column `(X₀, X₁)` of `M`, namely of the Neumann solution `Θ = (A, C)`
and of the Dirichlet solution `Φ = (B, D)`:
`X₀(t, z) conj X₁(t, w) - X₁(t, z) conj X₀(t, w) = (conj w - z) ∫₀ᵗ X(s, w)* X(s, z) ds`
(`TauCeti.diracFundamentalMatrix_mul_conj_sub_mul_conj`). At `w = z` this reads
`Im (conj X₀(t, z) X₁(t, z)) = Im z ∫₀ᵗ |X(s, z)|² ds`
(`TauCeti.im_conj_mul_diracFundamentalMatrix`), the identity behind the Hermite–Biehler property
of `A - iC` and `B - iD`. For `t > 0` and `Im z > 0` it is positive
(`TauCeti.im_conj_mul_diracFundamentalMatrix_pos`), so `A(t, z)` and `C(t, z)` do not vanish
(`TauCeti.diracFundamentalMatrix_zero_zero_ne_zero`,
`TauCeti.diracFundamentalMatrix_one_zero_ne_zero`). More generally, every solution
`Y(s) = M(s, z) y` satisfies
`Im (conj Y₀(t) Y₁(t)) - Im (conj y₀ y₁) = Im z ∫₀ᵗ |Y(s)|² ds`
(`TauCeti.im_conj_mul_diracFundamentalMatrix_mulVec`), the identity behind the Weyl discs.

The proof differentiates `G(s) = M(s, λ)* Ω M(s, z)`. Writing `P_w(s) = -Ω(w - Q_q(s))` for the
coefficient, at almost every `s` the derivative is `M(s, λ)* (P_λ(s)* Ω + Ω P_z(s)) M(s, z)`, and
`P_λ* Ω + Ω P_z = z - conj λ` because `Ω* = -Ω` and `Q_q(s)` is Hermitian
(`TauCeti.conjTranspose_diracCoeff_mul_add_mul_diracCoeff`). The curve `G` is absolutely
continuous (`AbsolutelyContinuousOnInterval.star` and `AbsolutelyContinuousOnInterval.mul'`), so
the fundamental theorem of calculus for absolutely continuous curves gives the identity, with
`G(0) = Ω`.

## References

* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §1, identity (12).
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open MeasureTheory Set Matrix ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ}

/-- **The Christoffel–Darboux identity.** If `q` is integrable on `[0, t]` (or `[t, 0]`), then for
all `λ, z ∈ ℂ`, as operators on `EuclideanSpace ℂ (Fin 2)`,
`M(t, λ)* Ω M(t, z) - Ω = (z - conj λ) ∫₀ᵗ M(s, λ)* M(s, z) ds`, with `Ω = [[0, 1], [-1, 0]]`. -/
theorem diracFundamentalMatrix_christoffelDarboux (hq : IntegrableOn q (uIcc 0 t)) (lam z : ℂ) :
    star (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q t lam)) *
        toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; -1, 0] *
          toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q t z) -
        toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; -1, 0] =
      (z - conj lam) • ∫ s in (0 : ℝ)..t,
        star (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q s lam)) *
          toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q s z) := by
  set J := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(0 : ℂ), 1; -1, 0]
  let P : ℂ → ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun w s ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff q w s)
  let N : ℂ → ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun w r ↦ propagator (P w) r 0
  have hN (w : ℂ) (r : ℝ) :
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q r w) = N w r :=
    toEuclideanCLM_diracFundamentalMatrix q r w
  simp only [hN]
  have hP (w : ℂ) : IntegrableOn (P w) (uIcc 0 t) := integrableOn_toEuclideanCLM_diracCoeff hq w
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hd (w : ℂ) : ∀ᵐ r, r ∈ Ioo (0 ⊓ t) (0 ⊔ t) → HasDerivAt (N w) (P w r ∘L N w r) r :=
    ae_hasDerivAt_propagator_left (hP w) h0
  have hN0 (w : ℂ) : N w 0 = 1 := propagator_self _ _
  -- The curve `G(s) = M(s, λ)* Ω M(s, z)` is absolutely continuous.
  have hG : AbsolutelyContinuousOnInterval (fun r ↦ star (N lam r) * J * N z r) 0 t :=
    (((absolutelyContinuousOnInterval_propagator_left (hP lam) h0).star.fun_mul'
      (contDiffOn_const.absolutelyContinuousOnInterval)).fun_mul'
      (absolutelyContinuousOnInterval_propagator_left (hP z) h0)).mono
      (uIcc_of_le inf_le_sup).ge
  clear_value N
  -- Its derivative is `(z - conj λ) M(s, λ)* M(s, z)` almost everywhere.
  have hkey (r : ℝ) : star (P lam r) * J + J * P z r = (z - conj lam) • 1 := by
    simp only [P, J, ← map_star, ← map_mul, ← map_add, star_eq_conjTranspose,
      conjTranspose_diracCoeff_mul_add_mul_diracCoeff, map_smul, map_one]
  have hder : ∀ᵐ r, r ∈ uIoc 0 t → HasDerivAt (fun r ↦ star (N lam r) * J * N z r)
      ((z - conj lam) • (star (N lam r) * N z r)) r := by
    filter_upwards [hd lam, hd z, Measure.ae_ne volume 0, Measure.ae_ne volume t]
      with r hl hz hr0 hrt hr
    have hr' : r ∈ Ioo (0 ⊓ t) (0 ⊔ t) :=
      ⟨hr.1, hr.2.lt_of_ne <| by rcases max_choice 0 t with h | h <;> rw [h] <;> assumption⟩
    refine (((hl hr').star.mul_const J).mul (hz hr')).congr_deriv ?_
    simp only [← ContinuousLinearMap.mul_def, star_mul]
    calc star (N lam r) * star (P lam r) * J * N z r + star (N lam r) * J * (P z r * N z r)
        = star (N lam r) * (star (P lam r) * J + J * P z r) * N z r := by noncomm_ring
      _ = (z - conj lam) • (star (N lam r) * N z r) := by
        rw [hkey]
        ext1 v
        simp
  have h := hG.integral_eq_sub_of_ae_hasDerivAt hder
  rw [intervalIntegral.integral_smul] at h
  rw [h, hN0, hN0, star_one, one_mul, mul_one]

/-- On the real axis the fundamental matrix is `Ω`-unitary: for `x : ℝ`,
`M(t, x)ᴴ Ω M(t, x) = Ω`. -/
theorem conjTranspose_diracFundamentalMatrix_mul_mul_ofReal (hq : IntegrableOn q (uIcc 0 t))
    (x : ℝ) :
    (diracFundamentalMatrix q t x)ᴴ * !![0, 1; -1, 0] * diracFundamentalMatrix q t x =
      !![0, 1; -1, 0] := by
  apply EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  have h := diracFundamentalMatrix_christoffelDarboux hq x x
  -- `zero_smul` does not unify with this `ℂ`-action on the operators of
  -- `EuclideanSpace ℂ (Fin 2)`, even by `rw` or as a term, so `0 • X = 0` is checked pointwise.
  have h0 (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) : (0 : ℂ) • X = 0 := by
    ext1 v
    simp
  rw [Complex.conj_ofReal, sub_self, h0] at h
  rw [map_mul, map_mul, ← star_eq_conjTranspose, map_star]
  exact sub_eq_zero.1 h

/-- **The Christoffel–Darboux identity, entrywise.** If `q` is integrable on `[0, t]` (or
`[t, 0]`), then for all `λ, z ∈ ℂ` and indices `i, j`,
`(M(t, λ)ᴴ Ω M(t, z))ᵢⱼ - Ωᵢⱼ = (z - conj λ) ∫₀ᵗ (M(s, λ)ᴴ M(s, z))ᵢⱼ ds`, with
`Ω = [[0, 1], [-1, 0]]`. -/
theorem diracFundamentalMatrix_christoffelDarboux_apply (hq : IntegrableOn q (uIcc 0 t))
    (lam z : ℂ) (i j : Fin 2) :
    ((diracFundamentalMatrix q t lam)ᴴ * !![0, 1; -1, 0] * diracFundamentalMatrix q t z :
          Matrix (Fin 2) (Fin 2) ℂ) i j - !![(0 : ℂ), 1; -1, 0] i j =
      (z - conj lam) * ∫ s in (0 : ℝ)..t,
        ((diracFundamentalMatrix q s lam)ᴴ * diracFundamentalMatrix q s z) i j := by
  have hc (w : ℂ) : ContinuousOn
      (fun s ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q s w)) (uIcc 0 t) := by
    simp only [toEuclideanCLM_diracFundamentalMatrix]
    exact continuousOn_propagator_left (integrableOn_toEuclideanCLM_diracCoeff hq w) left_mem_uIcc
  -- The integrand of the operator identity is continuous, so the entry functional
  -- `X ↦ (X eⱼ)ᵢ` commutes with the integral.
  have hFc : ContinuousOn (fun s ↦
      star (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q s lam)) *
        toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix q s z)) (uIcc 0 t) :=
    ((star_isometry (E := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).continuous
      |>.comp_continuousOn (hc lam)).mul (hc z)
  have h := congrArg (euclideanEntryCLM ℂ i j) (diracFundamentalMatrix_christoffelDarboux hq lam z)
  rw [map_sub, map_smul, ← (euclideanEntryCLM ℂ i j).intervalIntegral_comp_comm
    hFc.intervalIntegrable] at h
  have hs (X : Matrix (Fin 2) (Fin 2) ℂ) :
      star (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X) = toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Xᴴ := by
    rw [← star_eq_conjTranspose, map_star]
  simp only [hs, ← map_mul, euclideanEntryCLM_toEuclideanCLM] at h
  simpa using h

/-- **The kernel identity of a column.** If `q` is integrable on `[0, t]` (or `[t, 0]`), the `j`-th
column `X = (X₀, X₁)` of the fundamental matrix (the Neumann solution `Θ = (A, C)` for `j = 0`,
the Dirichlet solution `Φ = (B, D)` for `j = 1`) satisfies, for all `w, z ∈ ℂ`,
`X₀(t, z) conj X₁(t, w) - X₁(t, z) conj X₀(t, w) = (conj w - z) ∫₀ᵗ X(s, w)* X(s, z) ds`. -/
theorem diracFundamentalMatrix_mul_conj_sub_mul_conj (hq : IntegrableOn q (uIcc 0 t))
    (w z : ℂ) (j : Fin 2) :
    diracFundamentalMatrix q t z 0 j * conj (diracFundamentalMatrix q t w 1 j) -
        diracFundamentalMatrix q t z 1 j * conj (diracFundamentalMatrix q t w 0 j) =
      (conj w - z) * ∫ s in (0 : ℝ)..t,
        (conj (diracFundamentalMatrix q s w 0 j) * diracFundamentalMatrix q s z 0 j +
          conj (diracFundamentalMatrix q s w 1 j) * diracFundamentalMatrix q s z 1 j) := by
  have h := diracFundamentalMatrix_christoffelDarboux_apply hq w z j j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at h
  fin_cases j <;> simp at h ⊢ <;> linear_combination -h

/-- `∫₀ᵗ |M(s, z) y|² ds` is the Hermitian form at `y` of `∫₀ᵗ M(s, z)ᴴ M(s, z) ds`. -/
private theorem ofReal_integral_norm_sq_diracFundamentalMatrix_mulVec
    (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ) (y : Fin 2 → ℂ) :
    ((∫ s in (0 : ℝ)..t, (‖(diracFundamentalMatrix q s z *ᵥ y) 0‖ ^ 2 +
        ‖(diracFundamentalMatrix q s z *ᵥ y) 1‖ ^ 2) : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (y i) * y j * ∫ s in (0 : ℝ)..t,
        (conj (diracFundamentalMatrix q s z 0 i) * diracFundamentalMatrix q s z 0 j +
          conj (diracFundamentalMatrix q s z 1 i) * diracFundamentalMatrix q s z 1 j) := by
  have hc (i j : Fin 2) : ContinuousOn (fun s ↦ diracFundamentalMatrix q s z i j) (uIcc 0 t) :=
    continuousOn_diracFundamentalMatrix_apply hq left_mem_uIcc z i j
  set M := diracFundamentalMatrix q
  -- The entries `F i j` of `M(s)ᴴ M(s)` are continuous, hence interval integrable.
  set F : Fin 2 → Fin 2 → ℝ → ℂ :=
    fun i j s ↦ conj (M s z 0 i) * M s z 0 j + conj (M s z 1 i) * M s z 1 j with hF
  have hi (i j : Fin 2) : IntervalIntegrable (fun s ↦ conj (y i) * y j * F i j s) volume 0 t :=
    ((((Complex.continuous_conj.comp_continuousOn (hc 0 i)).mul (hc 0 j)).add
      ((Complex.continuous_conj.comp_continuousOn (hc 1 i)).mul (hc 1 j)))).intervalIntegrable
      |>.const_mul _
  -- Combine the four integrals into one integral of a sum over `Fin 2 × Fin 2`.
  simp only [← intervalIntegral.integral_const_mul]
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ ∫ s in (0 : ℝ)..t, conj (y i) * y j * F i j s),
    ← intervalIntegral.integral_finsetSum fun p _ ↦ hi p.1 p.2, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [hF, Fintype.sum_prod_type, Complex.ofReal_add, Complex.ofReal_pow,
    ← Complex.conj_mul', mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
  ring

/-- **The kernel identity of a solution.** If `q` is integrable on `[0, t]` (or `[t, 0]`), then
for every initial value `y ∈ ℂ²` the solution `Y(s) = M(s, z) y` of the Dirac system satisfies
`Im (conj Y₀(t) Y₁(t)) - Im (conj y₀ y₁) = Im z ∫₀ᵗ (|Y₀(s)|² + |Y₁(s)|²) ds`. For the columns
`y = (1, 0)` and `y = (0, 1)` this is `TauCeti.im_conj_mul_diracFundamentalMatrix`. -/
theorem im_conj_mul_diracFundamentalMatrix_mulVec (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ)
    (y : Fin 2 → ℂ) :
    (conj ((diracFundamentalMatrix q t z *ᵥ y) 0) * (diracFundamentalMatrix q t z *ᵥ y) 1).im -
        (conj (y 0) * y 1).im =
      z.im * ∫ s in (0 : ℝ)..t,
        (‖(diracFundamentalMatrix q s z *ᵥ y) 0‖ ^ 2 +
          ‖(diracFundamentalMatrix q s z *ᵥ y) 1‖ ^ 2) := by
  have h (i j : Fin 2) := diracFundamentalMatrix_christoffelDarboux_apply hq z z i j
  have hint := ofReal_integral_norm_sq_diracFundamentalMatrix_mulVec hq z y
  set M := diracFundamentalMatrix q
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def] at h hint
  -- The Hermitian form of the Christoffel–Darboux identity at `y`: both sides are `2i` times
  -- the claimed identity.
  have key := congrArg Complex.im (show
      conj ((M t z *ᵥ y) 0) * (M t z *ᵥ y) 1 - conj ((M t z *ᵥ y) 1) * (M t z *ᵥ y) 0 -
        (conj (y 0) * y 1 - conj (y 1) * y 0) =
      (z - conj z) *
        ((∫ s in (0 : ℝ)..t, (‖(M s z *ᵥ y) 0‖ ^ 2 + ‖(M s z *ᵥ y) 1‖ ^ 2) : ℝ) : ℂ) by
    rw [hint]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero,
      mul_one, mul_neg, neg_mul, zero_add, add_zero, sub_zero, sub_neg_eq_add] at h00 h01 h10 h11
    linear_combination conj (y 0) * y 0 * h00 + conj (y 0) * y 1 * h01 +
      conj (y 1) * y 0 * h10 + conj (y 1) * y 1 * h11)
  have hc' (a b : ℂ) : conj b * a = conj (conj a * b) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hc' ((M t z *ᵥ y) 0), hc' (y 0)] at key
  generalize conj ((M t z *ᵥ y) 0) * (M t z *ᵥ y) 1 = P at key ⊢
  generalize conj (y 0) * y 1 = Q at key ⊢
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.sub_re, Complex.conj_re,
    Complex.ofReal_re, Complex.ofReal_im] at key
  linarith

/-- **The kernel identity on the diagonal.** If `q` is integrable on `[0, t]` (or `[t, 0]`), the
`j`-th column `X = (X₀, X₁)` of the fundamental matrix satisfies
`Im (conj X₀(t, z) X₁(t, z)) = Im z ∫₀ᵗ (|X₀(s, z)|² + |X₁(s, z)|²) ds`. -/
theorem im_conj_mul_diracFundamentalMatrix (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ)
    (j : Fin 2) :
    (conj (diracFundamentalMatrix q t z 0 j) * diracFundamentalMatrix q t z 1 j).im =
      z.im * ∫ s in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q s z 0 j‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 j‖ ^ 2) := by
  have h := im_conj_mul_diracFundamentalMatrix_mulVec hq z (Pi.single j 1)
  fin_cases j <;> simpa [mulVec_single_one] using h

/-- For `t > 0` and `Im z > 0`, the `j`-th column `X = (X₀, X₁)` of the fundamental matrix
satisfies `Im (conj X₀(t, z) X₁(t, z)) > 0`. -/
theorem im_conj_mul_diracFundamentalMatrix_pos (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) (j : Fin 2) :
    0 < (conj (diracFundamentalMatrix q t z 0 j) * diracFundamentalMatrix q t z 1 j).im := by
  rw [im_conj_mul_diracFundamentalMatrix (uIcc_of_le ht.le ▸ hq)]
  exact mul_pos hz (integral_norm_sq_diracFundamentalMatrix_pos hq ht z j)

/-- `A(t, z) ≠ 0` for `t > 0` and `Im z > 0`. -/
theorem diracFundamentalMatrix_zero_zero_ne_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) : diracFundamentalMatrix q t z 0 0 ≠ 0 := fun h ↦ by
  simpa [h] using im_conj_mul_diracFundamentalMatrix_pos hq ht hz 0

/-- `C(t, z) ≠ 0` for `t > 0` and `Im z > 0`. -/
theorem diracFundamentalMatrix_one_zero_ne_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) : diracFundamentalMatrix q t z 1 0 ≠ 0 := fun h ↦ by
  simpa [h] using im_conj_mul_diracFundamentalMatrix_pos hq ht hz 0

end TauCeti
