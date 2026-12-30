/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.HermiteInterpolation
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Loewner matrices and the Daleckii–Krein formula

The **Loewner matrix** of a real function `f` at points `x : n → ℝ` is the matrix of first divided
differences `dslope f (x i) (x j)`: the difference quotient `(f (x j) - f (x i)) / (x j - x i)`
off the diagonal and the derivative `deriv f (x i)` where the points coincide
(`TauCeti.loewnerMatrix`). It is Hermitian, and it depends only on the values and the
derivatives of `f` at the points.

The **Daleckii–Krein formula** computes the derivative of a matrix function along a curve or line.
Let `M : ℝ → Matrix n n 𝕜` be Hermitian on `s`, with `t₀ ∈ s` and entrywise derivative `M'` within
`s` at `t₀`, let `U = (hM t₀ ht₀).eigenvectorUnitary` and `λ = (hM t₀ ht₀).eigenvalues`, and let
`f` be differentiable at every eigenvalue of `M t₀`. Then each entry of `t ↦ cfc f (M t)` has
derivative within `s` at `t₀` equal to the corresponding entry of `U (L ⊙ (Uᴴ M' U)) Uᴴ`, where
`L` is the Loewner matrix of `f` at `λ` and `⊙` is the Hadamard product
(`Matrix.hasDerivWithinAt_cfc_of_entries`, and its unrestricted version
`Matrix.hasDerivAt_cfc_of_entries`). Specializing to the line `M t = A + t • H` gives
`Matrix.IsHermitian.hasDerivAt_cfc_add_smul`, and specializing to `M t = diag(x) + t • H` with
arbitrary real points `x` gives `Matrix.IsHermitian.hasDerivAt_cfc_diagonal_add_smul`. This is the
first-order input to Loewner's characterization of matrix monotone functions by positivity of their
Loewner matrices.

## The argument

For a polynomial `p`, the formula follows from the product rule: in the eigenbasis of `M t₀`,
multiplying by `X` multiplies the `(i, j)` entry of the derivative by `λ j` and adds
`p (λ i) • (Uᴴ M' U) i j`, which is the product rule `TauCeti.dslope_mul` for divided
differences. For general `f`, Hermite interpolation gives a polynomial `p` with the same values
and derivatives as `f` at the eigenvalues of `M t₀`, so `f` and `p` have the same Loewner matrix,
and `g = f - p` vanishes to first order at each eigenvalue. By Weyl's perturbation bound
(`Matrix.isBigO_eigenvalues₀_sub_within`) the eigenvalues of `M t` move by `O(t - t₀)`, so `g` is
`o(t - t₀)` at each of them, and since the entries of unitary matrices are bounded by `1`,
`cfc g (M t) = o(t - t₀)`. This only uses the differentiability of `f` at the eigenvalues of
`M t₀`, which is weaker than the usual hypothesis that `f` is `C¹` on an open interval containing
the spectrum.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), Section V.3,
  Theorem V.3.3.
* R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Section 6.6, Theorem 6.6.30.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Chapter 5, Theorem 5.6.
-/

public section

noncomputable section

open Matrix Polynomial Filter Asymptotics
open scoped Topology

namespace TauCeti

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- The **Loewner matrix** of `f : ℝ → ℝ` at the points `x : n → ℝ`: the matrix of first divided
differences `dslope f (x i) (x j)`. Off the diagonal of coincidences this is the difference
quotient `(f (x j) - f (x i)) / (x j - x i)`, and where `x i = x j` it is `deriv f (x i)`. -/
def loewnerMatrix (f : ℝ → ℝ) (x : n → ℝ) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ ((dslope f (x i) (x j) : ℝ) : 𝕜)

@[simp]
theorem loewnerMatrix_apply (f : ℝ → ℝ) (x : n → ℝ) (i j : n) :
    (loewnerMatrix f x : Matrix n n 𝕜) i j = ((dslope f (x i) (x j) : ℝ) : 𝕜) :=
  (rfl)

/-- The Loewner matrix is Hermitian: divided differences are symmetric in their two points. -/
theorem isHermitian_loewnerMatrix (f : ℝ → ℝ) (x : n → ℝ) :
    (loewnerMatrix f x : Matrix n n 𝕜).IsHermitian := by
  ext i j
  simp [dslope_comm f (x i) (x j)]

/-- The Loewner matrix of `f` at `x` depends only on the values and the derivatives of `f` at the
points `x i`. -/
theorem loewnerMatrix_congr {f g : ℝ → ℝ} {x : n → ℝ} (h : ∀ i, f (x i) = g (x i))
    (hd : ∀ i, deriv f (x i) = deriv g (x i)) :
    (loewnerMatrix f x : Matrix n n 𝕜) = loewnerMatrix g x := by
  ext i j
  rw [loewnerMatrix_apply, loewnerMatrix_apply]
  rcases eq_or_ne (x j) (x i) with hij | hij
  · rw [hij, dslope_same, dslope_same, hd]
  · rw [dslope_of_ne _ hij, dslope_of_ne _ hij, slope_def_field, slope_def_field, h, h]

variable [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Entrywise derivative of `t ↦ L * M t * R` for constant matrices `L` and `R`. -/
private theorem hasDerivWithinAt_const_mul_mul_const_of_entries (L R : Matrix n n 𝕜)
    {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜} {s : Set ℝ} {t₀ : ℝ}
    (hM' : ∀ a b, HasDerivWithinAt (fun t ↦ M t a b) (M' a b) s t₀) (a b : n) :
    HasDerivWithinAt (fun t ↦ (L * M t * R) a b) ((L * M' * R) a b) s t₀ := by
  have h1 := Matrix.hasDerivWithinAt_mul_of_entries
    (A := fun _ ↦ L) (A' := 0) (B := M) (B' := M')
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _) hM'
  have h2 := Matrix.hasDerivWithinAt_mul_of_entries
    (A := fun t ↦ L * M t) (A' := L * M') (B := fun _ ↦ R) (B' := 0)
    (fun p q ↦ by simpa using h1 p q) (fun _ _ ↦ hasDerivWithinAt_const _ _ _) a b
  simpa using h2

/-- The entrywise Daleckii–Krein formula for a real polynomial along a curve passing through a real
diagonal matrix. -/
private theorem hasDerivWithinAt_aeval_diagonal_of_entries (d : n → ℝ) {A : ℝ → Matrix n n 𝕜}
    {K : Matrix n n 𝕜} {s : Set ℝ} {t₀ : ℝ} (hA₀ : A t₀ = diagonal (RCLike.ofReal ∘ d))
    (hA' : ∀ a b, HasDerivWithinAt (fun t ↦ A t a b) (K a b) s t₀) (p : ℝ[X]) (a b : n) :
    HasDerivWithinAt (fun t ↦ aeval (A t) p a b)
      ((loewnerMatrix (fun x ↦ p.eval x) d ⊙ K) a b) s t₀ := by
  have haeval (q : ℝ[X]) :
      aeval (diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜) q =
        diagonal fun i ↦ ((q.eval (d i) : ℝ) : 𝕜) := by
    have hd : (diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜) =
        (Algebra.ofId ℝ 𝕜).mapMatrix (diagonal d) := by
      simp only [AlgHom.mapMatrix_apply, diagonal_map (map_zero _), Algebra.ofId_apply,
        RCLike.algebraMap_eq_ofReal, Function.comp_def]
    rw [hd, aeval_algHom_apply, aeval_diagonal, AlgHom.mapMatrix_apply, diagonal_map (map_zero _)]
    simp only [Algebra.ofId_apply, RCLike.algebraMap_eq_ofReal]
  induction p using Polynomial.induction_on generalizing a b with
  | C c =>
    simp only [aeval_C]
    refine (hasDerivWithinAt_const t₀ s ((algebraMap ℝ (Matrix n n 𝕜) c) a b)).congr_deriv ?_
    simp
  | add p q hp hq =>
    have hadd : HasDerivWithinAt (fun t ↦ aeval (A t) (p + q) a b)
        ((loewnerMatrix (fun x ↦ p.eval x) d ⊙ K) a b +
          (loewnerMatrix (fun x ↦ q.eval x) d ⊙ K) a b) s t₀ :=
      ((hp a b).fun_add (hq a b)).congr
        (fun t _ ↦ by rw [map_add, Matrix.add_apply]) (by rw [map_add, Matrix.add_apply])
    refine hadd.congr_deriv ?_
    have hpq : (fun x ↦ (p + q).eval x) = (fun x ↦ p.eval x) + fun x ↦ q.eval x := by
      ext x; simp
    simp only [hadamard_apply, loewnerMatrix_apply, hpq,
      dslope_add p.differentiableAt q.differentiableAt]
    push_cast
    ring
  | monomial k c hk =>
    have hmul := Matrix.hasDerivWithinAt_mul_of_entries (A := fun t ↦ aeval (A t) (C c * X ^ k))
      (B := A) (fun i j ↦ hk i j) hA' a b
    have hstep : ∀ t, aeval (A t) (C c * X ^ (k + 1)) a b =
        (aeval (A t) (C c * X ^ k) * A t) a b := fun t ↦ by
      rw [show C c * X ^ (k + 1) = C c * X ^ k * X by ring, map_mul, aeval_X]
    refine (hmul.congr (fun t _ ↦ hstep t) (hstep t₀)).congr_deriv ?_
    have hpX : (fun x ↦ (C c * X ^ (k + 1)).eval x) = (fun x ↦ (C c * X ^ k).eval x) * id := by
      ext x; simp [pow_succ, mul_assoc]
    rw [hA₀]
    simp only [Matrix.add_apply, hadamard_apply, loewnerMatrix_apply, hpX,
      dslope_mul (C c * X ^ k).differentiableAt differentiableAt_id, dslope_id, haeval,
      mul_diagonal, diagonal_mul, id_eq, Function.comp_apply]
    push_cast
    ring

/-- The entrywise Daleckii–Krein formula for a real polynomial along a curve passing through a
Hermitian matrix. -/
private theorem hasDerivWithinAt_aeval_of_isHermitian {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜}
    {s : Set ℝ} {t₀ : ℝ} (hM₀ : (M t₀).IsHermitian)
    (hM' : ∀ a b, HasDerivWithinAt (fun t ↦ M t a b) (M' a b) s t₀) (p : ℝ[X]) (a b : n) :
    HasDerivWithinAt (fun t ↦ aeval (M t) p a b)
      (((hM₀.eigenvectorUnitary : Matrix n n 𝕜) *
        (loewnerMatrix (fun x ↦ p.eval x) hM₀.eigenvalues ⊙
          (star (hM₀.eigenvectorUnitary : Matrix n n 𝕜) * M' *
            (hM₀.eigenvectorUnitary : Matrix n n 𝕜))) *
        star (hM₀.eigenvectorUnitary : Matrix n n 𝕜)) a b) s t₀ := by
  set u := hM₀.eigenvectorUnitary
  set A : ℝ → Matrix n n 𝕜 := fun t ↦ star (u : Matrix n n 𝕜) * M t * u
  have hu : (u : Matrix n n 𝕜) * star (u : Matrix n n 𝕜) = 1 :=
    Unitary.mul_star_self_of_mem u.property
  have hA₀ : A t₀ = diagonal (RCLike.ofReal ∘ hM₀.eigenvalues) := by
    simpa [A] using hM₀.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary
  have hA' := hasDerivWithinAt_const_mul_mul_const_of_entries (star (u : Matrix n n 𝕜)) u hM'
  have hP := hasDerivWithinAt_aeval_diagonal_of_entries hM₀.eigenvalues hA₀ hA' p
  have hconj (t : ℝ) :
      aeval (M t) p = (u : Matrix n n 𝕜) * aeval (A t) p * star (u : Matrix n n 𝕜) := by
    have hMt : M t = Unitary.conjStarAlgAut ℝ (Matrix n n 𝕜) u (A t) := by
      simp only [Unitary.conjStarAlgAut_apply, A, ← mul_assoc, hu, one_mul]
      simp only [mul_assoc, hu, mul_one]
    rw [hMt, aeval_algHom_apply, Unitary.conjStarAlgAut_apply]
  have h := hasDerivWithinAt_const_mul_mul_const_of_entries (u : Matrix n n 𝕜)
    (star (u : Matrix n n 𝕜)) hP a b
  exact h.congr (fun t _ ↦ by rw [hconj t]) (by rw [hconj t₀])

/-- If `g` vanishes to first order at every eigenvalue of `M t₀`, then `t ↦ cfc g (M t)` has
entrywise derivative zero within `s` at `t₀`. -/
private theorem hasDerivWithinAt_cfc_of_eq_zero_of_entries {M : ℝ → Matrix n n 𝕜}
    {M' : Matrix n n 𝕜} {s : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hM : ∀ t ∈ s, (M t).IsHermitian)
    (hM' : ∀ a b, HasDerivWithinAt (fun t ↦ M t a b) (M' a b) s t₀) {g : ℝ → ℝ}
    (hg0 : ∀ i, g ((hM t₀ ht₀).eigenvalues i) = 0)
    (hg : ∀ i, HasDerivAt g 0 ((hM t₀ ht₀).eigenvalues i)) (a b : n) :
    HasDerivWithinAt (fun t ↦ cfc g (M t) a b) 0 s t₀ := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let eig (t : ℝ) (k : n) : ℝ :=
    if ht : t ∈ s then (hM t ht).eigenvalues k else (hM t₀ ht₀).eigenvalues k
  have hO (k : n) : (fun t ↦ eig t k - eig t₀ k) =O[𝓝[s] t₀] fun t ↦ t - t₀ := by
    have h := isBigO_eigenvalues₀_sub_within ht₀ hM fun i j ↦ (hM' i j).differentiableWithinAt
    refine (isBigO_pi.1 h (e.symm k)).congr_left fun t ↦ ?_
    simp only [Pi.sub_apply, eig, dite_eq_left ht₀]
    split_ifs with ht
    · rw [(hM t ht).eigenvalues₀_equivOfCardEq_symm k,
        (hM t₀ ht₀).eigenvalues₀_equivOfCardEq_symm k]
    · simp
  have ho (k : n) : (fun t ↦ g (eig t k)) =o[𝓝[s] t₀] fun t ↦ t - t₀ := by
    have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[s] t₀) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀))
    have hT := (((hO k).trans_tendsto hsub).add_const (eig t₀ k)).congr fun t ↦ sub_add_cancel _ _
    have hlo : g =o[𝓝 (eig t₀ k)] fun y ↦ y - eig t₀ k := by
      simpa [eig, dite_eq_left ht₀, hg0 k] using hasDerivAt_iff_isLittleO.1 (hg k)
    exact (hlo.comp_tendsto (by simpa only [zero_add] using hT)).trans_isBigO (hO k)
  have hcfc0 : cfc g (M t₀) = 0 := by
    rw [cfc_congr (g := 0) fun x hx ↦ ?_, cfc_zero]
    obtain ⟨i, rfl⟩ := (hM t₀ ht₀).spectrum_real_eq_range_eigenvalues ▸ hx
    exact hg0 i
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [hcfc0, Matrix.zero_apply, sub_zero, smul_zero]
  have hsum : (fun t ↦ ∑ k : n,
      (if ht : t ∈ s then
        ((hM t ht).eigenvectorUnitary : Matrix n n 𝕜) a k *
          star (((hM t ht).eigenvectorUnitary : Matrix n n 𝕜) b k)
      else 0) * ((g (eig t k) : ℝ) : 𝕜)) =o[𝓝[s] t₀] fun t ↦ t - t₀ :=
    IsLittleO.fun_sum fun k _ ↦ by
      have hb : (fun t ↦ if ht : t ∈ s then
            ((hM t ht).eigenvectorUnitary : Matrix n n 𝕜) a k *
              star (((hM t ht).eigenvectorUnitary : Matrix n n 𝕜) b k)
          else 0) =O[𝓝[s] t₀] fun _ ↦ (1 : ℝ) := by
        refine IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
        rw [norm_one, mul_one]; split_ifs with ht
        · rw [norm_mul, norm_star]
          exact (mul_le_mul (entry_norm_bound_of_unitary (hM t ht).eigenvectorUnitary.property a k)
            (entry_norm_bound_of_unitary (hM t ht).eigenvectorUnitary.property b k) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
        · simp
      simpa [one_mul] using
        hb.mul_isLittleO (IsLittleO.of_norm_left (by simpa using (ho k).norm_left))
  refine hsum.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_) (.refl _ _)
  dsimp only; rw [(hM t ht).cfc_apply g a b]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [eig, dite_eq_left ht]; ring

/-- Along a Hermitian curve `M`, the functional calculus of `f` has entrywise derivative within `s`
at `t₀` equal to that of any polynomial agreeing with `f` to first order at the eigenvalues of
`M t₀`. -/
private theorem hasDerivWithinAt_cfc_of_hasDerivWithinAt_aeval_of_entries
    {M : ℝ → Matrix n n 𝕜} {M' D : Matrix n n 𝕜} {s : Set ℝ} {t₀ : ℝ} {f : ℝ → ℝ} {p : ℝ[X]}
    (ht₀ : t₀ ∈ s) (hM : ∀ t ∈ s, (M t).IsHermitian)
    (hM' : ∀ a b, HasDerivWithinAt (fun t ↦ M t a b) (M' a b) s t₀)
    (hf : ∀ x ∈ spectrum ℝ (M t₀), DifferentiableAt ℝ f x)
    (hp : ∀ i, p.eval ((hM t₀ ht₀).eigenvalues i) = f ((hM t₀ ht₀).eigenvalues i) ∧
      p.derivative.eval ((hM t₀ ht₀).eigenvalues i) = deriv f ((hM t₀ ht₀).eigenvalues i))
    (hD : ∀ a b, HasDerivWithinAt (fun t ↦ aeval (M t) p a b) (D a b) s t₀) (a b : n) :
    HasDerivWithinAt (fun t ↦ cfc f (M t) a b) (D a b) s t₀ := by
  set g : ℝ → ℝ := fun x ↦ f x - p.eval x
  have hsplit (t : ℝ) (ht : t ∈ s) :
      cfc f (M t) a b = aeval (M t) p a b + cfc g (M t) a b := by
    have hfin := (M t).finite_real_spectrum
    have h := cfc_add (a := M t) (fun x ↦ p.eval x) g (hfin.continuousOn _) (hfin.continuousOn _)
    rw [cfc_polynomial p (M t) (hM t ht).isSelfAdjoint] at h
    have hfg : (fun x ↦ p.eval x + g x) = f := funext fun x ↦ by simp [g]
    rw [hfg] at h
    exact congrFun (congrFun h a) b
  have hrem := hasDerivWithinAt_cfc_of_eq_zero_of_entries ht₀ hM hM' (g := g)
    (fun i ↦ by simp [g, (hp i).1])
    (fun i ↦ by
      have h := (hf _ ((hM t₀ ht₀).eigenvalues_mem_spectrum_real i)).hasDerivAt.sub
        (p.hasDerivAt ((hM t₀ ht₀).eigenvalues i))
      rwa [(hp i).2, sub_self] at h) a b
  exact (((hD a b).add hrem).congr_deriv (add_zero _)).congr (fun t ht ↦ hsplit t ht)
    (hsplit t₀ ht₀)

/-- **The entrywise Daleckii–Krein formula along a curve.** Let `M : ℝ → Matrix n n 𝕜` be
Hermitian on `s`, with `t₀ ∈ s` and entrywise derivative `M'` within `s` at `t₀`. If `f : ℝ → ℝ`
is differentiable at every eigenvalue of `M t₀`, then each entry of `t ↦ cfc f (M t)` has
derivative within `s` at `t₀` equal to the corresponding entry of `U (L ⊙ (Uᴴ M' U)) Uᴴ`, where
`U = (hM t₀ ht₀).eigenvectorUnitary` and `L` is the Loewner matrix of `f` at the eigenvalues of
`M t₀`. -/
theorem _root_.Matrix.hasDerivWithinAt_cfc_of_entries {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜}
    {s : Set ℝ} {t₀ : ℝ} {f : ℝ → ℝ} (ht₀ : t₀ ∈ s) (hM : ∀ t ∈ s, (M t).IsHermitian)
    (hM' : ∀ a b, HasDerivWithinAt (fun t ↦ M t a b) (M' a b) s t₀)
    (hf : ∀ x ∈ spectrum ℝ (M t₀), DifferentiableAt ℝ f x) (a b : n) :
    HasDerivWithinAt (fun t ↦ cfc f (M t) a b)
      ((((hM t₀ ht₀).eigenvectorUnitary : Matrix n n 𝕜) *
        (loewnerMatrix f (hM t₀ ht₀).eigenvalues ⊙
          (star ((hM t₀ ht₀).eigenvectorUnitary : Matrix n n 𝕜) * M' *
            ((hM t₀ ht₀).eigenvectorUnitary : Matrix n n 𝕜))) *
        star ((hM t₀ ht₀).eigenvectorUnitary : Matrix n n 𝕜)) a b) s t₀ := by
  obtain ⟨p, hp⟩ := exists_eval_eq_and_derivative_eval_eq f (deriv f) (hM t₀ ht₀).eigenvalues
  have hpoly := hasDerivWithinAt_aeval_of_isHermitian (hM t₀ ht₀) hM' p
  rw [loewnerMatrix_congr (g := f) (fun i ↦ (hp i).1)
    fun i ↦ by rw [(p.hasDerivAt _).deriv, (hp i).2]] at hpoly
  exact hasDerivWithinAt_cfc_of_hasDerivWithinAt_aeval_of_entries ht₀ hM hM' hf hp hpoly a b

/-- **The entrywise Daleckii–Krein formula along an unrestricted curve.** Let
`M : ℝ → Matrix n n 𝕜` be everywhere Hermitian with entrywise derivative `M'` at `t₀`. If
`f : ℝ → ℝ` is differentiable at every eigenvalue of `M t₀`, then each entry of
`t ↦ cfc f (M t)` has derivative at `t₀` equal to the corresponding entry of
`U (L ⊙ (Uᴴ M' U)) Uᴴ`. -/
theorem _root_.Matrix.hasDerivAt_cfc_of_entries {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜}
    {t₀ : ℝ} {f : ℝ → ℝ} (hM : ∀ t, (M t).IsHermitian)
    (hM' : ∀ a b, HasDerivAt (fun t ↦ M t a b) (M' a b) t₀)
    (hf : ∀ x ∈ spectrum ℝ (M t₀), DifferentiableAt ℝ f x) (a b : n) :
    HasDerivAt (fun t ↦ cfc f (M t) a b)
      ((((hM t₀).eigenvectorUnitary : Matrix n n 𝕜) *
        (loewnerMatrix f (hM t₀).eigenvalues ⊙
          (star ((hM t₀).eigenvectorUnitary : Matrix n n 𝕜) * M' *
            ((hM t₀).eigenvectorUnitary : Matrix n n 𝕜))) *
        star ((hM t₀).eigenvectorUnitary : Matrix n n 𝕜)) a b) t₀ :=
  hasDerivWithinAt_univ.1 <|
    Matrix.hasDerivWithinAt_cfc_of_entries (Set.mem_univ t₀) (fun t _ ↦ hM t)
      (fun i j ↦ (hM' i j).hasDerivWithinAt) hf a b

/-- **The Daleckii–Krein formula.** Let `A` and `H` be Hermitian and let `f` be differentiable at
every eigenvalue of `A`. Then `t ↦ cfc f (A + t • H)` is differentiable at `0`, with derivative
`U (L ⊙ (Uᴴ H U)) Uᴴ`, where `U` is the eigenvector unitary of `A` and `L` is the Loewner matrix
of `f` at the eigenvalues of `A`. -/
theorem _root_.Matrix.IsHermitian.hasDerivAt_cfc_add_smul {A H : Matrix n n 𝕜} {f : ℝ → ℝ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (hf : ∀ x ∈ spectrum ℝ A, DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ cfc f (A + t • H))
      ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
        (loewnerMatrix f hA.eigenvalues ⊙
          (star (hA.eigenvectorUnitary : Matrix n n 𝕜) * H *
            (hA.eigenvectorUnitary : Matrix n n 𝕜))) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜)) 0 := by
  have hM (t : ℝ) : (A + t • H).IsHermitian := hA.add (hH.smul (IsSelfAdjoint.all t))
  have hM' (a b : n) : HasDerivWithinAt (fun t : ℝ ↦ (A + t • H) a b) (H a b) Set.univ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (H a b)).const_add (A a b)
    simpa [Matrix.add_apply, Matrix.smul_apply] using h.hasDerivWithinAt (s := Set.univ)
  have hAeq : A + (0 : ℝ) • H = A := by simp
  refine Matrix.hasDerivAt_iff_entries.2 fun a b ↦ ?_
  have h := Matrix.hasDerivAt_cfc_of_entries hM (fun i j ↦ hasDerivWithinAt_univ.1 (hM' i j))
    (by simpa [hAeq] using hf) a b
  have hcongr : (hM 0).eigenvectorUnitary = hA.eigenvectorUnitary ∧
      (hM 0).eigenvalues = hA.eigenvalues := by
    have : ∀ (B : Matrix n n 𝕜) (hB : B.IsHermitian), B = A →
        hB.eigenvectorUnitary = hA.eigenvectorUnitary ∧ hB.eigenvalues = hA.eigenvalues := by
      rintro B hB rfl; exact ⟨rfl, rfl⟩
    exact this _ (hM 0) hAeq
  rw [hcongr.1, hcongr.2] at h
  exact h

/-- **The Daleckii–Krein formula at a diagonal matrix.** Let `x : n → ℝ`, let `H` be Hermitian, and
let `f` be differentiable at every `x i`. Then `t ↦ cfc f (diagonal x + t • H)` is differentiable
at `0`, with derivative the Hadamard product `L ⊙ H` of the Loewner matrix `L` of `f` at `x`
with `H`. Unlike `Matrix.IsHermitian.hasDerivAt_cfc_add_smul`, the points `x` are arbitrary rather
than the sorted eigenvalues. -/
theorem _root_.Matrix.IsHermitian.hasDerivAt_cfc_diagonal_add_smul {x : n → ℝ}
    {H : Matrix n n 𝕜} {f : ℝ → ℝ} (hH : H.IsHermitian) (hf : ∀ i, DifferentiableAt ℝ f (x i)) :
    HasDerivAt (fun t : ℝ ↦ cfc f (diagonal (RCLike.ofReal ∘ x) + t • H))
      (loewnerMatrix f x ⊙ H) 0 := by
  let D : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ x)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hM (t : ℝ) : (D + t • H).IsHermitian := hD.add (hH.smul (IsSelfAdjoint.all t))
  have hM' (a b : n) : HasDerivWithinAt (fun t : ℝ ↦ (D + t • H) a b) (H a b) Set.univ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (H a b)).const_add (D a b)
    simpa [Matrix.add_apply, Matrix.smul_apply] using h.hasDerivWithinAt (s := Set.univ)
  have hspec : spectrum ℝ D = Set.range x := spectrum_real_diagonal_ofReal (𝕜 := 𝕜) x
  have hDeq : D + (0 : ℝ) • H = D := by simp
  obtain ⟨p, hp⟩ := exists_eval_eq_and_derivative_eval_eq f (deriv f) x
  have hpoly := hasDerivWithinAt_aeval_diagonal_of_entries x (A := fun t : ℝ ↦ D + t • H)
    (by simp [D]) hM' p
  rw [loewnerMatrix_congr (g := f) (fun i ↦ (hp i).1)
    fun i ↦ by rw [(p.hasDerivAt _).deriv, (hp i).2]] at hpoly
  refine Matrix.hasDerivAt_iff_entries.2 fun a b ↦ hasDerivWithinAt_univ.1 ?_
  refine hasDerivWithinAt_cfc_of_hasDerivWithinAt_aeval_of_entries (Set.mem_univ 0)
    (fun t _ ↦ hM t) hM' ?_ (fun k ↦ ?_) hpoly a b
  · rw [hDeq, hspec]; rintro _ ⟨i, rfl⟩; exact hf i
  · have hmem : (hM 0).eigenvalues k ∈ spectrum ℝ D := by
      have hm := (hM 0).eigenvalues_mem_spectrum_real k
      have hspec_eq : spectrum ℝ (D + (0 : ℝ) • H) = spectrum ℝ D := congrArg (spectrum ℝ) hDeq
      exact hspec_eq ▸ hm
    rw [hspec] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact hi ▸ hp i

end TauCeti
