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
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.HermiteInterpolation
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Loewner matrices and the Daleckii–Krein formula

The **Loewner matrix** of a real function `f` at points `x : n → ℝ` is the matrix of first divided
differences `dslope f (x i) (x j)`: the difference quotient `(f (x j) - f (x i)) / (x j - x i)`
off the diagonal and the derivative `deriv f (x i)` where the points coincide
(`TauCeti.loewnerMatrix`). It is Hermitian, and it depends only on the values and the
derivatives of `f` at the points.

The **Daleckii–Krein formula** computes the derivative of a matrix function along a line. Let
`A`, `H` be Hermitian, let `A = U diag(λ) Uᴴ` with `U = hA.eigenvectorUnitary` and
`λ = hA.eigenvalues`, and let `f` be differentiable at every eigenvalue of `A`. Then

`d/dt cfc f (A + t • H) |_{t = 0} = U (L ⊙ (Uᴴ H U)) Uᴴ`,

where `L` is the Loewner matrix of `f` at `λ` and `⊙` is the Hadamard product
(`Matrix.IsHermitian.hasDerivAt_cfc_add_smul`). At a diagonal matrix `diag(x)` with arbitrary,
not necessarily sorted, real points `x`, the derivative is `L ⊙ H` with `L` the Loewner matrix of
`f` at `x` (`TauCeti.hasDerivAt_cfc_diagonal_add_smul`). This is the first-order input to
Loewner's characterization of matrix monotone functions by positivity of their Loewner matrices.

## The argument

For a polynomial `p`, the formula follows from the product rule: in the eigenbasis of `A`,
multiplying by `X` multiplies the `(i, j)` entry of the derivative by `λ j` and adds
`p (λ i) • (Uᴴ H U) i j`, which is the product rule `TauCeti.dslope_mul` for divided
differences. For general `f`, Hermite interpolation gives a polynomial `p` with the same values
and derivatives as `f` at the eigenvalues of `A`, so `f` and `p` have the same Loewner matrix,
and `g = f - p` vanishes to first order at each eigenvalue. By Weyl's perturbation bound the
eigenvalues of `A + t • H` move by `O(t)`, so `g` is `o(t)` at each of them, and since the
entries of unitary matrices are bounded by `1`, `cfc g (A + t • H) = o(t)`. This only uses the
differentiability of `f` at the eigenvalues of `A`, which is weaker than the usual hypothesis
that `f` is `C¹` on an open interval containing the spectrum.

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

/-- Hermite interpolation: a real polynomial with the values and the derivatives of `f` at
finitely many points. -/
private theorem exists_polynomial_eval_eq_deriv_eq [Finite n] (f : ℝ → ℝ) (x : n → ℝ) :
    ∃ p : ℝ[X], ∀ i, p.eval (x i) = f (x i) ∧ p.derivative.eval (x i) = deriv f (x i) := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨q, hq⟩ := (ordinaryHermiteJet_bijective (a := ((↑) : Set.range x → ℝ))
    Subtype.val_injective (fun _ ↦ 2)
    (fun _ k _ ↦ (Nat.cast_ne_zero.2 k.factorial_ne_zero).isUnit)).2
    (fun y k ↦ if (k : ℕ) = 0 then f y else deriv f y)
  exact ⟨q, fun i ↦ ⟨by simpa using congr_fun (congr_fun hq ⟨_, i, rfl⟩) 0,
    by simpa using congr_fun (congr_fun hq ⟨_, i, rfl⟩) 1⟩⟩

variable [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- The Daleckii–Krein formula for a real polynomial at a real diagonal matrix. -/
private theorem hasDerivAt_aeval_diagonal_add_smul (d : n → ℝ) (K : Matrix n n 𝕜) (p : ℝ[X]) :
    HasDerivAt (fun t : ℝ ↦ aeval (diagonal (RCLike.ofReal ∘ d) + t • K) p)
      (loewnerMatrix (fun x ↦ p.eval x) d ⊙ K) 0 := by
  have hD : HasDerivAt (fun t : ℝ ↦ diagonal (RCLike.ofReal ∘ d) + t • K) K 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add (diagonal (RCLike.ofReal ∘ d))
    simp only [id, one_smul] at this
    exact this
  have haeval (q : ℝ[X]) :
      aeval (diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜) q =
        diagonal fun i ↦ ((q.eval (d i) : ℝ) : 𝕜) := by
    have hd : (diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜) =
        (Algebra.ofId ℝ 𝕜).mapMatrix (diagonal d) := by
      simp only [AlgHom.mapMatrix_apply, diagonal_map (map_zero _), Algebra.ofId_apply,
        RCLike.algebraMap_eq_ofReal, Function.comp_def]
    rw [hd, aeval_algHom_apply, aeval_diagonal, AlgHom.mapMatrix_apply, diagonal_map (map_zero _)]
    simp only [Algebra.ofId_apply, RCLike.algebraMap_eq_ofReal]
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    refine (hasDerivAt_const (0 : ℝ) (algebraMap ℝ (Matrix n n 𝕜) c)).congr_deriv ?_
    ext i j
    simp
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_deriv ?_
    ext i j
    have hpq : (fun x ↦ (p + q).eval x) = (fun x ↦ p.eval x) + fun x ↦ q.eval x := by
      ext x
      simp
    simp only [Matrix.add_apply, hadamard_apply, loewnerMatrix_apply, hpq,
      dslope_add p.differentiableAt q.differentiableAt]
    push_cast
    ring
  | monomial k c hk =>
    rw [show C c * X ^ (k + 1) = C c * X ^ k * X by ring]
    simp only [map_mul (aeval _) (C c * X ^ k) X, aeval_X]
    refine (hk.fun_mul hD).congr_deriv ?_
    ext i j
    have hpX : (fun x ↦ (C c * X ^ k * X).eval x) = (fun x ↦ (C c * X ^ k).eval x) * id := by
      ext x
      simp
    simp only [zero_smul, add_zero, Matrix.add_apply, hadamard_apply, loewnerMatrix_apply, hpX,
      dslope_mul (C c * X ^ k).differentiableAt differentiableAt_id, dslope_id, id, haeval,
      mul_diagonal, diagonal_mul, Function.comp_apply]
    push_cast
    ring

open scoped Matrix.Norms.Operator in
/-- The Daleckii–Krein formula for a real polynomial. -/
private theorem hasDerivAt_aeval_add_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (H : Matrix n n 𝕜) (p : ℝ[X]) :
    HasDerivAt (fun t : ℝ ↦ aeval (A + t • H) p)
      ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
        (loewnerMatrix (fun x ↦ p.eval x) hA.eigenvalues ⊙
          (star (hA.eigenvectorUnitary : Matrix n n 𝕜) * H *
            (hA.eigenvectorUnitary : Matrix n n 𝕜))) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜)) 0 := by
  set u := hA.eigenvectorUnitary
  set D : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  set K : Matrix n n 𝕜 := star (u : Matrix n n 𝕜) * H * u
  have hu : (u : Matrix n n 𝕜) * star (u : Matrix n n 𝕜) = 1 :=
    Unitary.mul_star_self_of_mem u.property
  -- In the eigenbasis of `A`, the line `A + t • H` is the line `D + t • K`.
  have hconj (t : ℝ) :
      aeval (A + t • H) p = u * aeval (D + t • K) p * star (u : Matrix n n 𝕜) := by
    have hAH : A + t • H = Unitary.conjStarAlgAut ℝ (Matrix n n 𝕜) u (D + t • K) := by
      conv_lhs => rw [hA.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, K, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        ← mul_assoc, hu, one_mul]
      simp only [mul_assoc, hu, mul_one, D, u]
    rw [hAH, aeval_algHom_apply, Unitary.conjStarAlgAut_apply]
  have h := ((hasDerivAt_aeval_diagonal_add_smul hA.eigenvalues K p).const_mul
    (u : Matrix n n 𝕜)).mul_const (star (u : Matrix n n 𝕜))
  exact h.congr_of_eventuallyEq (Eventually.of_forall hconj)

open scoped Matrix.Norms.Elementwise in
/-- If `g` vanishes to first order at every eigenvalue of `A`, then `t ↦ cfc g (A + t • H)` has
derivative zero at `0`. -/
private theorem hasDerivAt_cfc_add_smul_of_eq_zero {A H : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hH : H.IsHermitian) {g : ℝ → ℝ} (hg0 : ∀ i, g (hA.eigenvalues i) = 0)
    (hg : ∀ i, HasDerivAt g 0 (hA.eigenvalues i)) :
    HasDerivAt (fun t : ℝ ↦ cfc g (A + t • H)) 0 0 := by
  have hM (t : ℝ) : (A + t • H).IsHermitian := hA.add (hH.smul (IsSelfAdjoint.all t))
  -- Weyl's perturbation bound: the eigenvalues of `A + t • H` move by `O(t)`.
  have hO (k : n) : (fun t : ℝ ↦ (hM t).eigenvalues k - hA.eigenvalues k) =O[𝓝 0] fun t ↦ t := by
    have h := isBigO_eigenvalues₀_sub (M := fun t : ℝ ↦ A + t • H) (x₀ := 0) hM
      fun a b ↦ by simp
    have h0 := IsHermitian.eigenvalues₀_congr (by simp) (hM 0) hA
    simpa [← IsHermitian.eigenvalues₀_equivOfCardEq_symm, h0] using isBigO_pi.1 h _
  -- Hence `g` is `o(t)` at each eigenvalue of `A + t • H`.
  have ho (k : n) : (fun t : ℝ ↦ g ((hM t).eigenvalues k)) =o[𝓝 0] fun t ↦ t := by
    have hT : Tendsto (fun t : ℝ ↦ (hM t).eigenvalues k) (𝓝 0) (𝓝 (hA.eigenvalues k)) := by
      have := ((hO k).trans_tendsto tendsto_id).add_const (hA.eigenvalues k)
      simpa only [sub_add_cancel, zero_add] using this
    have hlo : (fun y ↦ g y) =o[𝓝 (hA.eigenvalues k)] fun y ↦ y - hA.eigenvalues k := by
      simpa [hg0 k] using hasDerivAt_iff_isLittleO.1 (hg k)
    exact (hlo.comp_tendsto hT).trans_isBigO (hO k)
  have hcfcA : cfc g A = 0 := by
    rw [cfc_congr (g := 0) fun x hx ↦ ?_, cfc_zero]
    obtain ⟨i, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hg0 i
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 ?_
  simp only [zero_add, zero_smul, add_zero, hcfcA, sub_zero, smul_zero]
  -- Each entry of `cfc g (A + t • H)` is a sum of bounded multiples of the `g (μₖ)`.
  refine isLittleO_pi.2 fun a ↦ isLittleO_pi.2 fun b ↦ ?_
  simp only [fun t ↦ (hM t).cfc_apply g a b]
  refine IsLittleO.fun_sum fun k _ ↦ ?_
  have hb : (fun t : ℝ ↦ ((hM t).eigenvectorUnitary : Matrix n n 𝕜) a k *
      star (((hM t).eigenvectorUnitary : Matrix n n 𝕜) b k)) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_star, norm_one, mul_one]
    exact (mul_le_mul (entry_norm_bound_of_unitary (hM t).eigenvectorUnitary.property a k)
      (entry_norm_bound_of_unitary (hM t).eigenvectorUnitary.property b k) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hs : (fun t : ℝ ↦ (g ((hM t).eigenvalues k) : 𝕜)) =o[𝓝 0] fun t ↦ t :=
    IsLittleO.of_norm_left (by simpa using (ho k).norm_left)
  simpa [mul_right_comm] using hb.mul_isLittleO hs

/-- Along `A + t • H`, the functional calculus of `f` has at `0` the derivative of any polynomial
that agrees with `f` to first order at the eigenvalues of `A`. -/
private theorem hasDerivAt_cfc_add_smul_of_hasDerivAt_aeval {A H : Matrix n n 𝕜} {f : ℝ → ℝ}
    {p : ℝ[X]} {D : Matrix n n 𝕜} (hA : A.IsHermitian) (hH : H.IsHermitian)
    (hf : ∀ x ∈ spectrum ℝ A, DifferentiableAt ℝ f x)
    (hp : ∀ i, p.eval (hA.eigenvalues i) = f (hA.eigenvalues i) ∧
      p.derivative.eval (hA.eigenvalues i) = deriv f (hA.eigenvalues i))
    (hD : HasDerivAt (fun t : ℝ ↦ aeval (A + t • H) p) D 0) :
    HasDerivAt (fun t : ℝ ↦ cfc f (A + t • H)) D 0 := by
  -- Split `f = p + g`, where `g` vanishes to first order at the eigenvalues of `A`.
  set g : ℝ → ℝ := fun x ↦ f x - p.eval x
  have hsplit (t : ℝ) : cfc f (A + t • H) = aeval (A + t • H) p + cfc g (A + t • H) := by
    have hAt : IsSelfAdjoint (A + t • H) :=
      (hA.add (hH.smul (IsSelfAdjoint.all t))).isSelfAdjoint
    have hfin := (A + t • H).finite_real_spectrum
    rw [← cfc_polynomial p (A + t • H) hAt,
      ← cfc_add (a := A + t • H) _ _ (hfin.continuousOn _) (hfin.continuousOn _)]
    congr 1
    ext x
    simp [g]
  have hrem := hasDerivAt_cfc_add_smul_of_eq_zero hA hH (g := g) (fun i ↦ by simp [g, (hp i).1])
    fun i ↦ by
      have h := (hf _ (hA.eigenvalues_mem_spectrum_real i)).hasDerivAt.sub
        (p.hasDerivAt (hA.eigenvalues i))
      rwa [(hp i).2, sub_self] at h
  -- The sum rule for derivatives needs some norm on matrices; all of them induce the entrywise
  -- topology of the statement.
  open scoped Matrix.Norms.Elementwise in
  exact ((hD.fun_add hrem).congr_deriv (add_zero _)).congr_of_eventuallyEq (.of_forall hsplit)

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
  -- Hermite interpolation: a polynomial `p` with the values and derivatives of `f` at the
  -- eigenvalues of `A`, and hence with the same Loewner matrix there.
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq_deriv_eq f hA.eigenvalues
  rw [loewnerMatrix_congr (g := fun x ↦ p.eval x) (fun i ↦ (hp i).1.symm)
    fun i ↦ by rw [Polynomial.deriv, (hp i).2]]
  exact hasDerivAt_cfc_add_smul_of_hasDerivAt_aeval hA hH hf hp (hasDerivAt_aeval_add_smul hA H p)

/-- **The Daleckii–Krein formula at a diagonal matrix.** Let `x : n → ℝ`, let `H` be Hermitian, and
let `f` be differentiable at every `x i`. Then `t ↦ cfc f (diagonal x + t • H)` is differentiable
at `0`, with derivative the Hadamard product `L ⊙ H` of the Loewner matrix `L` of `f` at `x`
with `H`. Unlike `Matrix.IsHermitian.hasDerivAt_cfc_add_smul`, the points `x` are arbitrary rather
than the sorted eigenvalues. -/
theorem hasDerivAt_cfc_diagonal_add_smul {x : n → ℝ} {H : Matrix n n 𝕜} {f : ℝ → ℝ}
    (hH : H.IsHermitian) (hf : ∀ i, DifferentiableAt ℝ f (x i)) :
    HasDerivAt (fun t : ℝ ↦ cfc f (diagonal (RCLike.ofReal ∘ x) + t • H))
      (loewnerMatrix f x ⊙ H) 0 := by
  have hA : (diagonal (RCLike.ofReal ∘ x) : Matrix n n 𝕜).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hspec := spectrum_real_diagonal_ofReal (𝕜 := 𝕜) x
  -- Every eigenvalue of the diagonal matrix is one of the points `x i`.
  have hev (k : n) : ∃ i, x i = hA.eigenvalues k := by
    simpa [hspec] using hA.eigenvalues_mem_spectrum_real k
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq_deriv_eq f x
  rw [loewnerMatrix_congr (g := fun y ↦ p.eval y) (fun i ↦ (hp i).1.symm)
    fun i ↦ by rw [Polynomial.deriv, (hp i).2]]
  refine hasDerivAt_cfc_add_smul_of_hasDerivAt_aeval hA hH ?_ (fun k ↦ ?_)
    (hasDerivAt_aeval_diagonal_add_smul x H p)
  · rw [hspec]
    rintro _ ⟨i, rfl⟩
    exact hf i
  · obtain ⟨i, hi⟩ := hev k
    exact hi ▸ hp i

end TauCeti
