/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Lyapunov
public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential.Vanishing
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# The reachability Gramian of a stable system

For a complex state matrix `A : Matrix n n ℂ` and an input matrix `B : Matrix n m ℂ`, describing
the continuous-time system `x' = A x + B u`, the *reachability Gramian* is
`P = ∫₀^∞ exp (t A) B Bᴴ exp (t Aᴴ) dt`, the Lyapunov integral of `B Bᴴ`. When `A` is stable,
that is, every eigenvalue of `A` has negative real part, `P` is positive semidefinite and is the
unique solution of the Lyapunov equation `A P + P Aᴴ + B Bᴴ = 0`.

The quadratic form of `P` at `x` is the integral over `t > 0` of the squared length of the row
vector `xᴴ exp (t A) B`. So `P x = 0` exactly when `xᴴ exp (t A) B` vanishes for every `t > 0`,
and by `ContinuousLinearMap.forall_map_exp_smul_eq_zero_iff` exactly when `xᴴ A ^ k B = 0` for
every `k`, that is, when `x` is orthogonal to the reachable subspace. Hence `P` is positive
definite if and only if `(A, B)` is controllable.

## Main definitions

* `Matrix.reachabilityGramian A B`: the Lyapunov integral of `B * Bᴴ`.

## Main results

* `Matrix.exp_smul_mulVec_mem_unobservableSubspace`: the unobservable subspace is invariant
  under the exponential flow.
* `Matrix.mem_unobservableSubspace_iff_forall_mul_exp_smul_mulVec_eq_zero`: unobservability
  is equivalent to vanishing free output on any nonempty open set of real times.
* `Matrix.isControllable_iff_forall_vecMul_exp_smul_mul_eq_zero`: the dual exponential
  characterization of controllability on a nonempty open set of real times.
* `Matrix.dotProduct_mulVec_reachabilityGramian_eq_zero_iff`: the quadratic form vanishes
  exactly when the corresponding row vector annihilates the exponential input for all `t > 0`.
* `Matrix.reachabilityGramian_spec`: for stable `A`, the Gramian is positive semidefinite and is
  the unique solution of `A P + P Aᴴ + B Bᴴ = 0`.
* `Matrix.dotProduct_mulVec_reachabilityGramian`: for stable `A`, the quadratic form of the
  Gramian at `x` is the integral over `(0, ∞)` of `‖xᴴ exp (t A) B‖²`.
* `Matrix.reachabilityGramian_mulVec_eq_zero_iff`: for stable `A`, `P x = 0` if and only if
  `xᴴ A ^ k B = 0` for every `k`.
* `Matrix.posDef_reachabilityGramian_iff`: for stable `A`, the Gramian is positive definite if
  and only if `(A, B)` is controllable.

## References

* P. Benner, S. Gugercin, K. Willcox, *A survey of projection-based model reduction methods for
  parametric dynamical systems*, SIAM Review 57 (2015), 483–531: (3.10), p. 500, and (3.15),
  p. 501.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Theorem 5, p. 109, for the finite-time Gramian, whose argument
  is followed here on the half-line.
-/

public section

open MeasureTheory NormedSpace Set
open scoped Matrix ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section Exponential

variable {𝕜 p : Type*} [RCLike 𝕜]

/-- The unobservable subspace of `(A, C)` is invariant under the exponential flow
`exp (t • A)`. -/
theorem exp_smul_mulVec_mem_unobservableSubspace {A : Matrix n n 𝕜} {C : Matrix p n 𝕜} (t : ℝ)
    {x : n → 𝕜} (hx : x ∈ unobservableSubspace A C) :
    exp (t • A) *ᵥ x ∈ unobservableSubspace A C := by
  refine exp_mulVec_mem_of_forall_mulVec_mem (fun y hy ↦ ?_) hx
  rw [smul_mulVec]
  exact Submodule.smul_of_tower_mem _ t (mulVec_mem_unobservableSubspace_of_mem hy)

open scoped Matrix.Norms.Operator in
/-- **Unobservability through the exponential.** Let `U` be a nonempty open set of real times,
for instance `(0, ε)` with `ε > 0`. A state `x` lies in the unobservable subspace of `(A, C)`,
that is, `(C * A ^ k) *ᵥ x = 0` for every `k`, if and only if the free output
`(C * exp (t • A)) *ᵥ x` vanishes for every `t ∈ U`. -/
theorem mem_unobservableSubspace_iff_forall_mul_exp_smul_mulVec_eq_zero {A : Matrix n n 𝕜}
    {C : Matrix p n 𝕜} {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) {x : n → 𝕜} :
    x ∈ unobservableSubspace A C ↔ ∀ t ∈ U, (C * exp (t • A)) *ᵥ x = 0 := by
  refine ⟨fun hx t _ ↦ ?_, fun h ↦ ?_⟩
  · rw [← mulVec_mulVec]
    exact mulVec_eq_zero_of_mem_unobservableSubspace
      (exp_smul_mulVec_mem_unobservableSubspace t hx)
  obtain ⟨t₀, ht₀⟩ := hne
  -- On the open set `U - t₀`, which contains `0`, the free output of `exp (t₀ • A) *ᵥ x`
  -- vanishes; each of its entries is a continuous linear functional of `exp (s • A)`, for the
  -- scoped operator norm.
  have hy : exp (t₀ • A) *ᵥ x ∈ unobservableSubspace A C := by
    refine mem_unobservableSubspace.2 fun k ↦ funext fun i ↦ ?_
    have hU' : IsOpen ((· + t₀) ⁻¹' U) := hU.preimage (continuous_id.add continuous_const)
    have h0 : (0 : ℝ) ∈ closure ((· + t₀) ⁻¹' U) :=
      subset_closure (by simpa only [mem_preimage, zero_add] using ht₀)
    have key := ContinuousLinearMap.forall_map_exp_smul_eq_zero_iff (𝕂 := ℝ) (F := 𝕜) (a := A)
      ⟨⟨⟨fun N ↦ ((C * N) *ᵥ (exp (t₀ • A) *ᵥ x)) i, fun N N' ↦ ?_⟩, fun c N ↦ ?_⟩, ?_⟩ hU' h0
    -- linearity and continuity of the entry functional `N ↦ ((C * N) *ᵥ v) i`
    rotate_left
    · rw [Matrix.mul_add, add_mulVec, Pi.add_apply]
    · simp only [Matrix.mul_smul, smul_mulVec, Pi.smul_apply, RingHom.id_apply]
    · fun_prop
    refine (key.1 fun s hs ↦ ?_) k
    have hs' : ((C * exp (s • A)) *ᵥ (exp (t₀ • A) *ᵥ x)) i = 0 := by
      rw [mulVec_mulVec, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl A).smul_left s).smul_right t₀), ← add_smul, h _ hs, Pi.zero_apply]
    -- `key` elaborates `exp (s • A)` with the scoped operator-norm instances, which agree
    -- definitionally with the default topology and module structure on matrices
    exact hs'
  have hx := exp_smul_mulVec_mem_unobservableSubspace (-t₀) hy
  rwa [mulVec_mulVec, neg_smul, Matrix.exp_neg_mul_exp, one_mulVec] at hx

/-- **Controllability through the exponential.** Let `U` be a nonempty open set of real times.
The pair `(A, B)` is controllable if and only if the only row vector `x` with
`x ᵥ* (exp (t • A) * B) = 0` for every `t ∈ U` is `x = 0`. -/
theorem isControllable_iff_forall_vecMul_exp_smul_mul_eq_zero {q : Type*} [Fintype q]
    {A : Matrix n n 𝕜} {B : Matrix n q 𝕜} {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    IsControllable A B ↔ ∀ x : n → 𝕜, (∀ t ∈ U, x ᵥ* (exp (t • A) * B) = 0) → x = 0 := by
  rw [← transpose_transpose A, ← transpose_transpose B,
    ← isObservable_iff_isControllable_transpose, isObservable_iff, Submodule.eq_bot_iff]
  refine forall_congr' fun x ↦ imp_congr_left ?_
  rw [mem_unobservableSubspace_iff_forall_mul_exp_smul_mulVec_eq_zero hU hne]
  refine forall₂_congr fun t _ ↦ ?_
  rw [transpose_transpose, transpose_transpose, ← mulVec_transpose, transpose_mul,
    ← exp_transpose, transpose_smul]

end Exponential

variable {m : Type*} [Fintype m]

/-- The **reachability Gramian** `∫₀^∞ exp (t A) * B * Bᴴ * exp (t Aᴴ) dt` of the pair `(A, B)`,
the Lyapunov integral of `B * Bᴴ`. An entry whose integrand is not integrable on `(0, ∞)` is
`0`. -/
noncomputable def reachabilityGramian (A : Matrix n n ℂ) (B : Matrix n m ℂ) : Matrix n n ℂ :=
  lyapunovIntegral A (B * Bᴴ)

/-- The reachability Gramian is the Lyapunov integral of `B * Bᴴ`. -/
theorem reachabilityGramian_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    reachabilityGramian A B = lyapunovIntegral A (B * Bᴴ) :=
  (rfl)

/-- With no inputs, the reachability Gramian is `0`. -/
@[simp]
theorem reachabilityGramian_of_isEmpty [IsEmpty m] (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    reachabilityGramian A B = 0 := by
  rw [reachabilityGramian_def, Subsingleton.elim B 0, Matrix.zero_mul, lyapunovIntegral_zero_right]

/-- For stable `A` the reachability Gramian is positive semidefinite and is the unique solution
of the Lyapunov equation `A P + P Aᴴ + B Bᴴ = 0`. -/
theorem reachabilityGramian_spec {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0)
    (B : Matrix n m ℂ) :
    (reachabilityGramian A B).PosSemidef ∧
      A * reachabilityGramian A B + reachabilityGramian A B * Aᴴ + B * Bᴴ = 0 ∧
      ∀ Y, A * Y + Y * Aᴴ + B * Bᴴ = 0 → Y = reachabilityGramian A B :=
  ⟨(posSemidef_self_mul_conjTranspose B).lyapunovIntegral hA,
    (lyapunovIntegral_spec hA _).2⟩

/-- The integrand of the reachability Gramian is `G * Gᴴ` with `G = exp (t A) * B`, so its
quadratic form at `x` is `v ⬝ᵥ star v` for the row vector `v = xᴴ exp (t A) B`. -/
private theorem dotProduct_mulVec_exp_smul_mul_mul_exp_smul (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (x : n → ℂ) (t : ℝ) :
    star x ⬝ᵥ ((exp ((t : ℂ) • A) * (B * Bᴴ) * exp ((t : ℂ) • Aᴴ)) *ᵥ x) =
      (star x ᵥ* (exp ((t : ℂ) • A) * B)) ⬝ᵥ star (star x ᵥ* (exp ((t : ℂ) • A) * B)) := by
  have hG : exp ((t : ℂ) • A) * (B * Bᴴ) * (exp ((t : ℂ) • A))ᴴ =
      exp ((t : ℂ) • A) * B * (exp ((t : ℂ) • A) * B)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [exp_smul_mul_mul_exp_smul_conjTranspose, hG, ← mulVec_mulVec, dotProduct_mulVec,
    star_vecMul, star_star]

/-- For stable `A`, the quadratic form of the reachability Gramian at `x` is the integral over
`(0, ∞)` of the squared Euclidean length `v ⬝ᵥ star v` of the row vector
`v = xᴴ exp (t A) B`. -/
theorem dotProduct_mulVec_reachabilityGramian {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (B : Matrix n m ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (reachabilityGramian A B *ᵥ x) = ∫ t in Ioi (0 : ℝ),
      (star x ᵥ* (exp ((t : ℂ) • A) * B)) ⬝ᵥ star (star x ᵥ* (exp ((t : ℂ) • A) * B)) := by
  rw [reachabilityGramian_def, lyapunovIntegral_def,
    TauCeti.dotProduct_mulVec_integral (lyapunovIntegral_spec hA _).1]
  simp only [dotProduct_mulVec_exp_smul_mul_mul_exp_smul]

open scoped Matrix.Norms.Operator in
/-- For stable `A`, the kernel of the reachability Gramian consists of the vectors `x` orthogonal
to every column of every `A ^ k * B`, that is, with `xᴴ A ^ k B = 0` for all `k`. -/
theorem reachabilityGramian_mulVec_eq_zero_iff {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (B : Matrix n m ℂ) (x : n → ℂ) :
    reachabilityGramian A B *ᵥ x = 0 ↔ ∀ k : ℕ, star x ᵥ* (A ^ k * B) = 0 := by
  -- The continuous linear functional `N ↦ xᴴ N B`, for the scoped operator norm, which makes the
  -- matrices a Banach algebra so that `t ↦ exp (t • A)` can be differentiated.
  let ℓ : Matrix n n ℂ →L[ℝ] (m → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun N ↦ star x ᵥ* (N * B)
      map_add' := fun N N' ↦ by rw [Matrix.add_mul, vecMul_add]
      map_smul' := fun c N ↦ by rw [Matrix.smul_mul, vecMul_smul, RingHom.id_apply] }
  have hℓ (t : ℝ) : star x ᵥ* (exp ((t : ℂ) • A) * B) = ℓ (exp (t • A)) := by
    simp only [ℓ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Complex.coe_smul]
  -- The quadratic form of the integrand is the real function `f t = ∑ᵢ ‖ℓ (exp (t • A)) i‖²`.
  have hsq (w : m → ℂ) : w ⬝ᵥ star w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, RCLike.mul_conj]
  have hzero (w : m → ℂ) : ∑ i, ‖w i‖ ^ 2 = 0 ↔ w = 0 := by
    rw [← Complex.ofReal_eq_zero, ← hsq, dotProduct_self_star_eq_zero]
  have hfc : Continuous fun t : ℝ ↦ ∑ i, ‖ℓ (exp (t • A)) i‖ ^ 2 := by
    have hc := ℓ.continuous.comp (differentiable_exp_smul_const ℝ A).continuous
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hc).norm.pow 2
  have hfi : IntegrableOn (fun t : ℝ ↦ ∑ i, ‖ℓ (exp (t • A)) i‖ ^ 2) (Ioi 0) := by
    refine (TauCeti.integrable_dotProduct_mulVec (lyapunovIntegral_spec hA (B * Bᴴ)).1
      (star x) x).re.congr (ae_of_all _ fun t ↦ ?_)
    simp only [dotProduct_mulVec_exp_smul_mul_mul_exp_smul, hℓ, hsq, RCLike.re_to_complex,
      Complex.ofReal_re]
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact mem_Ici.2 le_rfl
  rw [← (reachabilityGramian_spec hA B).1.dotProduct_mulVec_zero_iff,
    dotProduct_mulVec_reachabilityGramian hA]
  simp only [hℓ, hsq]
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun t ↦ by positivity) hfi]
  -- `xᴴ A ^ k B` is `ℓ (A ^ k)`, so the right side is the vanishing of `ℓ` along `exp (t • A)`.
  refine Iff.trans ?_ (ℓ.forall_map_exp_smul_eq_zero_iff isOpen_Ioi h0)
  refine ⟨fun h t ht ↦ (hzero _).1 ?_, fun h ↦ ?_⟩
  · exact Measure.eqOn_open_of_ae_eq h isOpen_Ioi hfc.continuousOn continuousOn_const ht
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ (hzero _).2 (h t ht))

/-- For stable `A`, the quadratic form of the reachability Gramian vanishes at `y` if and only if
the row vector `star y ᵥ* (exp (t • A) * B)` vanishes for every `t > 0`. -/
theorem dotProduct_mulVec_reachabilityGramian_eq_zero_iff {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (B : Matrix n m ℂ) (y : n → ℂ) :
    star y ⬝ᵥ (reachabilityGramian A B *ᵥ y) = 0 ↔
      ∀ t ∈ Ioi (0 : ℝ), star y ᵥ* (exp (t • A) * B) = 0 := by
  rw [(reachabilityGramian_spec hA B).1.dotProduct_mulVec_zero_iff,
    reachabilityGramian_mulVec_eq_zero_iff hA]
  have h := mem_unobservableSubspace_iff_forall_mul_exp_smul_mulVec_eq_zero
    (A := Aᵀ) (C := Bᵀ) (x := star y) isOpen_Ioi ⟨1, one_pos⟩
  simpa only [mem_unobservableSubspace, ← transpose_pow, ← transpose_mul,
    mulVec_transpose, ← transpose_smul, exp_transpose, Complex.coe_smul] using h

/-- **The Gramian criterion for controllability.** For stable `A`, the reachability Gramian is
positive definite if and only if `(A, B)` is controllable. -/
theorem posDef_reachabilityGramian_iff {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0)
    (B : Matrix n m ℂ) : (reachabilityGramian A B).PosDef ↔ IsControllable A B := by
  rw [(reachabilityGramian_spec hA B).1.posDef_iff_mulVec_injective,
    isControllable_iff_forall_vecMul_pow_mul_eq_zero]
  refine ⟨fun hinj w hw ↦ star_eq_zero.1 (hinj ?_), fun h x y hxy ↦ ?_⟩
  · rw [(reachabilityGramian_mulVec_eq_zero_iff hA B (star w)).2 (by simpa using hw),
      mulVec_zero]
  · rw [← sub_eq_zero, ← star_eq_zero]
    refine h _ ((reachabilityGramian_mulVec_eq_zero_iff hA B _).1 ?_)
    rw [mulVec_sub, hxy, sub_self]

end Matrix
