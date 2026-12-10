/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Lyapunov
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# The reachability Gramian and controllability

For a square matrix `A` over `ℝ` or `ℂ`, the unobservable subspace of `(A, C)` is invariant under
the flow `exp (t • A)`, and, since the free output `t ↦ C exp (t A) x` is analytic, it vanishes on
a nonempty open set of real times exactly when `x` is unobservable, that is, `C A ^ k x = 0` for
every `k`. Dually, `(A, B)` is controllable exactly when no nonzero row vector `x` has
`x exp (t A) B = 0` for all `t` in such a set. Here the analyticity enters only through
derivatives: the states whose output vanishes near a time form an `A`-invariant submodule.

For a stable complex matrix `A`, one whose eigenvalues have negative real part, the
*reachability Gramian* `P = ∫₀^∞ exp (t A) B Bᴴ exp (t Aᴴ) dt` is the Lyapunov integral of
`B Bᴴ`. It is positive semidefinite and is the unique solution of `A P + P Aᴴ + B Bᴴ = 0`, and
its quadratic form at `y` is the integral of the squared length of `Bᴴ exp (t Aᴴ) y`, a
continuous function of `t`. Hence `P` is positive definite if and only if `(A, B)` is
controllable. Without stability the integrand need not be integrable, and the Gramian takes the
junk value of `Matrix.lyapunovIntegral`.

## Main definitions

* `Matrix.reachabilityGramian A B`: the Lyapunov integral of `B * Bᴴ`.

## Main results

* `Matrix.exp_smul_mulVec_mem_unobservableSubspace`: the unobservable subspace is invariant under
  `exp (t • A)`.
* `Matrix.mem_unobservableSubspace_iff_forall_mul_exp_smul_mulVec_eq_zero`: `x` is unobservable
  for `(A, C)` if and only if `(C * exp (t • A)) *ᵥ x = 0` for every `t` in a nonempty open set.
* `Matrix.isControllable_iff_forall_vecMul_exp_smul_mul_eq_zero`: `(A, B)` is controllable if
  and only if no nonzero row vector `x` has `x ᵥ* (exp (t • A) * B) = 0` for every `t` in a
  nonempty open set.
* `Matrix.reachabilityGramian_spec`: for stable `A`, the Gramian is positive semidefinite and is
  the unique solution of `A * P + P * Aᴴ + B * Bᴴ = 0`.
* `Matrix.dotProduct_mulVec_reachabilityGramian`: for stable `A`, the quadratic form of the
  Gramian at `y` is the integral of the squared length of `(exp (t • A) * B)ᴴ *ᵥ y`, and
  `Matrix.dotProduct_mulVec_reachabilityGramian_eq_zero_iff`: it vanishes exactly when
  `star y ᵥ* (exp (t • A) * B) = 0` for every `t > 0`.
* `Matrix.posDef_reachabilityGramian_iff`: for stable `A`, the Gramian is positive definite if
  and only if `(A, B)` is controllable.

## References

* P. Benner, S. Gugercin, K. Willcox, *A survey of projection-based model reduction methods for
  parametric dynamical systems*, SIAM Review 57 (2015), 483–531: (3.10), p. 500, and (3.15),
  p. 501.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Theorem 5, p. 109, and Theorem 3, p. 89.
-/

public section

open MeasureTheory NormedSpace Set Filter Topology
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
  -- The states whose free output vanishes on `U - t₀`, an open set containing `0`, form an
  -- `A`-invariant submodule in `ker C` containing `exp (t₀ • A) *ᵥ x`.
  let W : Submodule 𝕜 (n → 𝕜) :=
    { carrier := {y | ∀ s, s + t₀ ∈ U → (C * exp (s • A)) *ᵥ y = 0}
      add_mem' := fun ha hb s hs ↦ by rw [mulVec_add, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ ↦ mulVec_zero _
      smul_mem' := fun c y hy s hs ↦ by rw [mulVec_smul, hy s hs, smul_zero] }
  have hW : W ≤ unobservableSubspace A C := by
    refine le_unobservableSubspace (fun y hy ↦ ?_) (fun y hy s hs ↦ ?_)
    · simpa only [zero_smul, exp_zero, Matrix.mul_one] using hy 0 (by rwa [zero_add])
    -- the output vanishes near `s`, so its derivative there vanishes
    funext i
    have hev : (fun u : ℝ ↦ ((C * exp (u • A)) *ᵥ y) i) =ᶠ[𝓝 s] fun _ ↦ 0 :=
      Filter.eventually_of_mem ((hU.preimage (continuous_id.add continuous_const)).mem_nhds hs)
        fun u hu ↦ congrFun (hy u hu) i
    exact (hasDerivAt_mul_exp_smul_mulVec_apply C A y i s).unique
      ((hasDerivAt_const s (0 : 𝕜)).congr_of_eventuallyEq hev)
  have hy : exp (t₀ • A) *ᵥ x ∈ unobservableSubspace A C := by
    refine hW fun s hs ↦ ?_
    rw [mulVec_mulVec, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left s).smul_right t₀), ← add_smul]
    exact h _ hs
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

/-! ### The reachability Gramian -/

variable {q : Type*} [Fintype q]

/-- The **reachability Gramian** `∫₀^∞ exp (t A) B Bᴴ exp (t Aᴴ) dt` of the pair `(A, B)`, the
Lyapunov integral of `B * Bᴴ`. An entry whose integrand is not integrable on `(0, ∞)` is `0`. -/
noncomputable def reachabilityGramian (A : Matrix n n ℂ) (B : Matrix n q ℂ) : Matrix n n ℂ :=
  lyapunovIntegral A (B * Bᴴ)

/-- The reachability Gramian is the Lyapunov integral of `B * Bᴴ`. -/
theorem reachabilityGramian_def (A : Matrix n n ℂ) (B : Matrix n q ℂ) :
    reachabilityGramian A B = lyapunovIntegral A (B * Bᴴ) :=
  (rfl)

/-- With no inputs, the reachability Gramian is `0`. -/
@[simp]
theorem reachabilityGramian_of_isEmpty [IsEmpty q] (A : Matrix n n ℂ) (B : Matrix n q ℂ) :
    reachabilityGramian A B = 0 := by
  rw [reachabilityGramian_def, Subsingleton.elim B 0, Matrix.zero_mul, lyapunovIntegral_zero_right]

/-- For stable `A`, the reachability Gramian is positive semidefinite and is the unique solution
`P` of the Lyapunov equation `A * P + P * Aᴴ + B * Bᴴ = 0`. -/
theorem reachabilityGramian_spec {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0)
    (B : Matrix n q ℂ) :
    (reachabilityGramian A B).PosSemidef ∧
      A * reachabilityGramian A B + reachabilityGramian A B * Aᴴ + B * Bᴴ = 0 ∧
      ∀ Y, A * Y + Y * Aᴴ + B * Bᴴ = 0 → Y = reachabilityGramian A B :=
  ⟨(posSemidef_self_mul_conjTranspose B).lyapunovIntegral hA, (lyapunovIntegral_spec hA _).2⟩

/-- The integrand of the reachability Gramian, paired with `y` on both sides, is the squared
length `star v ⬝ᵥ v` of `v = (exp (t A) * B)ᴴ *ᵥ y`. -/
private theorem dotProduct_mulVec_lyapunovIntegrand (A : Matrix n n ℂ) (B : Matrix n q ℂ)
    (y : n → ℂ) (t : ℝ) :
    star y ⬝ᵥ ((exp ((t : ℂ) • A) * (B * Bᴴ) * exp ((t : ℂ) • Aᴴ)) *ᵥ y) =
      star ((exp (t • A) * B)ᴴ *ᵥ y) ⬝ᵥ ((exp (t • A) * B)ᴴ *ᵥ y) := by
  rw [exp_smul_mul_mul_exp_smul_conjTranspose, Complex.coe_smul, star_mulVec,
    conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- For stable `A`, the quadratic form of the reachability Gramian at `y` is the integral over
`(0, ∞)` of `star v ⬝ᵥ v`, the squared length of `v = (exp (t A) * B)ᴴ *ᵥ y`. -/
theorem dotProduct_mulVec_reachabilityGramian {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (B : Matrix n q ℂ) (y : n → ℂ) :
    star y ⬝ᵥ (reachabilityGramian A B *ᵥ y) = ∫ t in Ioi (0 : ℝ),
      star ((exp (t • A) * B)ᴴ *ᵥ y) ⬝ᵥ ((exp (t • A) * B)ᴴ *ᵥ y) := by
  rw [reachabilityGramian_def, lyapunovIntegral_def,
    TauCeti.dotProduct_mulVec_integral (lyapunovIntegral_spec hA _).1]
  exact integral_congr_ae (ae_of_all _ (dotProduct_mulVec_lyapunovIntegrand A B y))

/-- For stable `A`, the quadratic form of the reachability Gramian vanishes at `y` if and only if
the row vector `star y ᵥ* (exp (t • A) * B)` vanishes for every `t > 0`. -/
theorem dotProduct_mulVec_reachabilityGramian_eq_zero_iff {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (B : Matrix n q ℂ) (y : n → ℂ) :
    star y ⬝ᵥ (reachabilityGramian A B *ᵥ y) = 0 ↔
      ∀ t ∈ Ioi (0 : ℝ), star y ᵥ* (exp (t • A) * B) = 0 := by
  have hstar (t : ℝ) : star ((exp (t • A) * B)ᴴ *ᵥ y) = star y ᵥ* (exp (t • A) * B) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [dotProduct_mulVec_reachabilityGramian hA]
  refine ⟨fun h t ht ↦ ?_, fun h ↦ setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_⟩
  swap
  · rw [hstar, h t ht, zero_dotProduct]
  -- the integrand `f` is continuous, nonnegative and integrable, with integral `0`
  let v : ℝ → q → ℂ := fun t ↦ (exp (t • A) * B)ᴴ *ᵥ y
  let f : ℝ → ℂ := fun t ↦ star (v t) ⬝ᵥ v t
  have hvc : Continuous v :=
    ((continuous_exp_smul (𝕂 := ℝ) A).matrix_mul
      continuous_const).matrix_conjTranspose.matrix_mulVec continuous_const
  have hfc : Continuous fun t ↦ RCLike.re (f t) :=
    RCLike.continuous_re.comp (hvc.star.dotProduct hvc)
  have hfi : IntegrableOn f (Ioi 0) :=
    (TauCeti.integrable_dotProduct_mulVec (lyapunovIntegral_spec hA (B * Bᴴ)).1 (star y)
      y).congr (ae_of_all _ (dotProduct_mulVec_lyapunovIntegrand A B y))
  have hnn (t : ℝ) := RCLike.nonneg_iff.1 (dotProduct_star_self_nonneg (v t))
  have hae : (fun t ↦ RCLike.re (f t)) =ᵐ[volume.restrict (Ioi 0)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun t ↦ (hnn t).1) hfi.re).1 ?_
    rw [integral_re hfi, h, map_zero]
  have hre := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hfc.continuousOn continuousOn_const ht
  have hft : f t = 0 := RCLike.ext (by simpa using hre) (by simpa using (hnn t).2)
  -- `v t` is `(exp (t • A) * B)ᴴ *ᵥ y` by the definition of `v`
  have hv0 : (exp (t • A) * B)ᴴ *ᵥ y = 0 := dotProduct_star_self_eq_zero.1 hft
  rw [← hstar, hv0, star_zero]

/-- **The reachability Gramian and controllability.** For stable `A`, one whose eigenvalues have
negative real part, the reachability Gramian of `(A, B)` is positive definite if and only if
`(A, B)` is controllable. -/
theorem posDef_reachabilityGramian_iff {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0)
    (B : Matrix n q ℂ) : (reachabilityGramian A B).PosDef ↔ IsControllable A B := by
  have hP := (reachabilityGramian_spec hA B).1
  rw [posDef_iff_dotProduct_mulVec, isControllable_iff_forall_vecMul_exp_smul_mul_eq_zero
    isOpen_Ioi ⟨1, one_pos⟩]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨hP.isHermitian, fun y hy ↦ ?_⟩⟩
  · by_contra hx0
    have hy : star x ≠ 0 := by rwa [ne_eq, star_eq_zero]
    have := (dotProduct_mulVec_reachabilityGramian_eq_zero_iff hA B (star x)).2
      (by rwa [star_star])
    exact (h.2 hy).ne' this
  · refine (hP.dotProduct_mulVec_nonneg y).lt_of_ne' fun h0 ↦ hy ?_
    rw [← star_eq_zero]
    exact h _ ((dotProduct_mulVec_reachabilityGramian_eq_zero_iff hA B y).1 h0)

end Matrix
