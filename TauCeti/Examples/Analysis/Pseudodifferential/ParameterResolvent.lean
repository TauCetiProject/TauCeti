/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Homogeneous
public import TauCeti.Analysis.Sobolev.Circle.SpectralPower
public import TauCeti.Order.Northcott.Prod

/-!
# Examples: the resolvent symbol of the Laplacian and the shifted Laplacian of a product

These examples test the conventions of the strongly parameter-dependent symbols
(`TauCeti.ParameterSymbol`) used for the resolvent `(A - λ)⁻¹` of an elliptic operator, and the
eigenvalue count behind the spectral theory of product connection Laplacians. Each pins down a
condition that a careless construction would get wrong.

**The principal resolvent symbol** `(‖ξ‖² - λ)⁻¹`, the inverse of the symbol of `-Δ - λ`
(`TauCeti.ParameterSymbol.shiftedLaplacian` with shift `0`), on a set `Λ` of spectral parameters
on which that symbol is elliptic with parameter:

* It is quasi-homogeneous of degree `-2` under `(ξ, λ) ↦ (t ξ, t² λ)`: scaling `(ξ, λ)` by
  `(2, 4)` multiplies it by `1 / 4` (`coefficient_inverse_shiftedLaplacian_zero_two_smul`).
* On `ℝⁿ`, `n ≠ 0`, with `V ≠ 0`, a spectral parameter `r ≥ s` on the real axis, a point of the
  spectrum `[s, ∞)` of `s - Δ`, cannot be in `Λ`: there the symbol `(s + ‖ξ‖²) - r` vanishes at
  the frequencies with `‖ξ‖² = r - s`, so it is not elliptic with parameter
  (`not_isElliptic_shiftedLaplacian_of_le`). The construction excludes `r` rather than assigning
  the symbol a fictitious inverse there.
* At the frequency `ξ = 0` it is `(-λ)⁻¹`: `1` at `λ = -1` and `1 / 2` at `λ = -2`
  (`coefficient_inverse_shiftedLaplacian_zero_zero_neg_one`,
  `coefficient_inverse_shiftedLaplacian_zero_zero_neg_two`). These low-frequency values come from
  the spectral parameter alone: the parameter-free symbol `‖ξ‖²` vanishes at `ξ = 0`, so it has no
  inverse there (`not_isInvertible_normSq_zero_smul_id`), and replacing `‖ξ‖² - λ` by `‖ξ‖²` would
  lose them. The open half plane `Re λ < -1 / 2` is such a set `Λ`, and it contains `-1` and `-2`
  (`isElliptic_shiftedLaplacian_zero_halfPlane`).

**The shifted Laplacian of a product of circles.** On the circle of length `2π`, `L = 1 - ∂²`
(`TauCeti.CircleSobolev.oneAddLaplacian`) has the eigenvalue `1 + k²` at the Fourier mode `e^{ikx}`
(`oneAddLaplacian_two_pi_single`). On a product of two circles the connection Laplacian `∇*∇` is
`∇₁*∇₁ ⊗ 1 + 1 ⊗ ∇₂*∇₂`, so `1 + ∇*∇ = L₁ ⊗ 1 + 1 ⊗ L₂ - 1`, with eigenvalue
`(1 + k²) + (1 + l²) - 1 = 1 + k² + l²` at the mode `(k, l)`:

* at `(k, l) = (1, 2)` it is `2 + 5 - 1 = 6`, not the eigenvalue `7` of `L₁ ⊗ 1 + 1 ⊗ L₂`, from
  the eigenvalues `2` and `5` of `L` at the modes `1` and `2`
  (`oneAddLaplacian_two_pi_single_one_two`);
* only finitely many pairs `(k, l)` have `1 + k² + l² ≤ R²` (`finite_setOf_one_add_sq_add_sq_le`),
  as the eigenvalues `1 + k² ≥ 1` of each factor have finite sublevel sets
  (`northcott_one_add_sq`, combined by `Northcott.prod_add`).

The eigenvalues `1, 1/√2, 1/√5` of `L^(-1/2)` at `k = 0, 1, 2` are
`TauCeti.CircleSobolev.negPow_one_half_oneAddLaplacian_two_pi_single_zero_one_two`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

open Real

namespace TauCeti.ParameterResolventExample

/-! ### The principal resolvent symbol -/

section Resolvent

open ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-- **The resolvent symbol has degree `-2`.** Scaling the frequency by `2` and the spectral
parameter by `4 = 2²` multiplies the principal resolvent symbol `(‖ξ‖² - λ)⁻¹` by `1 / 4`. -/
theorem coefficient_inverse_shiftedLaplacian_zero_two_smul [CompleteSpace V]
    (h : (shiftedLaplacian V 0 : ParameterSymbol n Λ V V 2).IsElliptic) (x ξ : CoordinateSpace n)
    {z : ℂ} (hz : z ∈ Λ) (hz' : (4 : ℝ) • z ∈ Λ) :
    ((shiftedLaplacian V 0).inverse h).coefficient ((x, (2 : ℝ) • ξ), (4 : ℝ) • z) =
      (1 / 4 : ℝ) • ((shiftedLaplacian V 0).inverse h).coefficient ((x, ξ), z) := by
  have h4 : ((2 : ℝ) ^ 2 : ℝ) = 4 := by norm_num
  have hq := isQuasiHomogeneous_iff.1 (isQuasiHomogeneous_shiftedLaplacian_zero.inverse h) x ξ z
    hz 2 two_pos (by rwa [h4])
  rw [h4] at hq
  rw [hq, Real.rpow_neg zero_le_two, Real.rpow_two]
  norm_num

/-- **The positive real spectrum is excluded.** If the set `Λ` of spectral parameters contains a
real number `r ≥ s`, a point of the spectrum `[s, ∞)` of `s - Δ` on `ℝⁿ`, `n ≠ 0`, then the
symbol `(s + ‖ξ‖²) - λ` of `s - Δ - λ` is not elliptic with parameter on `Λ`: it vanishes at
`λ = r` and the frequencies with `‖ξ‖² = r - s`. -/
theorem not_isElliptic_shiftedLaplacian_of_le [Nontrivial V] (hn : n ≠ 0) {s r : ℝ}
    (hsr : s ≤ r) (hr : (r : ℂ) ∈ Λ) :
    ¬(shiftedLaplacian V s : ParameterSymbol n Λ V V 2).IsElliptic := by
  intro h
  -- A frequency `ξ` with `‖ξ‖² = r - s`.
  set ξ : CoordinateSpace n := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ √(r - s)
  have hξ : ‖ξ‖ ^ 2 = r - s := by
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 hsr)]
  have hinv := h.isInvertible 0 ξ r hr
  rw [coefficient_shiftedLaplacian s 0 ξ hr, hξ, add_sub_cancel, sub_self, zero_smul,
    ContinuousLinearMap.isInvertible_zero_iff] at hinv
  exact not_subsingleton V hinv.1

/-- At the frequency `ξ = 0` the principal resolvent symbol is `(-λ)⁻¹`. -/
theorem coefficient_inverse_shiftedLaplacian_zero_zero [CompleteSpace V]
    (h : (shiftedLaplacian V 0 : ParameterSymbol n Λ V V 2).IsElliptic) (x : CoordinateSpace n)
    {z : ℂ} (hz : z ∈ Λ) :
    ((shiftedLaplacian V 0).inverse h).coefficient ((x, 0), z) =
      (-z)⁻¹ • ContinuousLinearMap.id ℂ V := by
  rw [coefficient_inverse_shiftedLaplacian h x 0 hz]
  simp

/-- **The low-frequency value at `λ = -1`.** At `ξ = 0` and `λ = -1` the principal resolvent
symbol is the identity. -/
theorem coefficient_inverse_shiftedLaplacian_zero_zero_neg_one [CompleteSpace V]
    (h : (shiftedLaplacian V 0 : ParameterSymbol n Λ V V 2).IsElliptic) (x : CoordinateSpace n)
    (hΛ : (-1 : ℂ) ∈ Λ) :
    ((shiftedLaplacian V 0).inverse h).coefficient ((x, 0), -1) = ContinuousLinearMap.id ℂ V := by
  rw [coefficient_inverse_shiftedLaplacian_zero_zero h x hΛ]
  simp

/-- **The low-frequency value at `λ = -2`.** At `ξ = 0` and `λ = -2` the principal resolvent
symbol is `1 / 2` times the identity. -/
theorem coefficient_inverse_shiftedLaplacian_zero_zero_neg_two [CompleteSpace V]
    (h : (shiftedLaplacian V 0 : ParameterSymbol n Λ V V 2).IsElliptic) (x : CoordinateSpace n)
    (hΛ : (-2 : ℂ) ∈ Λ) :
    ((shiftedLaplacian V 0).inverse h).coefficient ((x, 0), -2) =
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ V := by
  rw [coefficient_inverse_shiftedLaplacian_zero_zero h x hΛ]
  norm_num

/-- The parameter-free symbol `‖ξ‖² • id` of `-Δ` vanishes at `ξ = 0`, so it is not invertible
there: the low-frequency values of the resolvent symbol come from the spectral parameter. -/
theorem not_isInvertible_normSq_zero_smul_id [Nontrivial V] :
    ¬((((‖(0 : CoordinateSpace n)‖ ^ 2 : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ V).IsInvertible := by
  rw [norm_zero, sq, mul_zero, Complex.ofReal_zero, zero_smul,
    ContinuousLinearMap.isInvertible_zero_iff]
  exact fun h ↦ not_subsingleton V h.1

/-- The open half plane `Re λ < -1 / 2` of spectral parameters. It contains `-1` and `-2`. -/
def halfPlane : TopologicalSpace.Opens ℂ :=
  ⟨{z | z.re < -1 / 2}, isOpen_lt Complex.continuous_re continuous_const⟩

/-- On the half plane `Re λ < -1 / 2` the symbol `‖ξ‖² - λ` of `-Δ - λ` is elliptic with
parameter, and this half plane contains the spectral parameters `-1` and `-2` of the
low-frequency checks. -/
theorem isElliptic_shiftedLaplacian_zero_halfPlane :
    (shiftedLaplacian V 0 : ParameterSymbol n halfPlane V V 2).IsElliptic ∧
      (-1 : ℂ) ∈ halfPlane ∧ (-2 : ℂ) ∈ halfPlane := by
  refine ⟨isElliptic_shiftedLaplacian_of_re_le (δ := 1 / 2) (by norm_num) fun z hz ↦ ?_, ?_, ?_⟩
  · have hz' : z.re < -1 / 2 := hz
    linarith
  · change (-1 : ℂ).re < -1 / 2
    norm_num
  · change (-2 : ℂ).re < -1 / 2
    norm_num

end Resolvent

/-! ### The shifted Laplacian of a product of circles -/

section Product

open CircleSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- On the circle of length `2π`, `L = 1 - ∂²` multiplies the Fourier monomial `x e^{ikx}` by
`1 + k²`. -/
theorem oneAddLaplacian_two_pi_single (k : ℤ) (x : F) :
    oneAddLaplacian F (2 * π) ⟨single k x, single_mem_domain_oneAddLaplacian k x⟩ =
      ((1 + (k : ℝ) ^ 2 : ℝ) : ℂ) • single k x := by
  rw [oneAddLaplacian_single, mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- **The eigenvalues at the modes `1` and `2`.** On the circle of length `2π`, `L = 1 - ∂²` has
the eigenvalues `2` and `5` at the Fourier modes `k = 1` and `k = 2`. At the mode `(1, 2)` of a
product of two such circles, `1 + ∇*∇ = L₁ ⊗ 1 + 1 ⊗ L₂ - 1` therefore has the eigenvalue
`2 + 5 - 1 = 6`, not the eigenvalue `7` of `L₁ ⊗ 1 + 1 ⊗ L₂`. -/
theorem oneAddLaplacian_two_pi_single_one_two (x : F) :
    oneAddLaplacian F (2 * π) ⟨single 1 x, single_mem_domain_oneAddLaplacian 1 x⟩ =
        (2 : ℂ) • single 1 x ∧
      oneAddLaplacian F (2 * π) ⟨single 2 x, single_mem_domain_oneAddLaplacian 2 x⟩ =
        (5 : ℂ) • single 2 x := by
  refine ⟨?_, ?_⟩ <;> rw [oneAddLaplacian_two_pi_single] <;> norm_num

/-- The eigenvalues `1 + k²` of `1 - ∂²` on the circle of length `2π` have finite sublevel sets:
only finitely many `k` have `1 + k² ≤ b`. -/
theorem northcott_one_add_sq : Northcott fun k : ℤ ↦ 1 + (k : ℝ) ^ 2 where
  finite_le b := by
    -- `|k| ≤ k² ≤ b`, so `k` lies in `[-⌈b⌉, ⌈b⌉]`.
    refine (Set.finite_Icc (-⌈b⌉) ⌈b⌉).subset fun k (hk : 1 + (k : ℝ) ^ 2 ≤ b) ↦ ?_
    have habs : |(k : ℝ)| ≤ ⌈b⌉ := by
      have h1 : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
        rw [← sq_abs]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have : (1 : ℝ) ≤ |(k : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast Int.one_le_abs hk0
          nlinarith
      linarith [Int.le_ceil b]
    rw [← Int.cast_abs] at habs
    exact abs_le.1 (by exact_mod_cast habs)

/-- **Finitely many product modes below every level.** Only finitely many integer pairs
`(k, l)` have `1 + k² + l² ≤ R²`, the eigenvalue of `1 + ∇*∇` on a product of two circles of
length `2π` at the mode `(k, l)` being `1 + k² + l²`. -/
theorem finite_setOf_one_add_sq_add_sq_le (R : ℝ) :
    {p : ℤ × ℤ | 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2}.Finite := by
  have := northcott_one_add_sq
  refine ((Northcott.prod_add (fun k : ℤ ↦ 1 + (k : ℝ) ^ 2)
    fun k : ℤ ↦ 1 + (k : ℝ) ^ 2).finite_le (R ^ 2 + 1)).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp ⊢
  linarith

end Product

end TauCeti.ParameterResolventExample
