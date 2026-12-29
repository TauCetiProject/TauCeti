/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# The `q`-expansions of theta series

Let `L` be a discrete subgroup of a finite-dimensional real normed space `E` and `γ : E`. Grouping
the terms of the theta series `θ_{γ+L}(τ) = ∑_{v ∈ L} exp (π i ‖γ + v‖² τ)` by the squared norm
`‖γ + v‖²` writes it as a power series in a `q`-parameter, with the representation numbers
`r_{γ+L}(t) = #{v ∈ L | ‖γ + v‖² = t}` (`ZLattice.cosetRepresentationNumber`) as coefficients.
This needs the squared norms to lie in a discrete progression: if `h ‖γ + v‖² ∈ 2ℤ` for every
`v ∈ L`, for some `h > 0`, then with `q_h = exp (2 π i τ / h)`
`θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / h) q_h^m`,
since the term of `v` is `q_h^m` for `m = h ‖γ + v‖² / 2`, and the vectors with a given `m` form
the finite shell of squared norm `2m / h`. By uniqueness of `q`-expansion coefficients, the
coefficients of `qExpansion h (θ_{γ+L})` are these representation numbers.

The three cases of interest are the following.

* For an **even** lattice `L` (`h = 1`), in `q = exp (2 π i τ)`,
  `Θ_L(τ) = ∑_{m ≥ 0} r_L(2m) q^m`: the `m`-th coefficient counts the vectors of half-norm `m`.
  This is the expansion compared with the `q`-expansions of `E₄`, `Δ` and the other level-one
  modular forms.
* For an **integral** lattice `L` (`h = 2`), in `q^{1/2} = exp (π i τ)`,
  `Θ_L(τ) = ∑_{m ≥ 0} r_L(m) q^{m/2}`, the shape of the expansion of `jacobiTheta`.
* For an even lattice `L`, `γ ∈ L^∨` and a positive multiple `N` of `level L` (in particular
  `N = level L` when `L` is a full lattice), in `q_N = exp (2 π i τ / N)`,
  `θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / N) q_N^m`, and on the discriminant group `A_L`,
  `θ_δ(τ) = ∑_{m ≥ 0} r_δ(2m / N) q_N^m`. For an even full lattice, the coefficient of `q_N^m`
  vanishes unless `m mod N` maps to `q_L(δ)` under `ZMod.toRatAddCircle N`
  (`ZLattice.IsEven.qExpansion_level_thetaCoset_coeff_eq_zero`,
  `ZLattice.IsEven.qExpansion_level_thetaCosetClass_coeff_eq_zero`). This support condition
  describes the expansion at the cusp `∞` only; the analysis at the other cusps also needs the
  theta transformation formulas.

## Main statements

* `ZLattice.analyticAt_cuspFunction_thetaCoset`: when `h ‖γ + v‖² ∈ 2ℤ` for all `v ∈ L`, the cusp
  function of `θ_{γ+L}` in `q_h` is analytic at `0`.
* `ZLattice.hasSum_thetaCoset_qParam`, `ZLattice.qExpansion_thetaCoset_coeff`: the expansion
  of `θ_{γ+L}` in `q_h` when `h ‖γ + v‖² ∈ 2ℤ` for all `v ∈ L`, and its coefficients.
* `ZLattice.IsEven.hasSum_thetaSeries_qParam`, `ZLattice.IsEven.qExpansion_thetaSeries_coeff`:
  `Θ_L = ∑ r_L(2m) q^m` for even `L`.
* `ZLattice.IsIntegral.hasSum_thetaSeries_qParam_two`,
  `ZLattice.IsIntegral.qExpansion_two_thetaSeries_coeff`: `Θ_L = ∑ r_L(m) q^{m/2}` for integral
  `L`.
* `ZLattice.IsEven.hasSum_thetaCoset_qParam`, `ZLattice.IsEven.qExpansion_thetaCoset_coeff`,
  `ZLattice.IsEven.hasSum_thetaCoset_level_qParam`,
  `ZLattice.IsEven.qExpansion_level_thetaCoset_coeff`: `θ_{γ+L} = ∑ r_{γ+L}(2m / N) q_N^m` for
  even `L` and `γ ∈ L^∨`, including at `N = level L` and on `DiscriminantGroup L`.
* `ZLattice.IsEven.qExpansion_thetaCoset_coeff_eq_zero`,
  `ZLattice.IsEven.qExpansion_level_thetaCoset_coeff_eq_zero`,
  `ZLattice.IsEven.qExpansion_level_thetaCosetClass_coeff_eq_zero`: that coefficient vanishes
  outside the residue class of `q_L(γ)` modulo `N`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Ch. VII §6.
* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2013, Chapter 3.
-/

public section

open Complex Function
open UpperHalfPlane (cuspFunction qExpansion ofComplex)
open scoped Real UpperHalfPlane

namespace ZLattice

section Normed

variable {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E} {γ : E} {h : ℝ}

/-- The squared norms of an even lattice satisfy the hypothesis of the expansion in
`q = exp (2 π i τ)`. -/
private theorem IsEven.exists_one_mul_norm_zero_add_sq_eq (hL : IsEven L) {v : E} (hv : v ∈ L) :
    ∃ m : ℤ, 1 * ‖0 + v‖ ^ 2 = 2 * m := by
  obtain ⟨m, hm⟩ := isEven_iff.mp hL v hv
  exact ⟨m, by rw [zero_add, one_mul, hm]⟩

/-- If the numbers `h ‖γ + v‖²` are even integers for `v ∈ L`, with `h ≥ 0`, then they are `2 g v`
for natural numbers `g v`. -/
private theorem exists_nat_mul_norm_add_sq_eq (hh : 0 ≤ h)
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) :
    ∃ g : L → ℕ, ∀ v : L, h * ‖γ + (v : E)‖ ^ 2 = 2 * g v := by
  refine Classical.axiomOfChoice (r := fun (v : L) (n : ℕ) ↦ h * ‖γ + (v : E)‖ ^ 2 = 2 * n)
    fun v ↦ ?_
  obtain ⟨m, hm⟩ := hnorm v v.property
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ 2 * m := hm ▸ by positivity
    exact_mod_cast (by linarith : (0 : ℝ) ≤ m)
  lift m to ℕ using hm0
  exact ⟨m, by exact_mod_cast hm⟩

/-- If `h ‖γ + v‖² ∈ 2ℤ` for every `v ∈ L`, then the cusp function of `θ_{γ+L}` in
`q_h = exp (2 π i τ / h)` is analytic at `q_h = 0`. -/
theorem analyticAt_cuspFunction_thetaCoset
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) :
    AnalyticAt ℂ (cuspFunction h (thetaCoset L γ)) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · exact analyticAt_const.congr
      (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos hh _).symm
  by_cases hs : ∃ y : ℝ, 0 < y ∧ Summable fun v : L ↦ Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)
  swap
  · rw [thetaCoset_eq_zero_of_forall_not_summable L γ fun y hy hy' ↦ hs ⟨y, hy, hy'⟩,
      Pi.zero_def, TauCeti.UpperHalfPlane.cuspFunction_const]
    exact analyticAt_const
  obtain ⟨y, -, hs⟩ := hs
  obtain ⟨g, hg⟩ := exists_nat_mul_norm_add_sq_eq hh.le hnorm
  -- `θ_{γ+L}` is `∑_v q ^ g v` at `q = q_h`, which converges for `‖q‖ < exp (-2 π y / h)`.
  have hθ : thetaCoset L γ = fun τ : ℍ ↦ ∑' v : L, Periodic.qParam h τ ^ g v := by
    funext τ
    rw [thetaCoset_apply]
    refine tsum_congr fun v ↦ ?_
    rw [TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_zpow hh.ne' (m := g v)
      (by exact_mod_cast hg v), zpow_natCast]
  rw [hθ]
  refine TauCeti.UpperHalfPlane.analyticAt_cuspFunction_comp_qParam h
    (ψ := fun q ↦ ∑' v : L, q ^ g v) ?_
  refine DifferentiableOn.analyticAt (differentiableOn_tsum_of_summable_norm hs
    (fun v ↦ by fun_prop) Metric.isOpen_ball fun v q hq ↦ ?_)
    (Metric.ball_mem_nhds 0 (Real.exp_pos (-(2 * π * y / h))))
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg q) (mem_ball_zero_iff.mp hq).le _).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp
  linear_combination y * hg v

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [DiscreteTopology L] in
/-- **The `q`-expansion of a coset theta series.** If `h ‖γ + v‖² ∈ 2ℤ` for every `v ∈ L`, with
`h > 0`, then `θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / h) q_h^m` with `q_h = exp (2 π i τ / h)`. -/
theorem hasSum_thetaCoset_qParam (hh : 0 < h)
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (cosetRepresentationNumber L γ (2 * m / h) : ℂ) •
      Periodic.qParam h τ ^ m) (thetaCoset L γ τ) := by
  -- The term of index `v` is `q_h ^ g v`, where `g v = h ‖γ + v‖² / 2 ∈ ℕ`.
  obtain ⟨g, hg⟩ := exists_nat_mul_norm_add_sq_eq hh.le hnorm
  -- Group the terms by the value of `g`; the fibre of `g` over `m` is the shell of `2m / h`.
  have hfib (m : ℕ) : Subtype.val '' (g ⁻¹' {m}) = cosetShell L γ (2 * m / h) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, mem_cosetShell]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.property, ?_⟩
      rw [eq_div_iff hh.ne', mul_comm, hg v, hv]
    · rintro ⟨hx, hxt⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have h2 : (2 : ℝ) * g ⟨x, hx⟩ = 2 * m := by
        rw [← hg, hxt, mul_div_cancel₀ _ hh.ne']
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : ℝ) ≠ 0) h2 :)
  rw [thetaCoset_apply]
  refine ((summable_thetaCoset L γ τ).hasSum.tsum_fiberwise g).congr_fun fun m ↦ ?_
  rw [tsum_congr (fun v : g ⁻¹' {m} ↦ ?_), tsum_const, cosetRepresentationNumber_def,
    ← hfib, Set.ncard_image_of_injective _ Subtype.val_injective, Nat.card_coe_set_eq,
    ← Nat.cast_smul_eq_nsmul ℂ]
  rw [TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_zpow hh.ne' (m := g v) (by exact_mod_cast hg v),
    zpow_natCast, Set.mem_singleton_iff.mp v.property]

variable [DiscreteTopology L] in
/-- The coefficients of the `q`-expansion of a coset theta series: if `h ‖γ + v‖² ∈ 2ℤ` for every
`v ∈ L`, with `h > 0`, the `m`-th coefficient of the expansion of `θ_{γ+L}` in
`q_h = exp (2 π i τ / h)` is `r_{γ+L}(2m / h)`. -/
theorem qExpansion_thetaCoset_coeff (hh : 0 < h)
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) (m : ℕ) :
    (qExpansion h (thetaCoset L γ)).coeff m = cosetRepresentationNumber L γ (2 * m / h) :=
  (UpperHalfPlane.qExpansion_coeff_unique hh (analyticAt_cuspFunction_thetaCoset hnorm)
    (hasSum_thetaCoset_qParam hh hnorm) m).symm

/-! ### Even lattices -/

namespace IsEven

/-- The `q`-expansion of the theta series of an even lattice: in `q = exp (2 π i τ)`,
`Θ_L(τ) = ∑_{m ≥ 0} r_L(2m) q^m`, where `r_L(2m)` is the number of vectors of half-norm `m`. -/
theorem hasSum_thetaSeries_qParam (hL : IsEven L) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (representationNumber L (2 * m) : ℂ) • Periodic.qParam 1 τ ^ m)
      (thetaSeries L τ) := by
  have := hL.discreteTopology
  have := hasSum_thetaCoset_qParam one_pos (fun _ hv ↦ hL.exists_one_mul_norm_zero_add_sq_eq hv) τ
  simp_rw [thetaCoset_zero, cosetRepresentationNumber_zero_left, div_one] at this
  exact this

/-- The coefficients of the `q`-expansion of the theta series of an even lattice: the `m`-th
coefficient in `q = exp (2 π i τ)` is the number `r_L(2m)` of vectors of half-norm `m`. -/
theorem qExpansion_thetaSeries_coeff (hL : IsEven L) (m : ℕ) :
    (qExpansion 1 (thetaSeries L)).coeff m = representationNumber L (2 * m) := by
  have := hL.discreteTopology
  rw [← thetaCoset_zero,
    qExpansion_thetaCoset_coeff one_pos (fun _ hv ↦ hL.exists_one_mul_norm_zero_add_sq_eq hv) m,
    cosetRepresentationNumber_zero_left, div_one]

end IsEven

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E} {γ : E}

/-- The squared norms of an integral lattice are integers, which is the hypothesis of the
expansion in `q^{1/2} = exp (π i τ)`. -/
private theorem IsIntegral.exists_two_mul_norm_zero_add_sq_eq (hL : IsIntegral L)
    {v : E} (hv : v ∈ L) : ∃ m : ℤ, 2 * ‖0 + v‖ ^ 2 = 2 * m := by
  obtain ⟨m, hm⟩ := isIntegral_iff.mp hL v hv v hv
  exact ⟨m, by rw [zero_add, ← real_inner_self_eq_norm_sq, hm]⟩

variable [FiniteDimensional ℝ E]

/-! ### Integral lattices -/

namespace IsIntegral

/-- The `q`-expansion of the theta series of an integral lattice, with period `2`: in
`q^{1/2} = exp (π i τ)`, `Θ_L(τ) = ∑_{m ≥ 0} r_L(m) q^{m/2}`. -/
theorem hasSum_thetaSeries_qParam_two (hL : IsIntegral L) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (representationNumber L m : ℂ) • Periodic.qParam 2 τ ^ m)
      (thetaSeries L τ) := by
  have := hL.discreteTopology
  have := hasSum_thetaCoset_qParam two_pos (fun _ hv ↦ hL.exists_two_mul_norm_zero_add_sq_eq hv) τ
  simp_rw [thetaCoset_zero, cosetRepresentationNumber_zero_left,
    mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at this
  exact this

/-- The coefficients of the `q`-expansion with period `2` of the theta series of an integral
lattice: the `m`-th coefficient in `q^{1/2} = exp (π i τ)` is the number `r_L(m)` of vectors of
squared norm `m`. -/
theorem qExpansion_two_thetaSeries_coeff (hL : IsIntegral L) (m : ℕ) :
    (qExpansion 2 (thetaSeries L)).coeff m = representationNumber L m := by
  have := hL.discreteTopology
  rw [← thetaCoset_zero,
    qExpansion_thetaCoset_coeff two_pos (fun _ hv ↦ hL.exists_two_mul_norm_zero_add_sq_eq hv) m,
    cosetRepresentationNumber_zero_left, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]

end IsIntegral

/-! ### Coset theta series of even lattices -/

namespace IsEven

/-- The `q_N`-expansion of a coset theta series of an even lattice: for `γ ∈ L^∨` and a positive
integer `N` with `N ‖γ‖² / 2 ∈ ℤ`, in `q_N = exp (2 π i τ / N)`,
`θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / N) q_N^m`. -/
theorem hasSum_thetaCoset_qParam (hL : IsEven L) (hγ : γ ∈ dual L) {N : ℕ} (hN : 0 < N)
    (hNγ : ∃ n : ℤ, N * ‖γ‖ ^ 2 = 2 * n) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (cosetRepresentationNumber L γ (2 * m / N) : ℂ) •
      Periodic.qParam N τ ^ m) (thetaCoset L γ τ) := by
  have := hL.discreteTopology
  exact ZLattice.hasSum_thetaCoset_qParam (Nat.cast_pos.mpr hN)
    (fun _ hv ↦ hL.exists_natCast_mul_norm_add_sq_eq hγ hNγ hv) τ

/-- The coefficients of the `q_N`-expansion of a coset theta series of an even lattice: for
`γ ∈ L^∨` and a positive integer `N` with `N ‖γ‖² / 2 ∈ ℤ`, the `m`-th coefficient in
`q_N = exp (2 π i τ / N)` is `r_{γ+L}(2m / N)`. -/
theorem qExpansion_thetaCoset_coeff (hL : IsEven L) (hγ : γ ∈ dual L) {N : ℕ} (hN : 0 < N)
    (hNγ : ∃ n : ℤ, N * ‖γ‖ ^ 2 = 2 * n) (m : ℕ) :
    (qExpansion N (thetaCoset L γ)).coeff m = cosetRepresentationNumber L γ (2 * m / N) := by
  have := hL.discreteTopology
  exact ZLattice.qExpansion_thetaCoset_coeff (Nat.cast_pos.mpr hN)
    (fun _ hv ↦ hL.exists_natCast_mul_norm_add_sq_eq hγ hNγ hv) m

/-- **The support of the `q_N`-expansion of a coset theta series.** For an even lattice `L`,
`γ ∈ L^∨` and a positive integer `N` with `N ‖γ‖² = 2 n`, the coefficient of `q_N^m` in the
expansion of `θ_{γ+L}` vanishes unless `m ≡ n (mod N)`, that is, unless `m / N` is congruent to
`‖γ‖² / 2` modulo `ℤ`. -/
theorem qExpansion_thetaCoset_coeff_eq_zero (hL : IsEven L) (hγ : γ ∈ dual L) {N : ℕ}
    (hN : 0 < N) {n : ℤ} (hn : N * ‖γ‖ ^ 2 = 2 * n) {m : ℕ} (hm : ¬ (m : ℤ) ≡ n [ZMOD N]) :
    (qExpansion N (thetaCoset L γ)).coeff m = 0 := by
  rw [hL.qExpansion_thetaCoset_coeff hγ hN ⟨n, hn⟩, Nat.cast_eq_zero]
  simpa using hL.cosetRepresentationNumber_div_eq_zero_of_not_modEq hγ hN hn hm

/-- For an even lattice `L`, `γ ∈ L^∨` and a positive multiple `N` of `level L`,
`θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / N) q_N^m`. -/
theorem hasSum_thetaCoset_qParam_of_level_dvd (hL : IsEven L) (hγ : γ ∈ dual L) {N : ℕ}
    (hN : 0 < N) (hdvd : level L ∣ N) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (cosetRepresentationNumber L γ (2 * m / N) : ℂ) •
      Periodic.qParam N τ ^ m) (thetaCoset L γ τ) :=
  hL.hasSum_thetaCoset_qParam hγ hN (level_dvd_iff.mp hdvd γ hγ) τ

/-- For an even lattice `L`, `γ ∈ L^∨` and a positive multiple `N` of `level L`, the `m`-th
coefficient of `qExpansion N (θ_{γ+L})` is `r_{γ+L}(2m / N)`. -/
theorem qExpansion_thetaCoset_coeff_of_level_dvd (hL : IsEven L) (hγ : γ ∈ dual L) {N : ℕ}
    (hN : 0 < N) (hdvd : level L ∣ N) (m : ℕ) :
    (qExpansion N (thetaCoset L γ)).coeff m = cosetRepresentationNumber L γ (2 * m / N) :=
  hL.qExpansion_thetaCoset_coeff hγ hN (level_dvd_iff.mp hdvd γ hγ) m

/-- For an even lattice `L`, `δ : DiscriminantGroup L` and a positive multiple `N` of `level L`,
`θ_δ(τ) = ∑_{m ≥ 0} r_δ(2m / N) q_N^m`. -/
theorem hasSum_thetaCosetClass_qParam_of_level_dvd (hL : IsEven L) (δ : DiscriminantGroup L)
    {N : ℕ} (hN : 0 < N) (hdvd : level L ∣ N) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (cosetRepresentationNumberClass L δ (2 * m / N) : ℂ) •
      Periodic.qParam N τ ^ m) (thetaCosetClass L δ τ) := by
  induction δ using Submodule.Quotient.induction_on with
  | H x =>
    simpa only [thetaCosetClass_mk, cosetRepresentationNumberClass_mk] using
      hL.hasSum_thetaCoset_qParam_of_level_dvd x.property hN hdvd τ

/-- For an even lattice `L`, `δ : DiscriminantGroup L` and a positive multiple `N` of `level L`,
the `m`-th coefficient of `qExpansion N (θ_δ)` is `r_δ(2m / N)`. -/
theorem qExpansion_thetaCosetClass_coeff_of_level_dvd (hL : IsEven L) (δ : DiscriminantGroup L)
    {N : ℕ} (hN : 0 < N) (hdvd : level L ∣ N) (m : ℕ) :
    (qExpansion N (thetaCosetClass L δ)).coeff m =
      cosetRepresentationNumberClass L δ (2 * m / N) := by
  induction δ using Submodule.Quotient.induction_on with
  | H x =>
    rw [thetaCosetClass_mk, cosetRepresentationNumberClass_mk]
    exact hL.qExpansion_thetaCoset_coeff_of_level_dvd x.property hN hdvd m

/-- For an even lattice `L`, a nonzero class `δ : DiscriminantGroup L`, and a positive multiple `N`
of `level L`, the constant term of `qExpansion N (θ_δ)` is `0`. -/
theorem qExpansion_thetaCosetClass_coeff_zero_of_level_dvd (hL : IsEven L)
    {δ : DiscriminantGroup L} (hδ : δ ≠ 0) {N : ℕ} (hN : 0 < N) (hdvd : level L ∣ N) :
    (qExpansion N (thetaCosetClass L δ)).coeff 0 = 0 := by
  simpa [cosetRepresentationNumberClass_zero_right_of_ne_zero L hδ] using
    hL.qExpansion_thetaCosetClass_coeff_of_level_dvd δ hN hdvd 0

section FullLattice

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The `q_N`-expansion of a coset theta series at the level.** For an even full lattice `L` of
level `N = level L` and `γ ∈ L^∨`, `θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / N) q_N^m`. -/
theorem hasSum_thetaCoset_level_qParam (hL : IsEven L) (hγ : γ ∈ dual L) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (cosetRepresentationNumber L γ (2 * m / level L) : ℂ) •
      Periodic.qParam (level L) τ ^ m) (thetaCoset L γ τ) :=
  hL.hasSum_thetaCoset_qParam_of_level_dvd hγ hL.isIntegral.level_pos dvd_rfl τ

/-- For an even full lattice `L` and `γ ∈ L^∨`, the `m`-th coefficient of the
`q_{level L}`-expansion of `θ_{γ+L}` is `r_{γ+L}(2m / level L)`. -/
theorem qExpansion_level_thetaCoset_coeff (hL : IsEven L) (hγ : γ ∈ dual L) (m : ℕ) :
    (qExpansion (level L) (thetaCoset L γ)).coeff m =
      cosetRepresentationNumber L γ (2 * m / level L) :=
  hL.qExpansion_thetaCoset_coeff_of_level_dvd hγ hL.isIntegral.level_pos dvd_rfl m

/-- **The `q_N`-expansion of a discriminant-class theta series at the level.** For an even full
lattice `L` of level `N = level L` and `δ : DiscriminantGroup L`,
`θ_δ(τ) = ∑_{m ≥ 0} r_δ(2m / N) q_N^m`. -/
theorem hasSum_thetaCosetClass_level_qParam (hL : IsEven L) (δ : DiscriminantGroup L) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (cosetRepresentationNumberClass L δ (2 * m / level L) : ℂ) •
      Periodic.qParam (level L) τ ^ m) (thetaCosetClass L δ τ) :=
  hL.hasSum_thetaCosetClass_qParam_of_level_dvd δ hL.isIntegral.level_pos dvd_rfl τ

/-- For an even full lattice `L` and `δ : DiscriminantGroup L`, the `m`-th coefficient of the
`q_{level L}`-expansion of `θ_δ` is `r_δ(2m / level L)`. -/
theorem qExpansion_level_thetaCosetClass_coeff (hL : IsEven L) (δ : DiscriminantGroup L)
    (m : ℕ) :
    (qExpansion (level L) (thetaCosetClass L δ)).coeff m =
      cosetRepresentationNumberClass L δ (2 * m / level L) :=
  hL.qExpansion_thetaCosetClass_coeff_of_level_dvd δ hL.isIntegral.level_pos dvd_rfl m

/-- For an even full lattice `L` and a nonzero class `δ : DiscriminantGroup L`, the constant term
of `qExpansion (level L) (θ_δ)` is `0` (even when `q_L(δ) = 0`). -/
theorem qExpansion_level_thetaCosetClass_coeff_zero (hL : IsEven L)
    {δ : DiscriminantGroup L} (hδ : δ ≠ 0) :
    (qExpansion (level L) (thetaCosetClass L δ)).coeff 0 = 0 :=
  hL.qExpansion_thetaCosetClass_coeff_zero_of_level_dvd hδ hL.isIntegral.level_pos dvd_rfl

/-- For an even full lattice `L`, `x ∈ L^∨`, and a positive multiple `N` of `level L`, the `m`-th
coefficient of `qExpansion N (θ_{x+L})` vanishes unless `m mod N` maps to `q_L(x + L)` under
`ZMod.toRatAddCircle N`. -/
theorem qExpansion_thetaCoset_coeff_eq_zero_of_toRatAddCircle_ne (hL : IsEven L) (x : dual L)
    {N : ℕ} (hN : 0 < N) (hdvd : level L ∣ N) {m : ℕ}
    (hm : ZMod.toRatAddCircle N (m : ZMod N) ≠
      (ratModel hL.isIntegral).discriminantQuadraticMap
        ((isEven_ratModel_iff hL.isIntegral).mpr hL)
        (ratModelDiscriminantGroupEquiv hL.isIntegral (Submodule.Quotient.mk x))) :
    (qExpansion N (thetaCoset L (x : E))).coeff m = 0 := by
  rw [hL.qExpansion_thetaCoset_coeff_of_level_dvd x.property hN hdvd m, Nat.cast_eq_zero]
  simpa using hL.cosetRepresentationNumber_div_eq_zero_of_toRatAddCircle_ne x (N := N) (m := m)
    (by simpa using hm)

/-- **Support congruence for `q_{level L}`-expansions of coset theta series.** For an even full
lattice `L` and `x ∈ L^∨`, the `m`-th coefficient of `qExpansion (level L) (θ_{x+L})` vanishes
unless `m mod level L` maps to `q_L(x + L)` under `ZMod.toRatAddCircle (level L)`. -/
theorem qExpansion_level_thetaCoset_coeff_eq_zero (hL : IsEven L) (x : dual L) {m : ℕ}
    (hm : ZMod.toRatAddCircle (level L) (m : ZMod (level L)) ≠
      (ratModel hL.isIntegral).discriminantQuadraticMap
        ((isEven_ratModel_iff hL.isIntegral).mpr hL)
        (ratModelDiscriminantGroupEquiv hL.isIntegral (Submodule.Quotient.mk x))) :
    (qExpansion (level L) (thetaCoset L (x : E))).coeff m = 0 :=
  hL.qExpansion_thetaCoset_coeff_eq_zero_of_toRatAddCircle_ne x hL.isIntegral.level_pos dvd_rfl hm

/-- For an even full lattice `L`, `δ : DiscriminantGroup L`, and a positive multiple `N` of
`level L`, the `m`-th coefficient of `qExpansion N (θ_δ)` vanishes unless `m mod N` maps to
`q_L(δ)` under `ZMod.toRatAddCircle N`. -/
theorem qExpansion_thetaCosetClass_coeff_eq_zero_of_toRatAddCircle_ne (hL : IsEven L)
    (δ : DiscriminantGroup L) {N : ℕ} (hN : 0 < N) (hdvd : level L ∣ N) {m : ℕ}
    (hm : ZMod.toRatAddCircle N (m : ZMod N) ≠
      (ratModel hL.isIntegral).discriminantQuadraticMap
        ((isEven_ratModel_iff hL.isIntegral).mpr hL)
        (ratModelDiscriminantGroupEquiv hL.isIntegral δ)) :
    (qExpansion N (thetaCosetClass L δ)).coeff m = 0 := by
  induction δ using Submodule.Quotient.induction_on with
  | H x =>
    rw [thetaCosetClass_mk]
    exact hL.qExpansion_thetaCoset_coeff_eq_zero_of_toRatAddCircle_ne x hN hdvd hm

/-- **Support congruence for `q_{level L}`-expansions on the discriminant group.** For an even full
lattice `L` and `δ : DiscriminantGroup L`, the `m`-th coefficient of `qExpansion (level L) (θ_δ)`
vanishes unless `m mod level L` maps to `q_L(δ)` under `ZMod.toRatAddCircle (level L)`. -/
theorem qExpansion_level_thetaCosetClass_coeff_eq_zero (hL : IsEven L)
    (δ : DiscriminantGroup L) {m : ℕ}
    (hm : ZMod.toRatAddCircle (level L) (m : ZMod (level L)) ≠
      (ratModel hL.isIntegral).discriminantQuadraticMap
        ((isEven_ratModel_iff hL.isIntegral).mpr hL)
        (ratModelDiscriminantGroupEquiv hL.isIntegral δ)) :
    (qExpansion (level L) (thetaCosetClass L δ)).coeff m = 0 :=
  hL.qExpansion_thetaCosetClass_coeff_eq_zero_of_toRatAddCircle_ne δ hL.isIntegral.level_pos
    dvd_rfl hm

end FullLattice

end IsEven

end InnerProduct

end ZLattice
