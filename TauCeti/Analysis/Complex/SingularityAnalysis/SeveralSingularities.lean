/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SingularityAnalysis.LogFactor
public import TauCeti.Analysis.Complex.SingularityAnalysis.Transfer
import TauCeti.Analysis.SpecialFunctions.Pow.Real.Sequence

/-!
# Singularity analysis at several dominant singularities

Let `f z = ∑ zⁿ • aₙ` have finitely many singularities `ζ` on its circle of convergence
`‖z‖ = ρ`, and suppose that `f` extends holomorphically to the intersection of the Δ-domains at
these points. If at each `ζ` the function `f` has a finite expansion in the standard functions
`(1 - z/ζ) ^ (-α) * L(z/ζ) ^ β`, with an error `O(|1 - z/ζ| ^ (-A) * log (1/|1 - z/ζ|) ^ B)`, then
the coefficient `aₙ` is the sum of the contributions of all these expansions, up to an error
`O(ρ ^ (-n) * n ^ (A - 1) * log n ^ B)`. The same holds with `o` in place of `O`.

The underlying transfer theorem is stated for an error scale `U` that is measurable and regularly
varying at `∞`, of any real index, as in `TauCeti.Analysis.Complex.SingularityAnalysis.Transfer`: if
near each `ζ` the function `f` differs by `O(U(1/|1 - z/ζ|))` from a function analytic at `ζ`, then
`aₙ = O(ρ ^ (-n) * U(n) / n)`. The analytic functions are needed even if they are not visible in the
expansions: after subtraction of all the expansions, what remains near `ζ` is the error at `ζ` minus
the expansions at the other points, which are analytic at `ζ` but need not be small there.

The remainder construction generalizes the original one-point proofs of
`coeff_sub_isBigO_of_singularExpansion` and `coeff_sub_isLittleO_of_singularExpansion` in
`TauCeti.Analysis.Complex.SingularityAnalysis.Expansion`.

## Proof

No contour beyond the circle of convergence is used. Take `ρ = 1`. Differentiate `m` times, so that
`α + m > 1` for the index `α` of `U`. By Cauchy's estimate in a Δ-domain, the `m`-th derivative of
the error at `ζ` is `O(|1 - z/ζ| ^ (-m) * U(1/|1 - z/ζ|))`. This scale tends to `∞`, so that it
absorbs the `m`-th derivative of the analytic function, which is bounded near `ζ`.

It remains to bound the coefficients of a function `h` on the unit disc that is bounded away from
the points `ζ` and is `O(U(1/|1 - z/ζ|))` near each of them, for a scale `U` of index greater than
`1` (`TauCeti.exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball_finset`). For one
point this is `TauCeti.exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball`. For
several, take polynomials `p_ζ` with sum `1` such that `p_ζ` vanishes to high order at the points
other than `ζ`. Then `p_ζ * h` is bounded away from `ζ`, and the theorem for one point applies to
it.

## Main results

* `TauCeti.exists_pos_eventually_norm_coeff_le_of_forall_mem_finset`: the quantitative transfer
  theorem at finitely many points, with a constant independent of the function.
* `TauCeti.coeff_isBigO_of_forall_mem_finset`, `TauCeti.coeff_isLittleO_of_forall_mem_finset`: its
  forms with `O` and `o`.
* `TauCeti.coeff_sub_isBigO_of_singularExpansions`,
  `TauCeti.coeff_sub_isLittleO_of_singularExpansions`: transfer of singular expansions.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.4, p. 393, and Theorem VI.5, p. 398. The proof there integrates over a composite
  Hankel contour.
-/

public section

open Asymptotics Filter Metric Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ R : ℝ} {f : ℂ → E} {a : ℕ → E}

/-! ### Singular expansions -/

section Expansions

variable {κ ι : Type*} [Fintype κ] {ρ A B : ℝ} {ζ : κ → ℂ} (s : Finset ι) (c : κ → ι → E)
  (α β : κ → ι → ℂ)

/-- After subtraction of all the expansions, the remainder is holomorphic on the intersection of
smaller Δ-domains, has the expected coefficients, and differs near each `ζ i` from the error term
there by a function analytic at `ζ i`. -/
private theorem exists_singularExpansions_remainder (hφ : φ < π / 2) (hR : 1 < R) (hρ : 0 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = ρ) (hinj : Function.Injective ζ)
    (hf : DifferentiableOn ℂ f (⋂ i, deltaDomainAt (ζ i) φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z)) :
    ∃ r > 1, ∃ (g : ℂ → E) (Z : Finset ℂ), (∀ x ∈ Z, ‖x‖ = ρ) ∧
      (⋂ x ∈ Z, deltaDomainAt x (max φ 0) r) ⊆ ⋂ i, deltaDomainAt (ζ i) φ R ∧
      DifferentiableOn ℂ g (⋂ x ∈ Z, deltaDomainAt x (max φ 0) r) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n •
        (a n - ∑ i, (ζ i)⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α i k) (β i k) n • c i k)) (g z)) ∧
      ∀ x ∈ Z, ∃ i, ζ i = x ∧ ∃ w : ℂ → E, AnalyticAt ℂ w x ∧ ∀ z,
        g z - w z = f z - ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k := by
  classical
  obtain ⟨S, hS, hd⟩ := exists_one_lt_differentiableOn_standardFn_deltaDomain
  let σ (i : κ) (z : ℂ) : E := ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k
  have hσ (i : κ) : DifferentiableOn ℂ (σ i) (deltaDomainAt (ζ i) (max φ 0) S) :=
    DifferentiableOn.fun_sum fun k _ ↦ ((hd (α i k) (β i k) (le_max_right φ 0)).comp
      (by fun_prop) fun _ hz ↦ mem_deltaDomainAt.1 hz).smul_const (c i k)
  have hsub : (⋂ i, deltaDomainAt (ζ i) (max φ 0) (min R S)) ⊆ ⋂ i, deltaDomainAt (ζ i) φ R :=
    iInter_mono fun i ↦ deltaDomainAt_subset_deltaDomainAt (le_max_left _ _) (min_le_left _ _)
  have h0 (i : κ) : ζ i ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ i]; exact hρ.ne')
  refine ⟨min R S, lt_min hR hS, fun z ↦ f z - ∑ i, σ i z, Finset.univ.image ζ,
    by simpa using hζ, ?_, ?_, fun z hz ↦ ?_, ?_⟩
  · simpa using hsub
  · rw [show (⋂ x ∈ Finset.univ.image ζ, deltaDomainAt x (max φ 0) (min R S)) =
        ⋂ i, deltaDomainAt (ζ i) (max φ 0) (min R S) by simp]
    exact (hf.mono hsub).sub (DifferentiableOn.fun_sum fun i _ ↦ (hσ i).mono
      ((iInter_subset _ i).trans (deltaDomainAt_subset_deltaDomainAt le_rfl (min_le_right _ _))))
  · have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hasSum_sum (s := s) fun k _ ↦
      (hasSum_standardFn (α i k) (β i k) (z := z / ζ i) (by
        rwa [norm_div, hζ i, div_lt_one hρ, ← mem_ball_zero_iff])).smul_const (c i k)
    simpa only [σ, smul_sub, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_pow, mul_comm,
      mul_left_comm, mul_assoc] using (ha z hz).sub hsum
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨i, rfl, fun z ↦ -∑ j ∈ Finset.univ.erase i, σ j z, ?_, fun z ↦ ?_⟩
  · -- The expansions at the other points are analytic at `ζ i`.
    refine (Finset.analyticAt_fun_sum _ fun j hj ↦ ?_).neg
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ AnalyticAt.smul ?_ analyticAt_const
    refine (((hd (α j k) (β j k) (le_max_right φ 0)).analyticAt
      ((isOpen_deltaDomain _ _).mem_nhds ?_)).comp (g := standardFn (α j k) (β j k))
        (f := fun z ↦ z / ζ j) (by fun_prop))
    refine closedBall_sdiff_singleton_subset_deltaDomain (max_le hφ.le Real.pi_div_two_pos.le) hS
      ⟨?_, fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj ?_)⟩
    · rw [mem_closedBall_zero_iff, norm_div, hζ, hζ, div_self hρ.ne']
    · rwa [mem_singleton_iff, div_eq_one_iff_eq (h0 j)] at h
  · beta_reduce
    rw [sub_neg_eq_add, ← Finset.add_sum_erase _ (fun j ↦ σ j z) (Finset.mem_univ i)]
    abel

/-- `n ^ A * log n ^ B / n = n ^ (A - 1) * log n ^ B` for large `n`. -/
private theorem pow_mul_rpow_mul_log_div_eventuallyEq (ρ A B : ℝ) :
    (fun n : ℕ ↦ ρ⁻¹ ^ n * ((n : ℝ) ^ A * Real.log n ^ B / n)) =ᶠ[atTop]
      fun n ↦ ρ⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  filter_upwards [Real.rpow_mul_div_eventuallyEq A (fun n ↦ Real.log n ^ B)] with n hn
  rw [hn, mul_assoc]

/-- **Singularity analysis at several dominant singularities** (Flajolet–Sedgewick, Theorem VI.5).
Let `f` be holomorphic on the intersection of the Δ-domains at finitely many distinct points `ζ i`
of the circle `‖z‖ = ρ`, with coefficients `aₙ` on the disc. If `f` has at each `ζ i` a finite
expansion in standard functions with error `O(|1 - z/ζ i|^(-A) log^B(1/|1 - z/ζ i|))`, then `aₙ` is
the sum of the corresponding coefficient expansions, with error `O(ρ^(-n) n^(A-1) log^B n)`. -/
theorem coeff_sub_isBigO_of_singularExpansions (hφ : φ < π / 2) (hR : 1 < R) (hρ : 0 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = ρ) (hinj : Function.Injective ζ)
    (hf : DifferentiableOn ℂ f (⋂ i, deltaDomainAt (ζ i) φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : ∀ i, (fun z ↦ f z - ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k)
      =O[𝓝[⋂ j, deltaDomainAt (ζ j) φ R] (ζ i)]
        fun z ↦ ‖1 - z / ζ i‖ ^ (-A) * Real.log ‖1 - z / ζ i‖⁻¹ ^ B) :
    (fun n ↦ a n - ∑ i, (ζ i)⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α i k) (β i k) n • c i k)
      =O[atTop] fun n ↦ ρ⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  obtain ⟨r, hr, g, Z, hZ, hsub, hg, hgs, hw⟩ :=
    exists_singularExpansions_remainder s c α β hφ hR hρ hζ hinj hf ha
  refine (coeff_isBigO_of_forall_mem_finset (U := fun x ↦ x ^ A * Real.log x ^ B)
    (max_lt hφ Real.pi_div_two_pos) hr (isRegularlyVarying_rpow_mul_log_rpow A B)
    (by fun_prop) hρ hZ hg hgs ?_).trans_eventuallyEq (pow_mul_rpow_mul_log_div_eventuallyEq ρ A B)
  intro x hx
  obtain ⟨i, rfl, w, hwan, hwe⟩ := hw x hx
  refine ⟨w, hwan, ?_⟩
  simpa only [hwe, Real.rpow_neg_eq_inv_rpow] using (hexp i).mono (nhdsWithin_mono _ hsub)

/-- **Singularity analysis at several dominant singularities with a little-o remainder.** If the
expansions of `f` at the points `ζ i` have error `o(|1 - z/ζ i|^(-A) log^B(1/|1 - z/ζ i|))`, then
the sum of the corresponding coefficient expansions has error `o(ρ^(-n) n^(A-1) log^B n)`. -/
theorem coeff_sub_isLittleO_of_singularExpansions (hφ : φ < π / 2) (hR : 1 < R) (hρ : 0 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = ρ) (hinj : Function.Injective ζ)
    (hf : DifferentiableOn ℂ f (⋂ i, deltaDomainAt (ζ i) φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : ∀ i, (fun z ↦ f z - ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k)
      =o[𝓝[⋂ j, deltaDomainAt (ζ j) φ R] (ζ i)]
        fun z ↦ ‖1 - z / ζ i‖ ^ (-A) * Real.log ‖1 - z / ζ i‖⁻¹ ^ B) :
    (fun n ↦ a n - ∑ i, (ζ i)⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α i k) (β i k) n • c i k)
      =o[atTop] fun n ↦ ρ⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  obtain ⟨r, hr, g, Z, hZ, hsub, hg, hgs, hw⟩ :=
    exists_singularExpansions_remainder s c α β hφ hR hρ hζ hinj hf ha
  refine (coeff_isLittleO_of_forall_mem_finset (U := fun x ↦ x ^ A * Real.log x ^ B)
    (max_lt hφ Real.pi_div_two_pos) hr (isRegularlyVarying_rpow_mul_log_rpow A B)
    (by fun_prop) hρ hZ hg hgs ?_).trans_eventuallyEq (pow_mul_rpow_mul_log_div_eventuallyEq ρ A B)
  intro x hx
  obtain ⟨i, rfl, w, hwan, hwe⟩ := hw x hx
  refine ⟨w, hwan, ?_⟩
  simpa only [hwe, Real.rpow_neg_eq_inv_rpow] using (hexp i).mono (nhdsWithin_mono _ hsub)

end Expansions

end TauCeti
