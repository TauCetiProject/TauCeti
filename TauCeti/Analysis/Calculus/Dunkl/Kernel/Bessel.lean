/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Dunkl.Kernel.Basic

/-!
# The type-A Bessel kernel

Averaging the Dunkl kernel over one permutation orbit gives the kernel for symmetric
Laplace transforms. The normalized average preserves the sharp exponential estimate
and is separately invariant in both arguments. For nonnegative real part of the multiplicity,
`analyticOnNhd_dunklBessel` gives joint analyticity and `differentiable_dunklBessel` gives
complex differentiability in the second argument.

For the normalization and Laplace estimate see M. Rösler, *Riesz distributions and the
Laplace transform in the Dunkl setting of type A*, §2 and Lemma 3.1.
-/

public section

open Equiv
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℂ}

/-- The type-A Bessel kernel, the uniform average of the Dunkl kernel over all permutations
of the second argument. Repeated coordinates are allowed. -/
noncomputable def dunklBessel (k : ℂ) (z x : ι → ℂ) : ℂ :=
  𝔼 σ : Perm ι, dunklKernel k z (x ∘ σ)

theorem dunklBessel_def (k : ℂ) (z x : ι → ℂ) :
    dunklBessel k z x = 𝔼 σ : Perm ι, dunklKernel k z (x ∘ σ) := by
  rw [dunklBessel]

/-- The Bessel kernel is entire jointly in the spectral and spatial variables. -/
theorem analyticOnNhd_dunklBessel (hk : 0 ≤ k.re) :
    AnalyticOnNhd ℂ (fun p : (ι → ℂ) × (ι → ℂ) ↦ dunklBessel k p.1 p.2) Set.univ := by
  intro p _
  simp_rw [dunklBessel_def, Fintype.expect_eq_sum_div_card]
  refine AnalyticAt.div_const (Finset.univ.analyticAt_fun_sum fun σ _ ↦ ?_)
  have hσ : AnalyticAt ℂ (fun q : (ι → ℂ) × (ι → ℂ) ↦ q.2 ∘ σ) p :=
    analyticAt_pi_iff.2 fun i ↦ (analyticAt_pi_iff.1 analyticAt_snd) (σ i)
  exact (analyticOnNhd_dunklKernel hk (p.1, p.2 ∘ σ) (Set.mem_univ _)).comp₂ analyticAt_fst hσ

/-- The Bessel kernel is complex differentiable in its second argument. -/
theorem differentiable_dunklBessel (hk : 0 ≤ k.re) (z : ι → ℂ) :
    Differentiable ℂ (dunklBessel k z) := fun x ↦
  (analyticOnNhd_dunklBessel hk (z, x) (Set.mem_univ _)).along_snd.differentiableAt

@[simp↓]
theorem dunklBessel_zero_right (k : ℂ) (z : ι → ℂ) : dunklBessel k z 0 = 1 := by
  simp [dunklBessel_def, Pi.zero_comp]

@[simp]
theorem dunklBessel_comp_right (k : ℂ) (σ : Perm ι) (z x : ι → ℂ) :
    dunklBessel k z (x ∘ σ) = dunklBessel k z x := by
  rw [dunklBessel_def, dunklBessel_def]
  -- Left multiplication on permutations acts by precomposition with the composite.
  exact Fintype.expect_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl

/-- Symmetry of the Bessel kernel, interchanging the spectral and spatial variables. -/
theorem dunklBessel_comm (hk : 0 ≤ k.re) (z x : ι → ℂ) :
    dunklBessel k z x = dunklBessel k x z := by
  rw [dunklBessel_def, dunklBessel_def]
  refine Fintype.expect_equiv (Equiv.inv (Perm ι)) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply]
  rw [dunklKernel_comm hk, ← dunklKernel_comp_equiv hk σ x (z ∘ (σ⁻¹ : Perm ι))]
  simp [Function.comp_def]

@[simp↓]
theorem dunklBessel_zero_left (hk : 0 ≤ k.re) (x : ι → ℂ) : dunklBessel k 0 x = 1 := by
  rw [dunklBessel_comm hk, dunklBessel_zero_right]

@[simp]
theorem dunklBessel_comp_left (hk : 0 ≤ k.re) (σ : Perm ι) (z x : ι → ℂ) :
    dunklBessel k (z ∘ σ) x = dunklBessel k z x := by
  rw [dunklBessel_comm hk, dunklBessel_comp_right, dunklBessel_comm hk]

/-- The Bessel kernel satisfies the same sharp exponential estimate as the full kernel. -/
theorem norm_dunklBessel_le_exp {a : ℝ} (ha : 0 ≤ a) {z x : ι → ℂ} {M : ℝ}
    (hM : ∀ σ : Perm ι, (∑ i, z i * x (σ i)).re ≤ M) :
    ‖dunklBessel a z x‖ ≤ Real.exp M := by
  rw [dunklBessel_def]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le Finset.univ_nonempty fun σ _ ↦ ?_)
  exact norm_dunklKernel_le_exp ha fun τ ↦ hM (σ * τ)

/-- Laplace bound for the symmetric kernel on the closed positive orthant.
It gives exponential decay when `0 < b`. -/
theorem norm_dunklBessel_neg_le {a : ℝ} (ha : 0 ≤ a) {z : ι → ℂ} {x : ι → ℝ} (hx : 0 ≤ x)
    {b : ℝ} (hz : ∀ i, b ≤ (z i).re) :
    ‖dunklBessel a (-z) (fun i ↦ (x i : ℂ))‖ ≤ Real.exp (-(∑ i, x i) * b) := by
  rw [dunklBessel_def]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le Finset.univ_nonempty fun σ _ ↦ ?_)
  simpa only [Function.comp_def, Equiv.sum_comp] using
    norm_dunklKernel_neg_le ha (x := x ∘ σ) (fun i ↦ hx (σ i)) hz

end TauCeti
