/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.FormKernel
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.WeightedPair

/-!
# Examples: the kernel-orthogonal Poincaré connector of a weighted pair

In weighted coordinates, replace the form of the weighted pair by
`a(u, v) = Σ n² conj(uₙ) vₙ`. In the diagonal coordinates of
`TauCeti.Examples.WeightedPair.weightedPair` (`V = H = ℓ²`, `j = diag(1/(n + 1))`, the weighted
vector `eₙ` corresponding to `(n + 1) eₙ`) this is the form `a(u, v) = ⟪u - j u, v - j v⟫`, since
`n / (n + 1) = 1 - 1 / (n + 1)`. Its energy is `q(u) = ‖u - j u‖² ≥ 0`.

* `TauCeti.Examples.WeightedPair.kernelPair`: the pair, with `c = 1/2` and `ω = 1`.
* `TauCeti.Examples.WeightedPair.kernelPair_energy_e_zero`: `e₀` has energy `0`.
* `TauCeti.Examples.WeightedPair.kernelPair_formKernel`: the form kernel is `N = span e₀`.
* `TauCeti.Examples.WeightedPair.norm_inclusion_sq_le_kernelPair_energy`: `q(u) ≥ ‖j u‖²` for
  `j u ⊥ j N`, that is for `u₀ = 0`.
* `TauCeti.Examples.WeightedPair.isMinOn_kernelPair_energy`: on the constrained sphere of
  `(j N)ᗮ` the minimum of the energy is `1`, attained at `2 e₁` (the weighted `e₁`).
* `TauCeti.Examples.WeightedPair.isGreatest_kernelPair`: the best constant of the
  kernel-orthogonal Poincaré inequality is `δ = 1`.
-/

public section

noncomputable section

open RCLike Set
open scoped lp InnerProductSpace

namespace TauCeti.Examples.WeightedPair

open HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The pair -/

variable (𝕜) in
/-- The weighted pair with the form `Σ n² conj(uₙ) vₙ` in weighted coordinates, in diagonal form:
`V = H = ℓ²(ℕ, 𝕜)`, `j = diag(1/(n + 1))` and `a(u, v) = ⟪u - j u, v - j v⟫`, with `c = 1/2` and
`ω = 1`. -/
def kernelPair : CompactFormPair 𝕜 (L2 𝕜) (L2 𝕜) where
  inclusion := j 𝕜
  injective := injective_j
  denseRange := denseRange_j
  isCompactOperator := isCompactOperator_j
  form := (innerSL 𝕜).bilinearComp (ContinuousLinearMap.id 𝕜 _ - j 𝕜)
    (ContinuousLinearMap.id 𝕜 _ - j 𝕜)
  hermitian u v := by
    simp only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    exact (inner_conj_symm _ _).symm
  exists_shifted_coercive := ⟨1 / 2, by norm_num, 1, fun u ↦ by
    have h := norm_add_le (u - j 𝕜 u) (j 𝕜 u)
    rw [sub_add_cancel] at h
    simp only [ContinuousLinearMap.bilinearComp_apply, sub_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
    rw [← ofReal_pow, ofReal_re]
    nlinarith [norm_nonneg (u - j 𝕜 u), norm_nonneg (j 𝕜 u), norm_nonneg u,
      sq_nonneg (‖u - j 𝕜 u‖ - ‖j 𝕜 u‖)]⟩

@[simp]
theorem kernelPair_inclusion : (kernelPair 𝕜).inclusion = j 𝕜 := (rfl)

@[simp]
theorem kernelPair_form_apply (u v : L2 𝕜) :
    (kernelPair 𝕜).form u v = ⟪u - j 𝕜 u, v - j 𝕜 v⟫_𝕜 := (rfl)

/-- The energy is `q(u) = ‖u - j u‖²`. -/
theorem kernelPair_energy (u : L2 𝕜) : (kernelPair 𝕜).energy u = ‖u - j 𝕜 u‖ ^ 2 := by
  rw [CompactFormPair.energy_def, kernelPair_form_apply, inner_self_eq_norm_sq_to_K, ← ofReal_pow,
    ofReal_re]

/-- The energy is nonnegative. -/
theorem kernelPair_energy_nonneg (u : L2 𝕜) : 0 ≤ (kernelPair 𝕜).energy u := by
  rw [kernelPair_energy]
  positivity

/-- The coordinates of `u - j u` are `uₙ - uₙ / (n + 1)`. -/
theorem sub_j_apply (u : L2 𝕜) (n : ℕ) : (u - j 𝕜 u) n = u n - u n / (n + 1) := by
  rw [lp.coeFn_sub, Pi.sub_apply, j_apply]

/-- `e₀` has energy `0`: `j e₀ = e₀`. -/
theorem kernelPair_energy_e_zero : (kernelPair 𝕜).energy (e 𝕜 0) = 0 := by
  rw [kernelPair_energy, e, j_single]
  simp

/-! ### The form kernel -/

/-- `q(u) = 0` exactly when `uₙ = 0` for every `n ≥ 1`. -/
theorem kernelPair_energy_eq_zero_iff (u : L2 𝕜) :
    (kernelPair 𝕜).energy u = 0 ↔ ∀ n, n ≠ 0 → u n = 0 := by
  rw [kernelPair_energy, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h n hn
    have h' := congrArg (fun v : L2 𝕜 ↦ v n) h
    simp only [sub_j_apply, lp.coeFn_zero, Pi.zero_apply] at h'
    have hn1 : ((n : 𝕜) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hn0 : (n : 𝕜) ≠ 0 := by exact_mod_cast hn
    field_simp at h'
    rcases mul_eq_zero.1 (by linear_combination h' : u n * (n : 𝕜) = 0) with h'' | h''
    · exact h''
    · exact absurd h'' hn0
  · intro h
    ext n
    rw [sub_j_apply, lp.coeFn_zero, Pi.zero_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [h n hn]

/-- **The form kernel is `N = span e₀`.** -/
theorem kernelPair_formKernel : (kernelPair 𝕜).formKernel = 𝕜 ∙ e 𝕜 0 := by
  ext u
  rw [CompactFormPair.mem_formKernel_iff_energy_eq_zero kernelPair_energy_nonneg,
    kernelPair_energy_eq_zero_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨u 0, ?_⟩
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [e]
    · simp [e, lp.single_apply, hn, h n hn]
  · rintro ⟨c, rfl⟩ n hn
    simp [e, lp.single_apply, hn]

/-- The image `j N` is `span e₀`. -/
theorem kernelPair_formKernelImage : (kernelPair 𝕜).formKernelImage = 𝕜 ∙ e 𝕜 0 := by
  ext x
  rw [CompactFormPair.mem_formKernelImage, Submodule.mem_span_singleton]
  simp only [kernelPair_formKernel, Submodule.mem_span_singleton, kernelPair_inclusion]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, by simp [e, j_single]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c • e 𝕜 0, ⟨c, rfl⟩, by simp [e, j_single]⟩

/-- `j u ⊥ j N` exactly when `u₀ = 0`. -/
theorem mem_kernelPair_kernelOrthogonal_iff (u : L2 𝕜) :
    u ∈ (kernelPair 𝕜).kernelOrthogonal ↔ u 0 = 0 := by
  rw [CompactFormPair.mem_kernelOrthogonal, kernelPair_formKernelImage, kernelPair_inclusion,
    j_mem_orthogonal_iff]

/-! ### The Poincaré constant -/

/-- **`q(u) ≥ ‖j u‖²` for `u₀ = 0`**: for `n ≥ 1` the coefficient `n / (n + 1)` of `u - j u` is at
least the coefficient `1 / (n + 1)` of `j u`. -/
theorem norm_inclusion_sq_le_kernelPair_energy (u : L2 𝕜) (hu : u 0 = 0) :
    ‖(kernelPair 𝕜).inclusion u‖ ^ 2 ≤ (kernelPair 𝕜).energy u := by
  rw [kernelPair_inclusion, kernelPair_energy]
  refine hasSum_le (fun n ↦ ?_) (lp.hasSum_norm_sq (j 𝕜 u)) (lp.hasSum_norm_sq (u - j 𝕜 u))
  rcases n with _ | n
  · simp [j_apply, hu]
  · have hn1 : ((n + 1 : ℕ) : 𝕜) + 1 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    have hsub : u (n + 1) - u (n + 1) / (((n + 1 : ℕ) : 𝕜) + 1) =
        ((n + 1 : ℕ) : 𝕜) * (u (n + 1) / (((n + 1 : ℕ) : 𝕜) + 1)) := by
      field_simp
      ring
    rw [sub_j_apply, j_apply, hsub, norm_mul, RCLike.norm_natCast, mul_pow]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.one_le_pow _ _ n.succ_pos
    nlinarith [sq_nonneg ‖u (n + 1) / (((n + 1 : ℕ) : 𝕜) + 1)‖]

/-- `2 e₁` lies on the constrained sphere of `(j N)ᗮ`: `j (2 e₁) = e₁`. -/
theorem two_e_one_mem_kernelPair_unitConstraint :
    (2 : 𝕜) • e 𝕜 1 ∈ (kernelPair 𝕜).unitConstraint (kernelPair 𝕜).formKernelImageᗮ := by
  rw [CompactFormPair.mem_unitConstraint, ← CompactFormPair.mem_kernelOrthogonal,
    mem_kernelPair_kernelOrthogonal_iff, kernelPair_inclusion]
  refine ⟨by simp [e], ?_⟩
  rw [e, ← lp.single_smul, j_single]
  norm_num [lp.norm_single]

/-- The energy of `2 e₁` is `1`. -/
theorem kernelPair_energy_two_e_one : (kernelPair 𝕜).energy ((2 : 𝕜) • e 𝕜 1) = 1 := by
  rw [kernelPair_energy, e, ← lp.single_smul, j_single, ← lp.single_sub]
  norm_num [lp.norm_single]

/-- **On the constrained sphere of `(j N)ᗮ` the minimum of the energy is `1`, attained at
`2 e₁`**: there `q(u) ≥ ‖j u‖² = 1`. -/
theorem isMinOn_kernelPair_energy :
    IsMinOn (kernelPair 𝕜).energy ((kernelPair 𝕜).unitConstraint
      (kernelPair 𝕜).formKernelImageᗮ) ((2 : 𝕜) • e 𝕜 1) := by
  intro u hu
  obtain ⟨hW, h1⟩ := CompactFormPair.mem_unitConstraint.1 hu
  rw [← CompactFormPair.mem_kernelOrthogonal, mem_kernelPair_kernelOrthogonal_iff] at hW
  have h := norm_inclusion_sq_le_kernelPair_energy u hW
  rw [h1] at h
  simp only [mem_ofPred_eq, kernelPair_energy_two_e_one]
  linarith

/-- **The best constant of the kernel-orthogonal Poincaré inequality is `δ = 1`**: it is the
greatest `δ` with `δ ‖j u‖² ≤ q(u)` whenever `j u ⊥ j N`. -/
theorem isGreatest_kernelPair :
    IsGreatest {δ | ∀ u, (kernelPair 𝕜).inclusion u ∈ (kernelPair 𝕜).formKernelImageᗮ →
      δ * ‖(kernelPair 𝕜).inclusion u‖ ^ 2 ≤ (kernelPair 𝕜).energy u} 1 := by
  have h := CompactFormPair.isGreatest_setOf_mul_norm_sq_le_energy
    (two_e_one_mem_kernelPair_unitConstraint (𝕜 := 𝕜)) isMinOn_kernelPair_energy
  rwa [kernelPair_energy_two_e_one] at h

end TauCeti.Examples.WeightedPair
