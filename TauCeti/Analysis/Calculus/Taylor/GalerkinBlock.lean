/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.AsymptoticallySmooth
public import TauCeti.MeasureTheory.Integral.Kernel.GalerkinBlock
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Low-rank Galerkin blocks of Taylor kernels

Let `κ : E → G → 𝕜` be a kernel on a real normed space `E` of finite dimension `d`, and let the
test functions `φ i` on `E` and `ψ j` on `G` be integrable and vanish outside compact sets `X` and
`Y`. Replacing `κ(·, y)` by its Taylor polynomial of degree `n` about a point `x₀` gives a kernel
that is a sum of `(n + d).choose d` products of a function of `x` and a function of `y`
(`TauCeti.exists_taylorPolynomial_kernel_eq_sum_smul`). If `κ` is jointly `C^n` near `{x₀} × Y`, the
factors are integrable against the test functions, so the Galerkin block of the Taylor kernel
has rank at most `(n + d).choose d`.

For an asymptotically smooth kernel on `X × Y`, with `X` star-shaped about `x₀`, within distance
`R` of `x₀` and at distance at least `δ > 0` from `Y`, the Taylor kernel is within
`C (n + 1) ^ ρ (γ R / δ) ^ (n + 1) δ ^ (-s)` of `κ` on `X × Y`, provided `n + 1 + s ≥ 0`
(`TauCeti.IsAsymptoticallySmooth.norm_sub_taylorPolynomial_le`). So every entry `(i, j)` of the
Galerkin block of `κ` is within that bound times `‖φ i‖₁ ‖ψ j‖₁` of the corresponding entry of
the low-rank block. This is how the Galerkin matrix of an integral operator with an asymptotically
smooth kernel is compressed on admissible pairs of clusters.

## Main declarations

* `TauCeti.rank_galerkinBlock_taylorPolynomial_le`: the Galerkin block of the Taylor kernel has
  rank at most `(n + d).choose d`.
* `TauCeti.IsAsymptoticallySmooth.norm_galerkinBlock_apply_sub_taylorPolynomial_le`: the
  entrywise error of the low-rank block for an asymptotically smooth kernel.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer Series in Computational
  Mathematics 49, Springer (2015), (5.9) and Theorem 5.8.
-/

public section

open MeasureTheory Function Set

namespace TauCeti

variable {E G 𝕜 ι ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [RCLike 𝕜]
  {μ : Measure E} {ν : Measure G} {φ : ι → E → 𝕜} {ψ : ι' → G → 𝕜} {X : Set E} {Y : Set G}
  {x₀ : E} {n : ℕ}

/-- For a kernel jointly `C^n` on an open set containing `{x₀} × Y`, and test functions
integrable and vanishing outside compact sets `X` and `Y`, the Taylor kernel of degree `n` about
`x₀` is a sum of `(n + d).choose d` products whose factors are integrable against the test
functions. -/
private theorem exists_taylorPolynomial_kernel_eq_sum_mul_integrable {κ : E → G → 𝕜}
    {W : Set (E × G)} (hκ : ContDiffOn ℝ n (uncurry κ) W) (hW : IsOpen W)
    (hxY : ∀ y ∈ Y, (x₀, y) ∈ W) (hX : IsCompact X) (hY : IsCompact Y)
    (hφ : ∀ i, Integrable (φ i) μ) (hφX : ∀ i, support (φ i) ⊆ X)
    (hψ : ∀ j, Integrable (ψ j) ν) (hψY : ∀ j, support (ψ j) ⊆ Y) :
    ∃ (p : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → E → 𝕜)
      (c : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → G → 𝕜),
      (∀ x y, taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x = ∑ k, p k x * c k y) ∧
      (∀ i k, Integrable (fun x ↦ φ i x * p k x) μ) ∧
      (∀ k j, Integrable (fun y ↦ c k y * ψ j y) ν) := by
  obtain ⟨p, c, hp, hc, h⟩ := hκ.exists_taylorPolynomial_kernel_eq_sum_smul hW hxY
  refine ⟨fun k x ↦ p k x, c, fun x y ↦ by simp [h, RCLike.real_smul_eq_coe_mul],
    fun i k ↦ ?_, fun k j ↦ ?_⟩
  · have := integrable_continuousOn_smul_of_forall_notMem_eq_zero hX (hφ i)
      (fun x hx ↦ notMem_support.1 fun h ↦ hx (hφX i h)) (hp k).continuousOn
    simpa [RCLike.real_smul_eq_coe_mul, mul_comm] using this
  · simpa using integrable_continuousOn_smul_of_forall_notMem_eq_zero hY (hψ j)
      (fun y hy ↦ notMem_support.1 fun h ↦ hy (hψY j h)) (hc k)

/-- **Rank of the Galerkin block of a Taylor kernel.** On a space `E` of finite dimension `d`, let
`κ` be jointly `C^n` on an open set containing `{x₀} × Y`, and let the test functions `φ i` and
`ψ j` be integrable and vanish outside compact sets `X` and `Y`. Then the Galerkin block of the
Taylor kernel `(x, y) ↦ T^n_{x₀} κ(·, y) (x)` has rank at most `(n + d).choose d`. -/
theorem rank_galerkinBlock_taylorPolynomial_le [SFinite μ] [SFinite ν] [Finite ι']
    {κ : E → G → 𝕜} {W : Set (E × G)} (hκ : ContDiffOn ℝ n (uncurry κ) W) (hW : IsOpen W)
    (hxY : ∀ y ∈ Y, (x₀, y) ∈ W) (hX : IsCompact X) (hY : IsCompact Y)
    (hφ : ∀ i, Integrable (φ i) μ) (hφX : ∀ i, support (φ i) ⊆ X)
    (hψ : ∀ j, Integrable (ψ j) ν) (hψY : ∀ j, support (ψ j) ⊆ Y) :
    (galerkinBlock (fun x y ↦ taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x) μ ν φ ψ).rank ≤
      (n + Module.finrank ℝ E).choose (Module.finrank ℝ E) := by
  obtain ⟨p, c, h, hp, hc⟩ :=
    exists_taylorPolynomial_kernel_eq_sum_mul_integrable hκ hW hxY hX hY hφ hφX hψ hψY
  simpa using rank_galerkinBlock_le_of_eq_sum h hp hc

namespace IsAsymptoticallySmooth

variable {κ : E → E → 𝕜} {X Y : Set E} {ν : Measure E} {ψ : ι' → E → 𝕜} {C γ ρ s R δ : ℝ}

/-- **Low-rank approximation of Galerkin blocks.** Let `κ` be asymptotically smooth on `X × Y`,
with `X` and `Y` compact, `X` star-shaped about `x₀`, within distance `R` of `x₀` and at distance
at least `δ > 0` from `Y`, and let the test functions `φ i` and `ψ j` be integrable and vanish
outside `X` and `Y`. If `n + 1 + s ≥ 0`, then each entry `(i, j)` of the Galerkin block of `κ`
differs from that of the Taylor kernel of degree `n` about `x₀` by at most
`C (n + 1) ^ ρ (γ R / δ) ^ (n + 1) δ ^ (-s) ‖φ i‖₁ ‖ψ j‖₁`. The latter block has rank at most
`(n + d).choose d` by `TauCeti.rank_galerkinBlock_taylorPolynomial_le`. -/
theorem norm_galerkinBlock_apply_sub_taylorPolynomial_le [SFinite μ] [SFinite ν]
    (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hXc : IsCompact X) (hYc : IsCompact Y)
    (hX : StarConvex ℝ x₀ X) (hns : 0 ≤ (n : ℝ) + 1 + s) (hδ : 0 < δ)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, δ ≤ ‖x - y‖) (hR : ∀ x ∈ X, ‖x - x₀‖ ≤ R)
    (hφ : ∀ i, Integrable (φ i) μ) (hφX : ∀ i, support (φ i) ⊆ X)
    (hψ : ∀ j, Integrable (ψ j) ν) (hψY : ∀ j, support (ψ j) ⊆ Y) (i : ι) (j : ι') :
    ‖galerkinBlock κ μ ν φ ψ i j -
        galerkinBlock (fun x y ↦ taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x) μ ν φ ψ i j‖ ≤
      C * ((n : ℝ) + 1) ^ ρ * (γ * R / δ) ^ (n + 1) * δ ^ (-s) *
        ((∫ x, ‖φ i x‖ ∂μ) * ∫ y, ‖ψ j y‖ ∂ν) := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · -- With `X` empty every `φ i` vanishes, and so do both sides.
    have h0 : φ i = 0 := support_eq_empty_iff.1 (subset_empty_iff.1 (hφX i))
    simp [h0]
  have hx₀ : x₀ ∉ Y := fun hy ↦
    (norm_pos_iff.1 (hδ.trans_le (hsep x₀ (hX.mem hne) x₀ hy))) (sub_self x₀)
  have hW : IsOpen {z : E × E | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  obtain ⟨p, c, h, hp, hc⟩ := exists_taylorPolynomial_kernel_eq_sum_mul_integrable
    (hκ.contDiffOn.of_le (mod_cast le_top)) hW (fun y hy ↦ ne_of_mem_of_not_mem hy hx₀ |>.symm)
    hXc hYc hφ hφX hψ hψY
  have hcont : ContinuousOn (uncurry κ) (X ×ˢ Y) :=
    hκ.contDiffOn.continuousOn.mono fun z hz ↦ fun he ↦
      (norm_pos_iff.1 (hδ.trans_le (hsep z.1 hz.1 z.2 hz.2))) (sub_eq_zero.2 he)
  refine norm_galerkinBlock_apply_sub_le
    (integrable_galerkin_integrand_of_continuousOn hcont hXc hYc (hφ i) (hψ j) (hφX i) (hψY j))
    (integrable_galerkin_integrand_of_eq_sum h (hp i) fun k ↦ hc k j) (hφ i) (hψ j) (hφX i)
    (hψY j) fun x hx y hy ↦ ?_
  exact hκ.norm_sub_taylorPolynomial_le hX hns hδ hx hy (fun ξ hξ ↦ hsep ξ hξ y hy) (hR x hx)

end IsAsymptoticallySmooth

end TauCeti
