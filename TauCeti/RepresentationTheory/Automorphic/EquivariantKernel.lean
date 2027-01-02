/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.RepresentationTheory.Automorphic.Kernel
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Kernels on `H \ G` with a character

Let `H` be a subgroup of a group `G`, with a measure `η` and a unitary character `ω`. A function `f`
on `G` has the kernel

`K_f (x, y) = ∫ h : H, ω h * f (x⁻¹ * h * y) ∂η`

on `G × G`. If `η` is left and right invariant, then `K_f (h x, y) = ω h * K_f (x, y)` and
`K_f (x, h y) = conj (ω h) * K_f (x, y)` for `h` in `H`. So `K_f` acts on functions
on `G` that transform under `ω` by integration over `H \ G`, and this is how `f` acts on them by
right translation. Let `μ` be a left invariant measure on `G` with `∫_G = ∫_{H \ G} ∫_H`, for `η`
right invariant. Suppose that `u` transforms under `ω` and that `g ↦ f g * u (x * g)` is integrable,
for example that `f` is continuous of compact support and `u` is locally integrable. Then

`∫ g, f g * u (x * g) ∂μ = ∫_{H \ G} K_f (x, y) * u y dy`.

For `H` a discrete subgroup with the counting measure and the trivial character, this is the
automorphic kernel `Subgroup.automorphicKernel`. The general case is needed for automorphic forms
with a central character: there `H` is the product of the rational points and the adelic points of
the centre, which is neither discrete nor compact.

## Main definitions

* `Subgroup.equivariantKernel H ω η f`: the kernel `K_f`, as a function of two variables in `G`.

## Main results

* `Subgroup.equivariantKernel_smul_left`, `Subgroup.equivariantKernel_smul_right`: the behaviour
  under `H` in either variable, for `η` left and right invariant respectively. If `η` is both, then
  the kernel is invariant under `H` acting on both variables at once
  (`Subgroup.equivariantKernel_smul_smul`). So `K_f (x, x)` depends only on the coset `H x`.
* `Subgroup.equivariantKernel_one_count`: comparison with the automorphic kernel.
* `Subgroup.continuous_equivariantKernel`: the kernel is continuous if `H` is closed, `η` is
  finite on compact sets, `ω` is continuous and `f` is continuous of compact support. If moreover
  `H \ G` is compact and `η` is left and right invariant, then the kernel is bounded
  (`Subgroup.exists_norm_equivariantKernel_le`).
* `Subgroup.integral_smul_eq_integral_equivariantKernel_smul`: the displayed formula for the action
  of `f`.
* `Subgroup.equivariantKernel_mconvolution`: the kernel of a convolution is the composition of the
  kernels.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), §1.
-/

public section

open MeasureTheory Measure MulAction Set Function
open scoped Pointwise ComplexConjugate

namespace Subgroup

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] {H : Subgroup G} [MeasurableSpace H]

variable (H) in
/-- The kernel `(x, y) ↦ ∫ h : H, ω h * f (x⁻¹ * h * y) ∂η` of a function `f` on `G`, for a unitary
character `ω` of a subgroup `H` and a measure `η` on `H`. -/
noncomputable def equivariantKernel (ω : H →* unitary 𝕜) (η : Measure H) (f : G → 𝕜) (x y : G) :
    𝕜 :=
  ∫ h : H, (ω h : 𝕜) * f (x⁻¹ * h * y) ∂η

variable {ω : H →* unitary 𝕜} {η : Measure H} {f : G → 𝕜}

/-- The kernel is the integral that defines it. -/
theorem equivariantKernel_def (x y : G) :
    H.equivariantKernel ω η f x y = ∫ h : H, (ω h : 𝕜) * f (x⁻¹ * h * y) ∂η :=
  (rfl)

private theorem conj_coe_mul_coe (z : unitary 𝕜) : conj (z : 𝕜) * z = 1 := by
  rw [starRingEnd_apply, Unitary.coe_star_mul_self]

/-- If `η` is left invariant, then the kernel transforms under `ω` in the first variable. -/
theorem equivariantKernel_smul_left [MeasurableMul H] [η.IsMulLeftInvariant] (h : H) (x y : G) :
    H.equivariantKernel ω η f (h • x) y = ω h * H.equivariantKernel ω η f x y := by
  rw [equivariantKernel_def, equivariantKernel_def, ← integral_const_mul,
    ← integral_mul_left_eq_self _ h]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp [Subgroup.smul_def, mul_assoc]

/-- If `η` is right invariant, then the kernel transforms under the complex conjugate of `ω` in the
second variable. -/
theorem equivariantKernel_smul_right [MeasurableMul H] [η.IsMulRightInvariant] (h : H) (x y : G) :
    H.equivariantKernel ω η f x (h • y) = conj (ω h : 𝕜) * H.equivariantKernel ω η f x y := by
  rw [equivariantKernel_def, equivariantKernel_def, ← integral_const_mul,
    ← integral_mul_right_eq_self (fun k : H ↦ conj (ω h : 𝕜) * _) h]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [Subgroup.smul_def, smul_eq_mul, map_mul, Submonoid.coe_mul, coe_mul, mul_assoc]
  linear_combination -(ω k * f (x⁻¹ * (k * (h * y)))) * conj_coe_mul_coe (ω h)

/-- If `η` is right invariant and `u` transforms under `ω`, then `y ↦ K_f (x, y) • u y` is invariant
under `H`. -/
theorem equivariantKernel_smul_right_smul [MeasurableMul H] [η.IsMulRightInvariant] {E : Type*}
    [AddCommMonoid E] [Module 𝕜 E] {u : G → E} (hu : ∀ (h : H) y, u (h • y) = (ω h : 𝕜) • u y)
    (h : H) (x y : G) :
    H.equivariantKernel ω η f x (h • y) • u (h • y) = H.equivariantKernel ω η f x y • u y := by
  rw [equivariantKernel_smul_right, hu, smul_smul, mul_right_comm, conj_coe_mul_coe, one_mul]

/-- If `η` is left and right invariant, then the kernel is invariant under the action of `H` on both
variables. In particular its restriction to the diagonal is invariant under `H`. -/
theorem equivariantKernel_smul_smul [MeasurableMul H] [η.IsMulLeftInvariant]
    [η.IsMulRightInvariant] (h : H) (x y : G) :
    H.equivariantKernel ω η f (h • x) (h • y) = H.equivariantKernel ω η f x y := by
  rw [equivariantKernel_smul_left, equivariantKernel_smul_right, ← mul_assoc, mul_comm (ω h : 𝕜),
    conj_coe_mul_coe, one_mul]

/-- If `η` is invariant under inversion, then the kernel of `g ↦ conj (f g⁻¹)` is the conjugate
transpose of the kernel of `f`. -/
theorem equivariantKernel_conj_inv [MeasurableInv H] [η.IsInvInvariant] (x y : G) :
    H.equivariantKernel ω η (fun g ↦ conj (f g⁻¹)) x y = conj (H.equivariantKernel ω η f y x) := by
  rw [equivariantKernel_def, equivariantKernel_def, ← integral_conj, ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp [mul_assoc, ← Unitary.star_eq_inv]

/-- For the counting measure and the trivial character, the kernel is the automorphic kernel. -/
theorem equivariantKernel_one_count [MeasurableSingletonClass H] (x y : G) :
    H.equivariantKernel (1 : H →* unitary 𝕜) count f x y = H.automorphicKernel f ⟦x⟧ ⟦y⟧ := by
  simp only [equivariantKernel_def, automorphicKernel_mk, one_apply, OneMemClass.coe_one, one_mul]
  by_cases h : Summable fun γ : H ↦ f (x⁻¹ * γ * y)
  · exact integral_count_eq_tsum (integrable_count_iff.2 h.norm)
  · rw [tsum_eq_zero_of_not_summable h, integral_undef (by rwa [integrable_count_iff,
      summable_norm_iff])]

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a closed subgroup `H`, a measure `η` finite on compact sets, a continuous character `ω` and
`f` continuous of compact support, the kernel is continuous on `G × G`. -/
theorem continuous_equivariantKernel [LocallyCompactSpace G]
    [OpensMeasurableSpace H] [IsClosed (H : Set G)] [IsFiniteMeasureOnCompacts η]
    (hω : Continuous ω) (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (uncurry (H.equivariantKernel ω η f)) := by
  refine continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ ↦ ?_
  obtain ⟨A, hA, hxA⟩ := exists_compact_mem_nhds x₀
  obtain ⟨B, hB, hyB⟩ := exists_compact_mem_nhds y₀
  have hK : IsCompact ((↑) ⁻¹' (A * tsupport f * B⁻¹) : Set H) :=
    ‹IsClosed (H : Set G)›.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hA.mul hc).mul hB.inv)
  refine ContinuousOn.continuousAt (s := A ×ˢ B) ?_ (prod_mem_nhds hxA hyB)
  refine continuousOn_integral_of_compact_support
    (f := fun (p : G × G) (h : H) ↦ (ω h : 𝕜) * f (p.1⁻¹ * h * p.2)) hK
    (Continuous.continuousOn (by fun_prop)) fun p h hp hh ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport (f := f), mul_zero]
  refine fun h' ↦ hh ⟨p.1 * (p.1⁻¹ * h * p.2), mul_mem_mul hp.1 h', p.2⁻¹,
    inv_mem_inv.2 hp.2, by group⟩

/-- Let `H` be closed with `H \ G` compact, let `η` be left and right invariant and finite on
compact sets, and let `ω` be continuous. Then the kernel of a continuous function of compact support
is bounded on `G × G`. -/
theorem exists_norm_equivariantKernel_le [LocallyCompactSpace G]
    [MeasurableMul H] [OpensMeasurableSpace H] [IsClosed (H : Set G)]
    [CompactSpace (orbitRel.Quotient H G)] [IsFiniteMeasureOnCompacts η] [η.IsMulLeftInvariant]
    [η.IsMulRightInvariant] (hω : Continuous ω) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x y, ‖H.equivariantKernel ω η f x y‖ ≤ C := by
  have hq := isOpenQuotientMap_quotientMk (Γ := H) (T := G)
  obtain ⟨L, hL, hcov⟩ := hq.isOpenMap.exists_isCompact_subset_image isCompact_univ
    ((subset_univ _).trans hq.surjective.range_eq.ge)
  obtain ⟨C, hC⟩ := (hL.prod hL).exists_bound_of_continuousOn
    (continuous_equivariantKernel (η := η) hω hf hc).continuousOn
  refine ⟨C, fun x y ↦ ?_⟩
  obtain ⟨x', hx', hx⟩ := hcov (mem_univ (Quotient.mk (orbitRel H G) x))
  obtain ⟨y', hy', hy⟩ := hcov (mem_univ (Quotient.mk (orbitRel H G) y))
  obtain ⟨h, rfl : h • x' = x⟩ := Quotient.exact hx.symm
  obtain ⟨k, rfl : k • y' = y⟩ := Quotient.exact hy.symm
  rw [equivariantKernel_smul_left, equivariantKernel_smul_right, norm_mul, norm_mul,
    RCLike.norm_conj, CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary, one_mul, one_mul]
  exact hC (x', y') ⟨hx', hy'⟩

end Topology

section Unfolding

variable [MeasurableSpace G] [MeasurableMul G] [MeasurableMul H] [MeasurableSMul₂ H G] [SFinite η]
  [η.IsMulRightInvariant] {ρ : Measure (orbitRel.Quotient H G)} {μ : Measure G}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]

/-- **The kernel computes the action of `f` by right translation.** Let `μ` be the left invariant
measure on `G` with `∫_G = ∫_{H \ G} ∫_H`, for a right invariant measure `η` on `H` and a measure
`ρ` on `H \ G`. If `u` transforms under `ω`, then `∫ g, f g • u (x * g) ∂μ` is the integral over
`H \ G` of `K_f (x, y) • u y`, whenever the integrand on the left is integrable. -/
theorem integral_smul_eq_integral_equivariantKernel_smul [μ.IsMulLeftInvariant]
    (hμ : η.orbitUnfold ρ = μ) {u : G → E}
    (hu : ∀ (h : H) x, u (h • x) = (ω h : 𝕜) • u x) (x : G)
    (hint : Integrable (fun g ↦ f (x⁻¹ * g) • u g) μ) :
    ∫ g, f g • u (x * g) ∂μ = ∫ q : orbitRel.Quotient H G,
      H.equivariantKernel ω η f x q.out • u q.out ∂ρ := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  calc ∫ g, f g • u (x * g) ∂μ = ∫ g, f (x⁻¹ * g) • u g ∂μ := by
        simpa using integral_mul_left_eq_self (μ := μ) (fun g ↦ f (x⁻¹ * g) • u g) x
    _ = ∫ q : orbitRel.Quotient H G, ∫ h : H, f (x⁻¹ * (h • q.out)) • u (h • q.out) ∂η ∂ρ := by
        subst hμ
        exact integral_orbitUnfold hint
    _ = _ := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        simp only [equivariantKernel_def, hu, smul_smul]
        rw [← integral_smul_const]
        simp only [Subgroup.smul_def, smul_eq_mul, mul_comm, mul_assoc]

end Unfolding

section Convolution

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [BorelSpace H] [IsClosed (H : Set G)] {ρ : Measure (orbitRel.Quotient H G)} {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [η.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts η]

/-- **The kernel of a convolution is the composition of the kernels.** Let `H` be closed, let `η` be
right invariant, and let `μ` be the left invariant measure on `G` with `∫_G = ∫_{H \ G} ∫_H`, where
`η` and `μ` are finite on compact sets. For `ω` continuous and `f₁`, `f₂` continuous of compact
support, the kernel of `f₁ ⋆ f₂` at `(x, z)` is the integral of `K_{f₁} (x, y) * K_{f₂} (y, z)` over
`y` in `H \ G`. -/
theorem equivariantKernel_mconvolution (hμ : η.orbitUnfold ρ = μ) (hω : Continuous ω)
    {f₁ f₂ : G → 𝕜} (hf₁ : Continuous f₁) (hc₁ : HasCompactSupport f₁) (hf₂ : Continuous f₂)
    (hc₂ : HasCompactSupport f₂) (x z : G) :
    H.equivariantKernel ω η (f₁ ⋆ₘ[μ] f₂) x z = ∫ q : orbitRel.Quotient H G,
      H.equivariantKernel ω η f₁ x q.out * H.equivariantKernel ω η f₂ q.out z ∂ρ := by
  have hemb := ‹IsClosed (H : Set G)›.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace H := hemb.locallyCompactSpace
  obtain rfl | _ := eq_zero_or_neZero ρ
  · simp [← hμ, equivariantKernel_def, mconvolution_def]
  have := H.isMulLeftInvariant_of_orbitUnfold_eq hμ
  have hK₂ : Continuous fun y ↦ H.equivariantKernel ω η f₂ y z :=
    (continuous_equivariantKernel hω hf₂ hc₂).comp (continuous_id.prodMk continuous_const)
  have hint : Integrable (fun g ↦ f₁ (x⁻¹ * g) • H.equivariantKernel ω η f₂ g z) μ :=
    ((hf₁.comp (continuous_const_mul x⁻¹)).smul hK₂).integrable_of_hasCompactSupport
      (hc₁.comp_homeomorph (Homeomorph.mulLeft x⁻¹)).smul_right
  have h := integral_smul_eq_integral_equivariantKernel_smul hμ
    (fun h y ↦ equivariantKernel_smul_left (ω := ω) (η := η) (f := f₂) h y z) x hint
  simp only [smul_eq_mul] at h
  rw [← h]
  have hS : IsCompact ((↑) ⁻¹' (({x} : Set G) * (tsupport f₁ * tsupport f₂) * {z⁻¹}) : Set H) :=
    hemb.isCompact_preimage
      ((isCompact_singleton.mul (hc₁.isCompact.mul hc₂.isCompact)).mul isCompact_singleton)
  have hsupp : HasCompactSupport
      (uncurry fun (h : H) (g : G) ↦ (ω h : 𝕜) * (f₁ g * f₂ (g⁻¹ * (x⁻¹ * h * z)))) := by
    refine .intro (hS.prod hc₁.isCompact) fun ⟨h, g⟩ hg ↦ ?_
    contrapose! hg
    have hg₁ := subset_tsupport f₁ (left_ne_zero_of_mul (right_ne_zero_of_mul hg))
    have hg₂ := subset_tsupport f₂ (right_ne_zero_of_mul (right_ne_zero_of_mul hg))
    exact ⟨⟨_, mul_mem_mul rfl (mul_mem_mul hg₁ hg₂), z⁻¹, rfl, by group⟩, hg₁⟩
  calc H.equivariantKernel ω η (f₁ ⋆ₘ[μ] f₂) x z
      = ∫ h : H, ∫ g, (ω h : 𝕜) * (f₁ g * f₂ (g⁻¹ * (x⁻¹ * h * z))) ∂μ ∂η := by
        simp only [equivariantKernel_def, mconvolution_def, integral_const_mul]
    _ = ∫ g, ∫ h : H, (ω h : 𝕜) * (f₁ g * f₂ (g⁻¹ * (x⁻¹ * h * z))) ∂η ∂μ :=
        integral_integral_swap_of_hasCompactSupport (by fun_prop) hsupp
    _ = _ := by
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        simp only [equivariantKernel_def, ← integral_const_mul, mul_inv_rev, mul_assoc,
          mul_left_comm]

end Convolution

end Subgroup
