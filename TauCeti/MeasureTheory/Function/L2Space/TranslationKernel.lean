/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Vanishing of translation-kernel matrix coefficients on `L²(G, H)`

Let `G` be a topological group with a left-invariant measure `μ`, finite on compact sets and
positive on nonempty open sets, and let `H` be a complex inner product space. An operator-valued
kernel `K : G → G → (H →L[ℂ] H)` pairs `ξ, η ∈ L²(G, H)` by the iterated integral

`∫ s, ∫ r, ⟪η r, K s r (ξ (s⁻¹ * r))⟫ dr ds`.

This is the form of the matrix coefficients of the integrated regular representations of crossed
products, untwisted or twisted by a cocycle, where `K s r` combines the coefficient `f s` with the
translation by `s` and any twisting factor. If `K` is strongly continuous jointly in both variables
and vanishes for `s` outside a compact set, and all these pairings vanish, then `K s 1 = 0` for
every `s`. The proof tests the pairing on scalar multiples `φ • v` and `g • w` of fixed vectors by
continuous compactly supported functions: choosing `φ x = conj ⟪w, K x⁻¹ 1 v⟫` and
`g r = ∫ s, φ (s⁻¹ r) ⟪w, K s r v⟫`, the pairing becomes `∫ conj (g r) g r`, so `g = 0`, and
`g 1 = ∫ conj ⟪w, K s 1 v⟫ ⟪w, K s 1 v⟫`. No σ-finiteness of `μ` is used: the iterated integrals
are swapped by Fubini's theorem for continuous compactly supported integrands.

The resulting statement is what makes regular representations of crossed products faithful on
compactly supported functions when the coefficient representation is faithful.

## Main statements

* `TauCeti.apply_one_eq_zero_of_forall_integral_integral_inner_eq_zero`: if every translation
  kernel pairing of `K` on `L²(G, H)` vanishes, then `K s 1 = 0` for every `s`.

## References

* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2 (regular representations of
  crossed products).
-/

public section

open MeasureTheory Function
open scoped InnerProductSpace

namespace TauCeti

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- On scalar test vectors `ξ r = φ r • v` and `η r = ψ r • w`, with `φ` continuous and `ψ`
continuous and compactly supported, the translation-kernel pairing of `K` is
`∫ r, conj (ψ r) * ∫ s, φ (s⁻¹ r) * ⟪w, K s r v⟫ ds dr`. -/
private theorem integral_integral_inner_toLp_smul {K : G → G → (H →L[ℂ] H)}
    (hKc : ∀ v, Continuous fun p : G × G => K p.1 p.2 v) (hKs : HasCompactSupport K)
    {φ ψ : G → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) {v w : H}
    (hξ : MemLp (fun r => φ r • v) 2 μ) (hη : MemLp (fun r => ψ r • w) 2 μ) :
    ∫ s, ∫ r, ⟪(hη.toLp : Lp H 2 μ) r, K s r ((hξ.toLp : Lp H 2 μ) (s⁻¹ * r))⟫_ℂ ∂μ ∂μ =
      ∫ r, starRingEnd ℂ (ψ r) * ∫ s, φ (s⁻¹ * r) * ⟪w, K s r v⟫_ℂ ∂μ ∂μ := by
  -- The integrand on `G × G`, which vanishes unless `s ∈ tsupport K` and `r ∈ tsupport ψ`.
  set F : G → G → ℂ := fun s r => starRingEnd ℂ (ψ r) * (φ (s⁻¹ * r) * ⟪w, K s r v⟫_ℂ)
  have hFc : Continuous (uncurry F) := by
    have := hKc v
    simp only [F, uncurry_def]
    fun_prop
  have hFs : HasCompactSupport (uncurry F) :=
    (hKs.prod hψs).closure_of_subset fun p hp =>
      ⟨subset_tsupport _ fun hK => hp (by simp [F, uncurry_def, congrFun hK p.2]),
        subset_tsupport _ fun hψ => hp (by simp [F, uncurry_def, hψ])⟩
  calc ∫ s, ∫ r, ⟪(hη.toLp : Lp H 2 μ) r, K s r ((hξ.toLp : Lp H 2 μ) (s⁻¹ * r))⟫_ℂ ∂μ ∂μ
      = ∫ s, ∫ r, F s r ∂μ ∂μ := by
        congr 1 with s
        refine integral_congr_ae ?_
        filter_upwards [hη.coeFn_toLp, (measurePreserving_mul_left μ s⁻¹).quasiMeasurePreserving
          |>.ae_eq_comp hξ.coeFn_toLp] with r h₁ h₂
        simp only [comp_apply] at h₂
        simp only [F, h₁, h₂, inner_smul_left, map_smul, inner_smul_right]
        ring
    _ = ∫ r, ∫ s, F s r ∂μ ∂μ := integral_integral_swap_of_hasCompactSupport hFc hFs
    _ = _ := by simp only [F, integral_const_mul]

variable [μ.IsOpenPosMeasure]

/-- Let `K : G → G → (H →L[ℂ] H)` be jointly strongly continuous and vanish for `s` outside a
compact set. If the translation-kernel pairing
`∫ s, ∫ r, ⟪η r, K s r (ξ (s⁻¹ * r))⟫ dr ds` vanishes for all `ξ, η ∈ L²(G, H)`, then
`K s 1 = 0` for every `s`. -/
theorem apply_one_eq_zero_of_forall_integral_integral_inner_eq_zero {K : G → G → (H →L[ℂ] H)}
    (hKc : ∀ v, Continuous fun p : G × G => K p.1 p.2 v) (hKs : HasCompactSupport K)
    (h : ∀ ξ η : Lp H 2 μ, ∫ s, ∫ r, ⟪η r, K s r (ξ (s⁻¹ * r))⟫_ℂ ∂μ ∂μ = 0) (s : G) :
    K s 1 = 0 := by
  -- It suffices that every matrix coefficient `k s = ⟪w, K s 1 v⟫` vanishes.
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  rw [zero_apply, inner_zero_right]
  set k : G → ℂ := fun s => ⟪w, K s 1 v⟫_ℂ
  have hkc : Continuous k := by
    have := hKc v
    simp only [k]
    fun_prop
  have hks : HasCompactSupport k :=
    hKs.mono fun s hs hK => hs (by simp [k, hK])
  -- Test the vector `ξ r = φ r • v`, with `φ x = conj (k x⁻¹)`, against `η r = g r • w`, where
  -- `g r = ∫ s, φ (s⁻¹ r) * ⟪w, K s r v⟫` is continuous and compactly supported.
  set φ : G → ℂ := fun x => starRingEnd ℂ (k x⁻¹)
  have hφc : Continuous φ := by fun_prop
  have hφs : HasCompactSupport φ :=
    (hks.comp_homeomorph (Homeomorph.inv G)).comp_left (g := starRingEnd ℂ) (map_zero _)
  set L : G → G → ℂ := fun r s => φ (s⁻¹ * r) * ⟪w, K s r v⟫_ℂ
  have hLs (r s : G) (hL : L r s ≠ 0) : s ∈ tsupport K ∧ s⁻¹ * r ∈ tsupport φ :=
    ⟨subset_tsupport _ fun hK => hL (by simp [L, congrFun hK r]),
      subset_tsupport _ fun hφ => hL (by simp [L, hφ])⟩
  set g : G → ℂ := fun r => ∫ s, L r s ∂μ
  have hgc : Continuous g := by
    have := hKc v
    exact continuous_integral_of_compact_support μ hKs
      (by simp only [L, uncurry_def]; fun_prop) fun r s hL => (hLs r s hL).1
  have hgs : HasCompactSupport g :=
    hasCompactSupport_integral_of_inv_mul_mem μ hKs hφs hLs
  have hξ : MemLp (fun r => φ r • v) 2 μ :=
    (hφc.smul continuous_const).memLp_of_hasCompactSupport hφs.smul_right
  have hη : MemLp (fun r => g r • w) 2 μ :=
    (hgc.smul continuous_const).memLp_of_hasCompactSupport hgs.smul_right
  -- The pairing of these vectors is `∫ conj (g r) * g r`, which vanishes, so `g = 0`.
  have hg0 := h hξ.toLp hη.toLp
  rw [integral_integral_inner_toLp_smul hKc hKs hφc hgc hgs hξ hη] at hg0
  have hg1 := congrFun (hgc.eq_zero_of_integral_conj_mul_self_eq_zero
    (hgc.memLp_of_hasCompactSupport (μ := μ) hgs) hg0) 1
  -- At the identity, `g 1 = ∫ conj (k s) * k s`, so `k = 0`.
  exact congrFun (hkc.eq_zero_of_integral_conj_mul_self_eq_zero
    (hkc.memLp_of_hasCompactSupport (μ := μ) hks) (by simpa [g, L, φ, k] using hg1)) s

end TauCeti
