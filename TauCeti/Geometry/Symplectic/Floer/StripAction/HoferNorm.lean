/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.StripAction.Asymptotic
public import TauCeti.Geometry.Symplectic.Hamiltonian.HoferNorm
import TauCeti.Geometry.Symplectic.Floer.CylinderAction

/-!
# Energy bounds for continuation strips between exact Lagrangians

Let `ω = dα` be a nondegenerate exact two-form on a finite-dimensional manifold `M`, and let
`i₀ : N₀ → M` and `i₁ : N₁ → M` be maps with `i₀^* α = d f₀` and `i₁^* α = d f₁`, for instance
exact Lagrangian maps with primitives `f₀` and `f₁`. A continuation strip from `H₀` to `H₁` solves
the Floer equation `∂_s u + J (∂_t u - X_{G_z}(u)) = 0` with boundary on `L₀ = i₀(N₀)` and
`L₁ = i₁(N₁)` for the linear homotopy `G = H₀ + β(s) (H₁ - H₀)` (`TauCeti.Floer.linearHomotopy`),
whose profile `β` increases from `0` for `s ≤ a` to `1` for `s ≥ b`. Its energy is

`E(u) = A_{H₀}(x₀) - A_{H₁}(x₁) - ∫∫_{[a, b] × [0, 1]} (∂_s G)(s, t, u(s, t))`

in terms of the actions `TauCeti.lagrangianPathAction` of its asymptotic chords, by
`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral` in the
namespace `TauCeti.SmoothTwoForm`, as are the results below.
The curvature term `∂_s G = β'(s) (H₁ - H₀)` has no sign in general. This file bounds it.

* **Bounded curvature.** If `H₀ - H₁ ≤ B(t)` along `u`, the curvature term is at most `∫₀¹ B`,
  since `β` increases by `1` in total. So the action increases by at most `∫₀¹ B` from the chord at
  `-∞` to the chord at `+∞`, `A_{H₁}(x₁) ≤ A_{H₀}(x₀) + ∫₀¹ B`, and the energy is at most
  `A_{H₀}(x₀) - A_{H₁}(x₁) + ∫₀¹ B`. Over a rectangle `[a, b] × [0, 1]` the same argument gives
  the action shift `(β(b) - β(a)) ∫₀¹ B` between the paths at `s = a` and at `s = b`.
* **The Hofer norm.** On a compact manifold the best uniform choice is
  `B(t) = max_x (H₀ - H₁)(t, x)`, so the action increases by at most the positive part
  `E⁺(H₀ - H₁) = ∫₀¹ max_x (H₀ - H₁)(t, x) dt` of the Hofer norm (`TauCeti.hoferPlus`), and the
  energy is at most `A_{H₀}(x₀) - A_{H₁}(x₁) + E⁺(H₀ - H₁)`. When `H₀ - H₁` is nonpositive somewhere
  at each time, `E⁺(H₀ - H₁)` is at most the Hofer norm `‖H₀ - H₁‖` (`TauCeti.hoferNorm`).

The energy bound depends only on the two chords and on the Hamiltonians, not on the strip: all
continuation strips between two given chords have uniformly bounded energy, which is the input of
the compactness of their moduli spaces. The bounds with `B` do not need `M` to be compact: it
suffices that `H₀ - H₁ ≤ B` along the strip, as holds for instance with a constant `B` when `H₀`
and `H₁` are constant outside a compact set, as on a Liouville completion.

These are the counterparts, for strips between exact Lagrangians, of the action shift of
continuation cylinders in `TauCeti.Geometry.Symplectic.Floer.Continuation.HoferNorm` and of
seamed strips in `TauCeti.Geometry.Symplectic.Floer.CylinderAction`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `lagrangianPathAction_le_lagrangianPathAction_add_of_linearHomotopy`: the action shift of a
  continuation strip over a rectangle.
* `lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy` and
  `lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_linearHomotopy`: the action
  shift and the energy bound of a continuation strip between its asymptotic chords.
* `lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus`,
  `lagrangianPathAction_le_lagrangianPathAction_add_hoferNorm` and
  `lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_hoferPlus`: the same bounds in terms
  of the Hofer norm, on a compact manifold.

## References

* D. Auroux, *A beginner's introduction to Fukaya categories*, arXiv:1301.7056, §1.2 (continuation
  maps between exact Lagrangian Floer complexes and the energy of continuation strips).
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 8 (action and energy for exact Lagrangian Floer theory).
* M. Schwarz, *On the action spectrum for closed symplectically aspherical manifolds*, Pacific J.
  Math. 193 (2000), 419–461, on the Hofer-norm estimate for the action filtration.
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E]
  {E₀ H₀' N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀']
  {I₀ : ModelWithCorners ℝ E₀ H₀'} [TopologicalSpace N₀] [ChartedSpace H₀' N₀]
  {E₁ H₁' N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁']
  {I₁ : ModelWithCorners ℝ E₁ H₁'} [TopologicalSpace N₁] [ChartedSpace H₁' N₁]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {u : ℝ × ℝ → M}
  {i₀ : N₀ → M} {f₀ : N₀ → ℝ} {c₀ : ℝ → N₀} {i₁ : N₁ → M} {f₁ : N₁ → ℝ} {c₁ : ℝ → N₁}
  {x₀ x₁ : ℝ → M} {p₀ q₀ : N₀} {p₁ q₁ : N₁} {H₀ H₁ : ℝ → M → ℝ} {β : ℝ → ℝ} {a b : ℝ}

/-- **The action shift of a continuation strip over a rectangle.** Let `ω = dα` be a nondegenerate
exact two-form on a finite-dimensional manifold, `H₀` and `H₁` two `C¹` time-dependent
Hamiltonians, `β` a monotone `C¹` profile and `G = H₀ + β(s) (H₁ - H₀)` the linear homotopy. Let
`u` be a `C²` map whose sides `s ↦ u(s, 0)` and `s ↦ u(s, 1)` are `i₀ ∘ c₀` and `i₁ ∘ c₁` on
`[a, b]` for `C¹` curves `c₀` and `c₁`, where `i₀^* α = d f₀` and `i₁^* α = d f₁`, solving the
Floer equation `∂_s u + J_z (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]` for almost complex
structures `J_z` tamed by `ω`. If `H₀ - H₁ ≤ B` along `u` on `[a, b] × [0, 1]`, for a function `B`
integrable on `[0, 1]`, then the action of the path at `s = b` for `G(b, ·)` is at most the action
of the path at `s = a` for `G(a, ·)` plus `(β(b) - β(a)) ∫₀¹ B`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ (c₁ s))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    lagrangianPathAction α.val f₀ f₁ (fun t ↦ Floer.linearHomotopy β H₀ H₁ (b, t))
        (fun t ↦ u (b, t)) (c₀ b) (c₁ b) ≤
      lagrangianPathAction α.val f₀ f₁ (fun t ↦ Floer.linearHomotopy β H₀ H₁ (a, t))
          (fun t ↦ u (a, t)) (c₀ a) (c₁ a) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral hα
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hab hu₀
    hu₁ J hJ hfloer
  linarith [Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous hab hB hHB]

/-- A monotone profile which is `0` for `s ≤ a` and `1` for `s ≥ b` has `a ≤ b`. -/
private theorem le_of_profile (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0)
    (hβ₁ : ∀ s ≥ b, β s = 1) : a ≤ b := by
  by_contra! h
  have := hβm h.le
  rw [hβ₁ b le_rfl, hβ₀ a le_rfl] at this
  norm_num at this

/-- **The action shift of a continuation strip between its asymptotic chords.** Let `ω = dα` be a
nondegenerate exact two-form on a finite-dimensional manifold, `H₀` and `H₁` two `C¹`
time-dependent Hamiltonians and `G = H₀ + β(s) (H₁ - H₀)` the linear homotopy for a monotone `C¹`
profile `β` with `β = 0` on `s ≤ a` and `β = 1` on `s ≥ b`. Let `u` be a `C²` map whose sides
`s ↦ u(s, 0)` and `s ↦ u(s, 1)` are `i₀ ∘ c₀` and `i₁ ∘ c₁` for `C¹` curves `c₀` and `c₁`, where
`i₀^* α = d f₀` and `i₁^* α = d f₁`, solving the Floer equation
`∂_s u + J_z (∂_t u - X_{G_z}(u)) = 0` on `ℝ × [0, 1]` for almost complex structures `J_z` tamed by
`ω`, whose paths `u(s, ·)` converge in `C¹` to `x₀` as `s → -∞` and to `x₁` as `s → ∞`, with the
lifts of their endpoints converging to `p₀`, `p₁` and to `q₀`, `q₁`. If `H₀ - H₁ ≤ B` along `u` on
`[a, b] × [0, 1]`, for a function `B` integrable on `[0, 1]`, then
`A_{H₁}(x₁) ≤ A_{H₀}(x₀) + ∫₀¹ B`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤
      lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ + ∫ t in Icc 0 1, B t := by
  -- The homotopy is `H₀` for `s ≤ a` and `H₁` for `s ≥ b`, and its curvature integrates to at
  -- most `(β(b) - β(a)) ∫₀¹ B = ∫₀¹ B`.
  have hG₀ (s) (hs : s ≤ a) (t) : Floer.linearHomotopy β H₀ H₁ (s, t) = H₀ t :=
    funext (Floer.linearHomotopy_of_eq_zero (z := (s, t)) (hβ₀ s hs))
  have hG₁ (s) (hs : s ≥ b) (t) : Floer.linearHomotopy β H₀ H₁ (s, t) = H₁ t :=
    funext (Floer.linearHomotopy_of_eq_one (z := (s, t)) (hβ₁ s hs))
  have hcurv := Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous
    (le_of_profile hβm hβ₀ hβ₁) hB hHB
  rw [hβ₀ a le_rfl, hβ₁ b le_rfl, sub_zero, one_mul] at hcurv
  have h := hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto hα
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hG₀ hG₁ hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁
    hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁
  linarith

/-- **The energy bound of a continuation strip between its asymptotic chords.** Under the
hypotheses of
`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy`, the
energy of `u` is at most `A_{H₀}(x₀) - A_{H₁}(x₁) + ∫₀¹ B`. The bound depends on `u` only through
its asymptotic chords and the bound `B`. -/
theorem
    IsNondegenerate.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (Floer.linearHomotopy β H₀ H₁) u z) ≤
      ENNReal.ofReal (lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ -
        lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ + ∫ t in Icc 0 1, B t) := by
  -- The homotopy is `H₀` for `s ≤ a` and `H₁` for `s ≥ b`, and its curvature integrates to at
  -- most `(β(b) - β(a)) ∫₀¹ B = ∫₀¹ B`.
  have hG₀ (s) (hs : s ≤ a) (t) : Floer.linearHomotopy β H₀ H₁ (s, t) = H₀ t :=
    funext (Floer.linearHomotopy_of_eq_zero (z := (s, t)) (hβ₀ s hs))
  have hG₁ (s) (hs : s ≥ b) (t) : Floer.linearHomotopy β H₀ H₁ (s, t) = H₁ t :=
    funext (Floer.linearHomotopy_of_eq_one (z := (s, t)) (hβ₁ s hs))
  have hcurv := Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous
    (le_of_profile hβm hβ₀ hβ₁) hB hHB
  rw [hβ₀ a le_rfl, hβ₁ b le_rfl, sub_zero, one_mul] at hcurv
  rw [hω.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral hα
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hG₀ hG₁ hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁
    hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### The Hofer norm on a compact manifold -/

section Compact

variable [CompactSpace M]

/-- **The action shift of a continuation strip is at most `E⁺(H₀ - H₁)`.** Under the hypotheses of
`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy`
without the bound `B`, on a compact manifold, `A_{H₁}(x₁) ≤ A_{H₀}(x₀) + E⁺(H₀ - H₁)`, where
`E⁺(H₀ - H₁) = ∫₀¹ max_x (H₀ - H₁)(t, x) dt` (`TauCeti.hoferPlus`). In particular continuation
strips along `H₀ ≤ H₁` do not increase the action. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤
      lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ + hoferPlus (H₀ - H₁) := by
  -- On a compact manifold `t ↦ max_x (H₀ - H₁)(t, x)` is continuous and bounds `H₀ - H₁`.
  have hc : Continuous (uncurry (H₀ - H₁)) := hH₀.continuous.sub hH₁.continuous
  have hB : IntegrableOn (fun t ↦ ⨆ x, (H₀ - H₁) t x) (Icc 0 1) :=
    hc.iSup_apply_of_compactSpace.integrableOn_Icc
  have hHB (z : ℝ × ℝ) (_ : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :
      H₀ z.2 (u z) - H₁ z.2 (u z) ≤ ⨆ x, (H₀ - H₁) z.2 x :=
    (hc.uncurry_left z.2).le_ciSup_of_compactSpace (u z)
  rw [hoferPlus_def]
  exact hω.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy hα hH₀ hH₁ hβ
    hβm hβ₀ hβ₁ hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁
    hB hHB

/-- **The action shift of a continuation strip is at most the Hofer norm.** Under the hypotheses of
`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus`, if moreover at every
time `t ∈ [0, 1]` there is a point `x` with `H₀(t, x) ≤ H₁(t, x)`, for instance because `H₀` and
`H₁` agree at some point, then `A_{H₁}(x₁) ≤ A_{H₀}(x₀) + ‖H₀ - H₁‖` for the Hofer norm
`TauCeti.hoferNorm`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferNorm
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    (hsign : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, H₀ t x ≤ H₁ t x) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤
      lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ + hoferNorm (H₀ - H₁) := by
  have hle := hoferPlus_le_hoferNorm (H := H₀ - H₁) fun t ht ↦
    (hsign t ht).imp fun _ hx ↦ sub_nonpos.2 hx
  linarith [hω.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus hα hH₀ hH₁ hβ hβm hβ₀ hβ₁
    hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁]

/-- **The energy bound of a continuation strip in terms of the Hofer norm.** Under the hypotheses
of `IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus`, the energy of `u`
is at most `A_{H₀}(x₀) - A_{H₁}(x₁) + E⁺(H₀ - H₁)`. So all continuation strips from `x₀` to `x₁`
have uniformly bounded energy. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_hoferPlus
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (Floer.linearHomotopy β H₀ H₁) u z) ≤
      ENNReal.ofReal (lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ -
        lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ + hoferPlus (H₀ - H₁)) := by
  -- On a compact manifold `t ↦ max_x (H₀ - H₁)(t, x)` is continuous and bounds `H₀ - H₁`.
  have hc : Continuous (uncurry (H₀ - H₁)) := hH₀.continuous.sub hH₁.continuous
  have hB : IntegrableOn (fun t ↦ ⨆ x, (H₀ - H₁) t x) (Icc 0 1) :=
    hc.iSup_apply_of_compactSpace.integrableOn_Icc
  have hHB (z : ℝ × ℝ) (_ : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :
      H₀ z.2 (u z) - H₁ z.2 (u z) ≤ ⨆ x, (H₀ - H₁) z.2 x :=
    (hc.uncurry_left z.2).le_ciSup_of_compactSpace (u z)
  rw [hoferPlus_def]
  exact hω.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_linearHomotopy hα hH₀
    hH₁ hβ hβm hβ₀ hβ₁ hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁
    hq₀ hq₁ hB hHB

end Compact

end SmoothTwoForm

end TauCeti
