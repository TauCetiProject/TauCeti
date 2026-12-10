/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.StripAction.Asymptotic
public import TauCeti.Geometry.Symplectic.Hamiltonian.HoferNorm
public import TauCeti.Geometry.Symplectic.Lagrangian.Hamiltonian
public import TauCeti.Geometry.Manifold.Instances.Icc.Curve
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuation strips with boundary on a Hamiltonian isotopy

Let `σ = -dθ` be a nondegenerate exact two-form on `M`, let the diffeotopy `φ_t`, `t ∈ [0, 1]`,
have a Hamiltonian `F` for `σ`, read along the motion (`TauCeti.Diffeotopy.HasHamiltonian`), and
let `f : N → M` be an exact Lagrangian map with primitive `h`, `f^* θ = dh`. The moving exact
Lagrangian maps `φ_t ∘ f` have the moving primitives

`k (y, t) = h y + ∫₀ᵗ (θ(X_u (φ_u (f y))) - F (f y, u)) du`

(`IsExactLagrangianMap.exists_timeSlice_comp_of_hasHamiltonian`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, as all the theorems below), where `X_u` is the velocity
field of the isotopy. Along a strip whose boundary moves with the isotopy, reparametrized by a time
function `β : ℝ → [0, 1]`, the boundary contributes to the energy through the moving-primitive term
`TauCeti.movingPrimitiveTerm` of the family `s ↦ φ_{β s} ∘ f`.
For the primitive `-θ` of `σ` and the primitives `-k (·, β s)` it is

`-θ(∂_s φ_{β s} (f y)) + ∂_s k (y, β s) = -β' θ(X) + β' (θ(X) - F) = -β' s F (f y, β s)`

(`IsExactLagrangianMap.exists_movingPrimitiveTerm_eq_of_hasHamiltonian`): the `θ`-terms cancel and
only the Hamiltonian, read along the motion at the boundary point, is left. At the parameters
where `β` meets an end of `[0, 1]` the speed `β' s` vanishes, so the formula needs the time
derivative of `k` only at interior times.

Inserted in the energy identity of continuation strips with moving Lagrangian boundary
(`integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add`), this gives the
energy of a continuation strip from a fixed exact Lagrangian `L₀` to the moving `φ_{β s}(L₁)`:

`E(u; [a, b] × [0, 1]) = A_a - A_b - ∫ ∂_s H(u) + ∫ₐᵇ β' s · F (f₁ (c₁ s), β s) ds`,

where `u (s, 1) = φ_{β s} (f₁ (c₁ s))` and `A_s` is the action of the path `u (s, ·)` computed with
the moving primitive at time `β s`. The theorem
`integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_movingPrimitiveTerm`
states this for any moving primitives `k` with these moving-primitive terms. With
`H_t = F_t ∘ φ_t⁻¹` the Hamiltonian at the current position, the last term is
`∫ β' s · H_{β s} (u (s, 1)) ds`, which is bounded by the oscillation of `H` when `β` is monotone.
This is the action and energy bookkeeping of the continuation maps between the Floer complexes of
`(L₀, L₁)` and `(L₀, φ₁(L₁))`.

**Energy bounds.** The boundary term has no sign, but it is bounded when `β` is monotone. If
`F ≤ B` at the boundary point at the current time, `F (f₁ (c₁ s), β s) ≤ B (β s)`, then
`β' s · F (f₁ (c₁ s), β s) ≤ β' s · B (β s)`, and substituting `t = β s` bounds the boundary term
over `[a, b]` by `∫ B` from `β a` to `β b`. With the energy identity and the nonnegativity of the
energy of Floer solutions this gives:

* over a rectangle, `A_b ≤ A_a - ∫ ∂_s H(u) + ∫_{β a}^{β b} B`;
* for a Floer strip `u` with a time-dependent Hamiltonian `H_t`, whose reparametrization moves from
  `β = 0` on `s ≤ a` to `β = 1` on `s ≥ b` and whose paths converge in `C¹` to chords `x₀` from
  `L₀` to `L₁` at `-∞` and `x₁` from `L₀` to `φ₁(L₁)` at `+∞`, the action shift
  `A(x₁) ≤ A(x₀) + ∫₀¹ B` and the energy bound `E(u) ≤ A(x₀) - A(x₁) + ∫₀¹ B`.

The energy bound depends on `u` only through its chords, which is the uniform bound that the
compactness of the moduli spaces of these strips needs. It needs no compactness of `M`: it is
enough that `F` is bounded above at each time along the boundary, as holds when the Hamiltonian is
constant outside a compact set. On a compact manifold the best uniform choice is
`B t = max_x F (x, t)`, and the bound becomes the positive part
`E⁺ = ∫₀¹ max_x F (x, t) dt` of the Hofer norm of the isotopy (`TauCeti.hoferPlus`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `IsExactLagrangianMap.exists_movingPrimitiveTerm_eq_of_hasHamiltonian`: the moving-primitive
  term of `s ↦ φ_{β s} ∘ f` is `-β' s F (f y, β s)`.
* `integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_movingPrimitiveTerm`:
  the energy identity of a continuation strip with boundary on a Hamiltonian isotopy, for moving
  primitives with the moving-primitive terms above.
* `lagrangianPathAction_le_lagrangianPathAction_sub_integral_add_of_movingPrimitiveTerm`: the
  action shift over a rectangle.
* `lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_of_movingPrimitiveTerm` and
  `lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_movingPrimitiveTerm`: the action
  shift and the energy bound of a Floer strip between its asymptotic chords.
* `lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus_of_movingPrimitiveTerm` and
  `lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_hoferPlus_of_movingPrimitiveTerm`:
  the same bounds in terms of `E⁺` on a compact manifold.

## References

* D. Auroux, *A beginner's introduction to Fukaya categories*, arXiv:1301.7056, §1.2 (the action
  of chords between exact Lagrangians and the energy of strips).
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 8 (action and energy for exact Lagrangian Floer theory, with
  moving Lagrangian boundary conditions).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 9.2 (exact Lagrangians under Hamiltonian isotopies).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ∞ M] {Φ : Diffeotopy I ∞ M}

namespace SmoothTwoForm.IsNondegenerate

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {θ : SmoothForm I M ℝ 1}
  {F : M × unitInterval → ℝ}

/-- **The moving-primitive term of a Hamiltonian isotopy.** Let `σ = -dθ`, let the diffeotopy
`φ_t` have a Hamiltonian `F` for `σ`, read along the motion, and let the smooth map `f` be an
exact Lagrangian map with primitive `h`. Then the moving primitives `k (·, t)` of the exact
Lagrangian maps `φ_t ∘ f` can be chosen, as one smooth function on `N × [0, 1]` with
`k (·, 0) = h`, such that for every differentiable time reparametrization `β : ℝ → [0, 1]` the
moving-primitive term of the family `s ↦ φ_{β s} ∘ f`, for the primitive `-θ` of `σ` and the
primitives `-k (·, β s)`, is

`TauCeti.movingPrimitiveTerm (-θ) (φ_{β s} ∘ f) (-k (·, β s)) s y = -β' s · F (f y, β s)`.

So the boundary contribution of a moving Lagrangian `φ_{β s}(L)` to the energy of a strip is the
Hamiltonian, read along the motion at the boundary point, weighted by the speed of the
reparametrization. -/
theorem IsExactLagrangianMap.exists_movingPrimitiveTerm_eq_of_hasHamiltonian {f : N → M} {h : N → ℝ}
    (hL : hσ.IsExactLagrangianMap J θ f h) (hf : ContMDiff J I ∞ f) (hθ : σ = -mextDerivₗ I 1 θ)
    (hΦ : Φ.HasHamiltonian σ F) :
    ∃ k : N × unitInterval → ℝ, ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ k ∧ (∀ y, k (y, 0) = h y) ∧
      (∀ t, hσ.IsExactLagrangianMap J θ (fun y ↦ Φ (t, f y)) fun y ↦ k (y, t)) ∧
      ∀ {β : ℝ → unitInterval}, MDifferentiable 𝓘(ℝ) (𝓡∂ 1) β → ∀ s y,
        movingPrimitiveTerm (-θ.val) (fun s y ↦ Φ (β s, f y)) (fun s y ↦ -k (y, β s)) s y =
          -(deriv (fun r ↦ (β r : ℝ)) s * F (f y, β s)) := by
  obtain ⟨k, hk, hk0, -, hkL, hkint⟩ := hL.exists_timeSlice_comp_of_hasHamiltonian hf hθ hΦ
  refine ⟨k, hk, hk0, fun t ↦ ?_, fun {β} hβ s y ↦ ?_⟩
  · rw [show (fun y ↦ Φ (t, f y)) = Φ.timeSlice t ∘ f from
      funext fun y ↦ (Diffeotopy.timeSlice_apply Φ t (f y)).symm]
    exact hkL t
  set b := deriv (fun r ↦ (β r : ℝ)) s with hb
  -- The derivative of `σ ↦ k (y, β σ)` is `β' s` times the time derivative of `k (y, ·)`.
  have hKy : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t ↦ k (y, t) :=
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  have hderiv : deriv (fun r ↦ k (y, β r)) s =
      b * mvfderiv (𝓡∂ 1) (fun t ↦ k (y, t)) (β s) 1 := by
    have h1 := mvfderiv_comp_apply (g := fun t ↦ k (y, t)) s
      (hKy.mdifferentiableAt (by simp)) (hβ s) 1
    rw [mfderiv_Icc_apply_one_eq_deriv_smul (hβ s), map_smul, mvfderiv_eq_fderiv_apply] at h1
    -- `deriv` is `fderiv` on `1`, and the unit of the tangent space of `ℝ` is `1 : ℝ`.
    exact h1.trans (smul_eq_mul _ _)
  -- On the velocity `β' s • X_{β s}` of the boundary trajectory, the one-form `θ` is `β' s` times
  -- its value on `X_{β s}`.
  have hθv : θ.val (Φ (β s, f y)) (fun _ ↦ b • Φ.velocity (β s) (Φ (β s, f y))) =
      b * θ.val (Φ (β s, f y)) (fun _ ↦ Φ.velocity (β s) (Φ (β s, f y))) :=
    ((θ.val _).map_smul_univ (fun _ ↦ b) _).trans (by simp)
  rw [movingPrimitiveTerm_def, Pi.neg_apply, neg_apply, deriv.fun_neg,
    Φ.curveVelocity_comp_eq_deriv_smul_velocity (by simp) (f y) (hβ s), ← hb, hθv, hderiv]
  by_cases hb0 : b = 0
  · rw [hb0]
    ring
  -- Where `β' s ≠ 0`, the time `β s` is interior, and the time derivative of `k (y, ·)` there is
  -- the integrand `θ(X_t (φ_t (f y))) - F (f y, t)` of its integral formula.
  have hβs : (β s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    by_contra hβs
    exact hb0 (deriv_coe_eq_zero_of_coe_notMem_Ioo β hβs)
  have hK := Φ.hasDerivAt_of_eq_add_integral θ hΦ.contMDiff.continuous (f y)
    (K := fun u ↦ k (y, projIcc 0 1 zero_le_one u)) (c := h y)
    (fun u hu ↦ (hkint y _).trans (by rw [projIcc_of_mem _ hu])) hβs
  have hfun : (fun t : unitInterval ↦ k (y, t)) =
      (fun u ↦ k (y, projIcc 0 1 zero_le_one u)) ∘ Subtype.val :=
    funext fun t ↦ by rw [Function.comp_apply, projIcc_val]
  rw [hfun, hK.mvfderiv_comp_subtypeVal_Icc_one, projIcc_val]
  ring

variable [FiniteDimensional ℝ E]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]

/-- **The energy identity of a continuation strip with boundary on a Hamiltonian isotopy.** Let
`σ = -dθ` be nondegenerate on a finite-dimensional manifold, `H` a `C¹` family of Hamiltonians
`H(s, t, x)` and `u` a `C²` map. Let `L₀` be the image of a differentiable map `i₀` with
`i₀^* θ = d h₀`, and let the second boundary condition move with the diffeotopy `φ_t`:
`u(s, 1) = φ_{β s}(f₁ (c₁ s))` for a `C¹` time reparametrization `β : ℝ → [0, 1]` and a `C¹` map
`f₁`. Let `k` be a `C¹` function on `N × [0, 1]` with `(φ_t ∘ f₁)^* θ = d k (·, t)` for every `t`,
such that the moving-primitive terms of `s ↦ φ_{β s} ∘ f₁`, for the primitive `-θ` of `σ` and the
primitives `-k (·, β s)`, are `-β' s · F (f₁ y, β s)` for a function `F`. When `φ_t` has the
Hamiltonian `F`, read along the motion, and `f₁` is an exact Lagrangian map, such a `k` is
supplied by `IsExactLagrangianMap.exists_movingPrimitiveTerm_eq_of_hasHamiltonian`. Then the Floer
energy of `u` over `[a, b] × [0, 1]` is

`A_a - A_b - ∫ ∂_s H(u) + ∫ₐᵇ β' s · F (f₁ (c₁ s), β s) ds`,

where `A_s` is the action of the path `u(s, ·)` for `H(s, ·)`, computed with the primitive `-θ` of
`σ` and the primitives `-h₀` and `-k (·, β s)` of the two Lagrangians. -/
theorem
    integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_movingPrimitiveTerm
    (hσ : σ.IsNondegenerate) (hθ : σ = -mextDerivₗ I 1 θ) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {i₀ : N₀ → M} {h₀ : N₀ → ℝ}
    (hi₀ : MDifferentiable I₀ I i₀) (hh₀ : ContMDiff I₀ 𝓘(ℝ) 1 h₀)
    (hL₀ : mpullback I₀ I i₀ θ.val = mextDeriv (RoughForm.ofFunction I₀ h₀)) {c₀ : ℝ → N₀}
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) {f₁ : N → M} (hf₁ : ContMDiff J I 1 f₁)
    {k : N × unitInterval → ℝ} (hk : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) 1 k)
    (hkL : ∀ t, mpullback J I (fun y ↦ Φ (t, f₁ y)) θ.val =
      mextDeriv (RoughForm.ofFunction J fun y ↦ k (y, t)))
    {β : ℝ → unitInterval} (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β)
    (hK : ∀ s y, movingPrimitiveTerm (-θ.val) (fun s y ↦ Φ (β s, f₁ y))
      (fun s y ↦ -k (y, β s)) s y = -(deriv (fun r ↦ (β r : ℝ)) s * F (f₁ y, β s)))
    {c₁ : ℝ → N} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) J 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = Φ (β s, f₁ (c₁ s))) :
    ∫ z in Icc a b ×ˢ Icc 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H u z =
      lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, β a)) (fun t ↦ H (a, t))
          (fun t ↦ u (a, t)) (c₀ a) (c₁ a) -
        lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, β b)) (fun t ↦ H (b, t))
          (fun t ↦ u (b, t)) (c₀ b) (c₁ b) -
        (∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) +
        ∫ s in a..b, deriv (fun r ↦ (β r : ℝ)) s * F (f₁ (c₁ s), β s) := by
  have hα : mextDeriv (-θ).val = σ.val := by
    rw [hθ, Submodule.coe_neg, Submodule.coe_neg, mextDeriv_neg, mextDerivₗ_apply]
  -- The motion `(s, y) ↦ φ_{β s} (f₁ y)` of the second boundary condition.
  have hi₁ : MDifferentiable (𝓘(ℝ, ℝ).prod J) I (uncurry fun s y ↦ Φ (β s, f₁ y)) :=
    ((Φ.contMDiff.of_le (by simp)).comp
      ((hβ.comp contMDiff_fst).prodMk (hf₁.comp contMDiff_snd))).mdifferentiable one_ne_zero
  have hk₁ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) 1 (uncurry fun s y ↦ -k (y, β s)) :=
    (hk.comp (contMDiff_snd.prodMk (hβ.comp contMDiff_fst))).neg
  have key := hσ.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add hα hH hu
    (i₀ := fun _ ↦ i₀) (f₀ := fun _ y ↦ -h₀ y) (i₁ := fun s y ↦ Φ (β s, f₁ y))
    (f₁ := fun s y ↦ -k (y, β s)) (hi₀.comp mdifferentiable_snd) (hh₀.neg.comp contMDiff_snd)
    -- Both boundary maps pull `-θ` back to `d` of the negated primitive: the pullback is linear,
    -- and `d (-p) = -d p`.
    (fun _ ↦ by
      rw [Submodule.coe_neg, map_neg, hL₀, ← mextDeriv_neg, ← RoughForm.ofFunction_neg]
      rfl) hc₀ hi₁ hk₁
    (fun s ↦ by
      rw [Submodule.coe_neg, map_neg, hkL (β s), ← mextDeriv_neg, ← RoughForm.ofFunction_neg]
      rfl) hc₁ hab hu₀ hu₁
  rw [key, Submodule.coe_neg]
  -- The first Lagrangian is fixed, and the second has the moving-primitive terms `hK`.
  simp only [movingPrimitiveTerm_const, intervalIntegral.integral_zero, hK,
    intervalIntegral.integral_neg, zero_sub, neg_neg]

/-! ### Energy bounds -/

/-- A time reparametrization `β` with `β = 0` on `s ≤ a` and `β = 1` on `s ≥ b` has derivative `0`
outside `(a, b)`. -/
private theorem deriv_coe_eq_zero_of_notMem_Ioo {β : ℝ → unitInterval} {a b : ℝ}
    (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1) {s : ℝ} (hs : s ∉ Ioo a b) :
    deriv (fun r ↦ (β r : ℝ)) s = 0 := by
  refine deriv_coe_eq_zero_of_coe_notMem_Ioo β ?_
  rcases le_or_gt s a with hsa | hsa
  · simp [hβ₀ s hsa]
  · simp [hβ₁ s (not_lt.1 fun hsb ↦ hs ⟨hsa, hsb⟩)]

/-- For a time reparametrization `β` with `β = 0` on `s ≤ a` and `β = 1` on `s ≥ b`, an integrand
`β' s * g s` vanishes outside `[a, b]`, so its integral over `ℝ` is its integral over `[a, b]`. -/
private theorem integral_deriv_mul_eq_intervalIntegral {β : ℝ → unitInterval} {a b : ℝ}
    (hab : a ≤ b) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1) (g : ℝ → ℝ) :
    ∫ s, deriv (fun r ↦ (β r : ℝ)) s * g s = ∫ s in a..b, deriv (fun r ↦ (β r : ℝ)) s * g s := by
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_]
  rw [deriv_coe_eq_zero_of_notMem_Ioo hβ₀ hβ₁ fun h ↦ hs (Ioo_subset_Ioc_self h), zero_mul]

/-- For a monotone `C¹` time reparametrization `β`, if `g ≤ B ∘ β` on `[a, b]`, then the
integral of `β' s * g s` over `[a, b]` is at most the integral of `B` from `β a` to `β b`. -/
private theorem integral_deriv_mul_le_integral {β : ℝ → unitInterval}
    (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β) {g B : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (hB : IntervalIntegrable B volume (β a) (β b))
    (hgB : ∀ s ∈ Icc a b, g s ≤ B (β s)) :
    ∫ s in a..b, deriv (fun r ↦ (β r : ℝ)) s * g s ≤ ∫ t in (β a : ℝ)..(β b), B t := by
  have hβc : ContDiff ℝ 1 fun r ↦ (β r : ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtypeVal_Icc.comp hβ)
  simp only [mul_comm (deriv _ _)]
  exact TauCeti.intervalIntegral.integral_mul_deriv_le_integral_of_le_comp hab
    hβc.continuous.continuousOn (fun x _ ↦ (hβc.differentiable one_ne_zero x).hasDerivAt)
    (fun _ _ ↦ ((Subtype.mono_coe _).comp hβm).deriv_nonneg)
    ((hg.mul (hβc.continuous_deriv le_rfl)).intervalIntegrable a b) hB
    fun s hs ↦ hgB s (Ioo_subset_Icc_self hs)

omit [FiniteDimensional ℝ E] in
/-- Along a filter on which the time reparametrization `β` is eventually `t₀`, the actions of the
paths `u(s, ·)` from `L₀` to the moving Lagrangian `φ_{β s}(L₁)`, computed with the primitives
`-h₀` and `-k (·, β s)`, converge to the action of the limit path for the primitives `-h₀` and
`-k (·, t₀)` when the paths converge in `C¹` and the lifts of their endpoints converge. -/
private theorem tendsto_lagrangianPathAction_of_eventually_eq {H : ℝ → M → ℝ}
    (hH : Continuous (uncurry H)) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {h₀ : N₀ → ℝ} (hh₀ : Continuous h₀) {k : N × unitInterval → ℝ} (hk : Continuous k)
    {β : ℝ → unitInterval} {c₀ : ℝ → N₀} {c₁ : ℝ → N} {l : Filter ℝ} [l.IsCountablyGenerated]
    {t₀ : unitInterval} (hβl : ∀ᶠ s in l, β s = t₀) {x : ℝ → M}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    {p₀ : N₀} {p₁ : N} (hp₀ : Tendsto c₀ l (𝓝 p₀)) (hp₁ : Tendsto c₁ l (𝓝 p₁)) :
    Tendsto (fun s ↦ lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, β s)) H
      (fun t ↦ u (s, t)) (c₀ s) (c₁ s)) l
      (𝓝 (lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, t₀)) H x p₀ p₁)) := by
  have hθ₀ : IsSmoothForm I 0 (-θ.val) := by
    simpa only [Submodule.coe_neg] using (-θ).isSmoothForm.of_le (by simp)
  refine (tendsto_lagrangianPathAction (f₀ := fun y ↦ -h₀ y) (f₁ := fun y ↦ -k (y, t₀)) hθ₀
    hh₀.neg (hk.comp (continuous_id.prodMk continuous_const)).neg hH
    (.of_forall fun _ ↦ hu.comp (contDiff_const.prodMk contDiff_id).contMDiff) hlim hp₀ hp₁).congr'
    ?_
  filter_upwards [hβl] with s hs
  rw [hs]

/-- **The action shift of a continuation strip with boundary on a Hamiltonian isotopy.** Under the
hypotheses of
`integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_movingPrimitiveTerm`,
let the time reparametrization `β` be monotone and `F` continuous, and let `u` solve the Floer
equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` on `[a, b] × [0, 1]` for almost complex structures
`J_z` tamed by `σ`. If the Hamiltonian at the boundary point is bounded by a function `B` of the
current time, `F (f₁ (c₁ s), β s) ≤ B (β s)` for `s ∈ [a, b]`, with `B` integrable between `β a`
and `β b`, then the action of the path at `s = b` is at most the action of the path at `s = a`,
minus the integral of `∂_s H` along `u`, plus `∫ B` from `β a` to `β b`. -/
theorem lagrangianPathAction_le_lagrangianPathAction_sub_integral_add_of_movingPrimitiveTerm
    (hσ : σ.IsNondegenerate) (hθ : σ = -mextDerivₗ I 1 θ) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {i₀ : N₀ → M} {h₀ : N₀ → ℝ}
    (hi₀ : MDifferentiable I₀ I i₀) (hh₀ : ContMDiff I₀ 𝓘(ℝ) 1 h₀)
    (hL₀ : mpullback I₀ I i₀ θ.val = mextDeriv (RoughForm.ofFunction I₀ h₀)) {c₀ : ℝ → N₀}
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) {f₁ : N → M} (hf₁ : ContMDiff J I 1 f₁)
    {k : N × unitInterval → ℝ} (hk : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) 1 k)
    (hkL : ∀ t, mpullback J I (fun y ↦ Φ (t, f₁ y)) θ.val =
      mextDeriv (RoughForm.ofFunction J fun y ↦ k (y, t)))
    {β : ℝ → unitInterval} (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β)
    (hK : ∀ s y, movingPrimitiveTerm (-θ.val) (fun s y ↦ Φ (β s, f₁ y))
      (fun s y ↦ -k (y, β s)) s y = -(deriv (fun r ↦ (β r : ℝ)) s * F (f₁ y, β s)))
    (hF : Continuous F) {c₁ : ℝ → N} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) J 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = Φ (β s, f₁ (c₁ s)))
    (Jz : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hσ.symplecticFormAt (u z)).Tames (Jz z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      Jz z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (H z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume (β a) (β b))
    (hFB : ∀ s ∈ Icc a b, F (f₁ (c₁ s), β s) ≤ B (β s)) :
    lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, β b)) (fun t ↦ H (b, t))
        (fun t ↦ u (b, t)) (c₀ b) (c₁ b) ≤
      lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, β a)) (fun t ↦ H (a, t))
          (fun t ↦ u (a, t)) (c₀ a) (c₁ a) -
        (∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) +
        ∫ t in (β a : ℝ)..(β b), B t := by
  have h :=
    integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_movingPrimitiveTerm
      hσ hθ hH hu hi₀ hh₀ hL₀ hc₀ hf₁ hk hkL hβ hK hc₁ hab hu₀ hu₁
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hσ.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  have hbound := integral_deriv_mul_le_integral hβ hβm (g := fun s ↦ F (f₁ (c₁ s), β s))
    (hF.comp ((hf₁.continuous.comp hc₁.continuous).prodMk hβ.continuous)) hab hB hFB
  linarith

/-- **The action shift of a Floer strip with boundary on a Hamiltonian isotopy.** Let `σ = -dθ`
be nondegenerate on a finite-dimensional manifold, `H` a `C¹` time-dependent Hamiltonian and `u` a
`C²` map. Let `L₀` be the image of a differentiable map `i₀` with `i₀^* θ = d h₀`, and let the
second boundary condition move with the diffeotopy `φ_t`: `u(s, 1) = φ_{β s}(f₁ (c₁ s))` for a
monotone `C¹` time reparametrization `β : ℝ → [0, 1]` with `β = 0` on `s ≤ a` and `β = 1` on
`s ≥ b`. Let `k` be a `C¹` function on `N × [0, 1]` with `(φ_t ∘ f₁)^* θ = d k (·, t)` for every
`t`, such that the moving-primitive terms of `s ↦ φ_{β s} ∘ f₁` are `-β' s · F (f₁ y, β s)` for a
continuous `F`; when `φ_t` has the Hamiltonian `F`, read along the motion, and `f₁` is an exact
Lagrangian map, such a `k` is supplied by
`IsExactLagrangianMap.exists_movingPrimitiveTerm_eq_of_hasHamiltonian`. Suppose that `u` solves the
Floer equation `∂_s u + J_z (∂_t u - X_{H_t}(u)) = 0` on `ℝ × [0, 1]` for almost complex
structures `J_z` tamed by `σ`, and that its paths `u(s, ·)` converge in `C¹` to `x₀` as `s → -∞`
and to `x₁` as `s → ∞`, with the lifts of their endpoints converging to `p₀`, `p₁` and to `q₀`,
`q₁`. If `F (f₁ (c₁ s), β s) ≤ B (β s)` for `s ∈ [a, b]`, with `B` integrable on `[0, 1]`, then the
action of `x₁`, a path from `L₀` to `φ₁(L₁)`, is at most the action of `x₀`, a path from `L₀` to
`L₁`, plus `∫₀¹ B`. The actions are computed with the primitive `-θ` of `σ` and the primitives
`-h₀` of `L₀` and `-k (·, 0)` of `L₁`, respectively `-k (·, 1)` of `φ₁(L₁)`. -/
theorem lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_of_movingPrimitiveTerm
    (hσ : σ.IsNondegenerate) (hθ : σ = -mextDerivₗ I 1 θ) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {i₀ : N₀ → M} {h₀ : N₀ → ℝ}
    (hi₀ : MDifferentiable I₀ I i₀) (hh₀ : ContMDiff I₀ 𝓘(ℝ) 1 h₀)
    (hL₀ : mpullback I₀ I i₀ θ.val = mextDeriv (RoughForm.ofFunction I₀ h₀)) {c₀ : ℝ → N₀}
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) {f₁ : N → M} (hf₁ : ContMDiff J I 1 f₁)
    {k : N × unitInterval → ℝ} (hk : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) 1 k)
    (hkL : ∀ t, mpullback J I (fun y ↦ Φ (t, f₁ y)) θ.val =
      mextDeriv (RoughForm.ofFunction J fun y ↦ k (y, t)))
    {β : ℝ → unitInterval} (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β) {a b : ℝ}
    (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hK : ∀ s y, movingPrimitiveTerm (-θ.val) (fun s y ↦ Φ (β s, f₁ y))
      (fun s y ↦ -k (y, β s)) s y = -(deriv (fun r ↦ (β r : ℝ)) s * F (f₁ y, β s)))
    (hF : Continuous F) {c₁ : ℝ → N} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) J 1 c₁)
    (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s, u (s, 1) = Φ (β s, f₁ (c₁ s)))
    (Jz : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hσ.symplecticFormAt (u z)).Tames (Jz z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      Jz z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {p₀ q₀ : N₀} {p₁ q₁ : N} (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 1)
    (hFB : ∀ s ∈ Icc a b, F (f₁ (c₁ s), β s) ≤ B (β s)) :
    lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 1)) H x₁ q₀ q₁ ≤
      lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 0)) H x₀ p₀ p₁ +
        ∫ t in (0 : ℝ)..1, B t := by
  have hab : a ≤ b := by
    by_contra hba
    simpa [hβ₀ b (le_of_not_ge hba)] using hβ₁ b le_rfl
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun (w : ℝ × ℝ) ↦ H w.2) :=
    hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hg : Continuous fun s ↦ F (f₁ (c₁ s), β s) :=
    hF.comp ((hf₁.continuous.comp hc₁.continuous).prodMk hβ.continuous)
  -- The boundary term over `[a, b]`, where `β` moves from `0` to `1`, is at most `∫₀¹ B`.
  have hbound := integral_deriv_mul_le_integral hβ hβm hg hab
    (by simpa [hβ₀ a le_rfl, hβ₁ b le_rfl] using hB) hFB
  rw [hβ₀ a le_rfl, hβ₁ b le_rfl, Set.Icc.coe_zero, Set.Icc.coe_one] at hbound
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto
    ((tendsto_lagrangianPathAction_of_eventually_eq hH.continuous (hu.of_le one_le_two)
      hh₀.continuous hk.continuous ((eventually_ge_atTop b).mono hβ₁) hlim₁ hq₀ hq₁).comp hn)
    (((tendsto_lagrangianPathAction_of_eventually_eq hH.continuous (hu.of_le one_le_two)
      hh₀.continuous hk.continuous ((eventually_le_atBot a).mono hβ₀) hlim₀ hp₀ hp₁).comp
        (tendsto_neg_atTop_atBot.comp hn)).add_const _) ?_
  -- On each rectangle `[-n, n] × [0, 1]` containing `[a, b] × [0, 1]`, the energy identity and the
  -- nonnegativity of the energy give the estimate.
  filter_upwards [hn.eventually_ge_atTop (-a), hn.eventually_ge_atTop b] with n hna hnb
  have hsub : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have h :=
    integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_movingPrimitiveTerm
      hσ hθ hH' hu hi₀ hh₀ hL₀ hc₀ hf₁ hk hkL hβ hK hc₁ (neg_le_self n.cast_nonneg)
      (fun s _ ↦ hu₀ s) fun s _ ↦ hu₁ s
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hσ.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJ z (hsub hz))
      (hfloer z (hsub hz))
  -- Outside `[a, b]` the reparametrization does not move, so the boundary term over `[-n, n]` is
  -- the one over `[a, b]`.
  rw [← integral_deriv_mul_eq_intervalIntegral (neg_le_self n.cast_nonneg)
      (fun s hs ↦ hβ₀ s (hs.trans (neg_le.1 hna))) (fun s hs ↦ hβ₁ s (hnb.trans hs)),
    integral_deriv_mul_eq_intervalIntegral hab hβ₀ hβ₁,
    hβ₀ _ (neg_le.1 hna), hβ₁ _ hnb, show (fun t ↦ H t) = H from rfl] at h
  simp only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, sub_zero] at h
  simp only [Function.comp_apply, hβ₀ _ (neg_le.1 hna), hβ₁ _ hnb]
  linarith

/-- **The energy bound of a Floer strip with boundary on a Hamiltonian isotopy.** Under the
hypotheses of
`lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_of_movingPrimitiveTerm`, the energy
of `u` is at most the action of `x₀` minus the action of `x₁` plus `∫₀¹ B`. The bound depends on
`u` only through its asymptotic chords and the bound `B`, so all such strips between two given
chords have uniformly bounded energy. -/
theorem lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_movingPrimitiveTerm
    (hσ : σ.IsNondegenerate) (hθ : σ = -mextDerivₗ I 1 θ) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {i₀ : N₀ → M} {h₀ : N₀ → ℝ}
    (hi₀ : MDifferentiable I₀ I i₀) (hh₀ : ContMDiff I₀ 𝓘(ℝ) 1 h₀)
    (hL₀ : mpullback I₀ I i₀ θ.val = mextDeriv (RoughForm.ofFunction I₀ h₀)) {c₀ : ℝ → N₀}
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) {f₁ : N → M} (hf₁ : ContMDiff J I 1 f₁)
    {k : N × unitInterval → ℝ} (hk : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) 1 k)
    (hkL : ∀ t, mpullback J I (fun y ↦ Φ (t, f₁ y)) θ.val =
      mextDeriv (RoughForm.ofFunction J fun y ↦ k (y, t)))
    {β : ℝ → unitInterval} (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β) {a b : ℝ}
    (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hK : ∀ s y, movingPrimitiveTerm (-θ.val) (fun s y ↦ Φ (β s, f₁ y))
      (fun s y ↦ -k (y, β s)) s y = -(deriv (fun r ↦ (β r : ℝ)) s * F (f₁ y, β s)))
    (hF : Continuous F) {c₁ : ℝ → N} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) J 1 c₁)
    (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s, u (s, 1) = Φ (β s, f₁ (c₁ s)))
    (Jz : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hσ.symplecticFormAt (u z)).Tames (Jz z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      Jz z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {p₀ q₀ : N₀} {p₁ q₁ : N} (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 1)
    (hFB : ∀ s ∈ Icc a b, F (f₁ (c₁ s), β s) ≤ B (β s)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ENNReal.ofReal
        (lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 0)) H x₀ p₀ p₁ -
          lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 1)) H x₁ q₀ q₁ +
          ∫ t in (0 : ℝ)..1, B t) := by
  have hab : a ≤ b := by
    by_contra hba
    simpa [hβ₀ b (le_of_not_ge hba)] using hβ₁ b le_rfl
  have hα : mextDeriv (-θ).val = σ.val := by
    rw [hθ, Submodule.coe_neg, Submodule.coe_neg, mextDeriv_neg, mextDerivₗ_apply]
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun (w : ℝ × ℝ) ↦ H w.2) :=
    hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hβc : ContDiff ℝ 1 fun r ↦ (β r : ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtypeVal_Icc.comp hβ)
  have hg : Continuous fun s ↦ F (f₁ (c₁ s), β s) :=
    hF.comp ((hf₁.continuous.comp hc₁.continuous).prodMk hβ.continuous)
  -- The motion `(s, y) ↦ φ_{β s} (f₁ y)` of the second boundary condition and its primitives.
  have hi₁ : MDifferentiable (𝓘(ℝ, ℝ).prod J) I (uncurry fun s y ↦ Φ (β s, f₁ y)) :=
    ((Φ.contMDiff.of_le (by simp)).comp
      ((hβ.comp contMDiff_fst).prodMk (hf₁.comp contMDiff_snd))).mdifferentiable one_ne_zero
  have hk₁ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) 1 (uncurry fun s y ↦ -k (y, β s)) :=
    (hk.comp (contMDiff_snd.prodMk (hβ.comp contMDiff_fst))).neg
  -- The boundary term is supported in `[a, b]`, hence integrable.
  have hint : Integrable fun s ↦ deriv (fun r ↦ (β r : ℝ)) s * F (f₁ (c₁ s), β s) :=
    (((hβc.continuous_deriv le_rfl).mul hg).continuousOn.integrableOn_Icc (a := a) (b := b)
      ).integrable_of_forall_notMem_eq_zero fun s hs ↦ by
        rw [Pi.mul_apply,
          deriv_coe_eq_zero_of_notMem_Ioo hβ₀ hβ₁ fun h ↦ hs (Ioo_subset_Icc_self h), zero_mul]
  have key :=
    hσ.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral_add hα hH' hu
      (i₀ := fun _ ↦ i₀) (f₀ := fun _ y ↦ -h₀ y) (i₁ := fun s y ↦ Φ (β s, f₁ y))
      (f₁ := fun s y ↦ -k (y, β s)) (hi₀.comp mdifferentiable_snd) (hh₀.neg.comp contMDiff_snd)
      -- Both boundary maps pull `-θ` back to `d` of the negated primitive.
      (fun _ ↦ by
        rw [Submodule.coe_neg, map_neg, hL₀, ← mextDeriv_neg, ← RoughForm.ofFunction_neg]
        rfl) hc₀ hi₁ hk₁
      (fun s ↦ by
        rw [Submodule.coe_neg, map_neg, hkL (β s), ← mextDeriv_neg, ← RoughForm.ofFunction_neg]
        rfl) hc₁ hu₀ hu₁ Jz hJ hfloer
      (by simp [fderiv_cylindrical_apply_stdComplexLineReal]) (by simp)
      (by simp only [Submodule.coe_neg, hK]; exact hint.neg)
      (tendsto_lagrangianPathAction_of_eventually_eq hH.continuous (hu.of_le one_le_two)
        hh₀.continuous hk.continuous ((eventually_le_atBot a).mono hβ₀) hlim₀ hp₀ hp₁)
      (tendsto_lagrangianPathAction_of_eventually_eq hH.continuous (hu.of_le one_le_two)
        hh₀.continuous hk.continuous ((eventually_ge_atTop b).mono hβ₁) hlim₁ hq₀ hq₁)
  -- The boundary term over `[a, b]`, where `β` moves from `0` to `1`, is at most `∫₀¹ B`.
  have hbound := integral_deriv_mul_le_integral hβ hβm hg hab
    (by simpa [hβ₀ a le_rfl, hβ₁ b le_rfl] using hB) hFB
  rw [hβ₀ a le_rfl, hβ₁ b le_rfl, Set.Icc.coe_zero, Set.Icc.coe_one,
    ← integral_deriv_mul_eq_intervalIntegral hab hβ₀ hβ₁] at hbound
  rw [key]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Submodule.coe_neg, movingPrimitiveTerm_const, hK,
    fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, integral_neg, sub_zero, zero_sub,
    neg_neg] at hbound ⊢
  linarith

/-! ### The Hofer norm on a compact manifold -/

section Compact

variable [CompactSpace M]

/-- **The action shift of a Floer strip with boundary on a Hamiltonian isotopy is at most `E⁺`.**
Under the hypotheses of
`lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_of_movingPrimitiveTerm` without the
bound `B`, on a compact manifold, the action of `x₁` is at most the action of `x₀` plus
`E⁺ = ∫₀¹ max_x F (x, t) dt` (`TauCeti.hoferPlus`, with time extended constantly outside
`[0, 1]`). Since each `φ_t` is a bijection, `max_x F (x, t)` is also the maximum of the
Hamiltonian `F_t ∘ φ_t⁻¹` at the current position, so `E⁺` is the positive part of the Hofer norm
of the isotopy. -/
theorem lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus_of_movingPrimitiveTerm
    (hσ : σ.IsNondegenerate) (hθ : σ = -mextDerivₗ I 1 θ) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {i₀ : N₀ → M} {h₀ : N₀ → ℝ}
    (hi₀ : MDifferentiable I₀ I i₀) (hh₀ : ContMDiff I₀ 𝓘(ℝ) 1 h₀)
    (hL₀ : mpullback I₀ I i₀ θ.val = mextDeriv (RoughForm.ofFunction I₀ h₀)) {c₀ : ℝ → N₀}
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) {f₁ : N → M} (hf₁ : ContMDiff J I 1 f₁)
    {k : N × unitInterval → ℝ} (hk : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) 1 k)
    (hkL : ∀ t, mpullback J I (fun y ↦ Φ (t, f₁ y)) θ.val =
      mextDeriv (RoughForm.ofFunction J fun y ↦ k (y, t)))
    {β : ℝ → unitInterval} (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β) {a b : ℝ}
    (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hK : ∀ s y, movingPrimitiveTerm (-θ.val) (fun s y ↦ Φ (β s, f₁ y))
      (fun s y ↦ -k (y, β s)) s y = -(deriv (fun r ↦ (β r : ℝ)) s * F (f₁ y, β s)))
    (hF : Continuous F) {c₁ : ℝ → N} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) J 1 c₁)
    (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s, u (s, 1) = Φ (β s, f₁ (c₁ s)))
    (Jz : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hσ.symplecticFormAt (u z)).Tames (Jz z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      Jz z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {p₀ q₀ : N₀} {p₁ q₁ : N} (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 1)) H x₁ q₀ q₁ ≤
      lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 0)) H x₀ p₀ p₁ +
        hoferPlus fun t x ↦ F (x, projIcc 0 1 zero_le_one t) := by
  -- On a compact manifold `t ↦ max_x F (x, t)` is continuous and bounds `F`.
  have hc : Continuous fun t : ℝ ↦ ⨆ x, F (x, projIcc 0 1 zero_le_one t) :=
    Continuous.iSup_of_compactSpace
      (hF.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  have hle (y : M) (t : unitInterval) : F (y, t) ≤ ⨆ x, F (x, projIcc 0 1 zero_le_one t) := by
    rw [projIcc_val]
    exact (hF.comp (continuous_id.prodMk continuous_const)).le_ciSup_of_compactSpace y
  rw [hoferPlus_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_of_movingPrimitiveTerm hσ hθ hH
    hu hi₀ hh₀ hL₀ hc₀ hf₁ hk hkL hβ hβm hβ₀ hβ₁ hK hF hc₁ hu₀ hu₁ Jz hJ hfloer hlim₀ hlim₁ hp₀ hp₁
    hq₀ hq₁ (hc.intervalIntegrable 0 1) fun s _ ↦ hle _ _

/-- **The energy bound of a Floer strip with boundary on a Hamiltonian isotopy, in terms of
`E⁺`.** Under the hypotheses of
`lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus_of_movingPrimitiveTerm`, the energy of
`u` is at most the action of `x₀` minus the action of `x₁` plus
`E⁺ = ∫₀¹ max_x F (x, t) dt`. So all such strips between two given chords have uniformly
bounded energy. -/
theorem
    lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_hoferPlus_of_movingPrimitiveTerm
    (hσ : σ.IsNondegenerate) (hθ : σ = -mextDerivₗ I 1 θ) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {i₀ : N₀ → M} {h₀ : N₀ → ℝ}
    (hi₀ : MDifferentiable I₀ I i₀) (hh₀ : ContMDiff I₀ 𝓘(ℝ) 1 h₀)
    (hL₀ : mpullback I₀ I i₀ θ.val = mextDeriv (RoughForm.ofFunction I₀ h₀)) {c₀ : ℝ → N₀}
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) {f₁ : N → M} (hf₁ : ContMDiff J I 1 f₁)
    {k : N × unitInterval → ℝ} (hk : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) 1 k)
    (hkL : ∀ t, mpullback J I (fun y ↦ Φ (t, f₁ y)) θ.val =
      mextDeriv (RoughForm.ofFunction J fun y ↦ k (y, t)))
    {β : ℝ → unitInterval} (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β) {a b : ℝ}
    (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hK : ∀ s y, movingPrimitiveTerm (-θ.val) (fun s y ↦ Φ (β s, f₁ y))
      (fun s y ↦ -k (y, β s)) s y = -(deriv (fun r ↦ (β r : ℝ)) s * F (f₁ y, β s)))
    (hF : Continuous F) {c₁ : ℝ → N} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) J 1 c₁)
    (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s, u (s, 1) = Φ (β s, f₁ (c₁ s)))
    (Jz : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hσ.symplecticFormAt (u z)).Tames (Jz z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      Jz z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        σ.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {p₀ q₀ : N₀} {p₁ q₁ : N} (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ENNReal.ofReal
        (lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 0)) H x₀ p₀ p₁ -
          lagrangianPathAction (-θ.val) (fun y ↦ -h₀ y) (fun y ↦ -k (y, 1)) H x₁ q₀ q₁ +
          hoferPlus fun t x ↦ F (x, projIcc 0 1 zero_le_one t)) := by
  -- On a compact manifold `t ↦ max_x F (x, t)` is continuous and bounds `F`.
  have hc : Continuous fun t : ℝ ↦ ⨆ x, F (x, projIcc 0 1 zero_le_one t) :=
    Continuous.iSup_of_compactSpace
      (hF.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  have hle (y : M) (t : unitInterval) : F (y, t) ≤ ⨆ x, F (x, projIcc 0 1 zero_le_one t) := by
    rw [projIcc_val]
    exact (hF.comp (continuous_id.prodMk continuous_const)).le_ciSup_of_compactSpace y
  rw [hoferPlus_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_movingPrimitiveTerm hσ hθ
    hH hu hi₀ hh₀ hL₀ hc₀ hf₁ hk hkL hβ hβm hβ₀ hβ₁ hK hF hc₁ hu₀ hu₁ Jz hJ hfloer hlim₀ hlim₁ hp₀
    hp₁ hq₀ hq₁ (hc.intervalIntegrable 0 1) fun s _ ↦ hle _ _

end Compact

end SmoothTwoForm.IsNondegenerate

end TauCeti
