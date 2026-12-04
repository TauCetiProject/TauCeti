/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.StripAction
public import TauCeti.Geometry.Symplectic.Lagrangian.Hamiltonian
public import TauCeti.Geometry.Manifold.Instances.Icc.Curve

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

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `IsExactLagrangianMap.exists_movingPrimitiveTerm_eq_of_hasHamiltonian`: the moving-primitive
  term of `s ↦ φ_{β s} ∘ f` is `-β' s F (f y, β s)`.
* `integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_movingPrimitiveTerm`:
  the energy identity of a continuation strip with boundary on a Hamiltonian isotopy, for moving
  primitives with the moving-primitive terms above.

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

namespace Diffeotopy

/-- A function of time given by `K u = c + ∫₀ᵘ (θ(X_v (φ_v x)) - F (x, v)) dv` on `[0, 1]` has, at
every interior time `t`, the derivative `θ(X_t (φ_t x)) - F (x, t)`. -/
private theorem hasDerivAt_of_eq_add_integral (θ : SmoothForm I M ℝ 1)
    {F : M × unitInterval → ℝ} (hF : Continuous F) (x : M) {K : ℝ → ℝ} {c : ℝ}
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, K u = c +
      ∫ v in (0 : ℝ)..u, (θ.val (Φ (projIcc 0 1 zero_le_one v, x))
          (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one v) (Φ (projIcc 0 1 zero_le_one v, x))) -
        F (x, projIcc 0 1 zero_le_one v)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt K (θ.val (Φ (projIcc 0 1 zero_le_one t, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one t) (Φ (projIcc 0 1 zero_le_one t, x))) -
      F (x, projIcc 0 1 zero_le_one t)) t := by
  have hFc : Continuous fun v ↦ F (x, projIcc 0 1 zero_le_one v) :=
    hF.comp (continuous_const.prodMk continuous_projIcc)
  have hint : IntervalIntegrable (fun v ↦ θ.val (Φ (projIcc 0 1 zero_le_one v, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one v) (Φ (projIcc 0 1 zero_le_one v, x))) -
      F (x, projIcc 0 1 zero_le_one v)) volume 0 t := by
    refine IntervalIntegrable.sub ((Φ.intervalIntegrable_apply_velocity θ x).mono_set ?_)
      (hFc.intervalIntegrable 0 t)
    rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2.le
  have hcont : ContinuousOn (fun v ↦ θ.val (Φ (projIcc 0 1 zero_le_one v, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one v) (Φ (projIcc 0 1 zero_le_one v, x))) -
      F (x, projIcc 0 1 zero_le_one v)) (Ioo 0 1) := fun v hv ↦
    ((Φ.continuousAt_apply_velocity θ x hv).sub hFc.continuousAt).continuousWithinAt
  -- The fundamental theorem of calculus, on the interior of `[0, 1]` where `K` is the integral.
  refine ((intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((Φ.continuousAt_apply_velocity θ x ht).sub hFc.continuousAt)).const_add
      c).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact hK u (Ioo_subset_Icc_self hu)

end Diffeotopy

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
  have hK := Diffeotopy.hasDerivAt_of_eq_add_integral θ hΦ.contMDiff.continuous (f y)
    (K := fun u ↦ k (y, projIcc 0 1 zero_le_one u)) (c := h y)
    (fun u hu ↦ (hkint y _).trans (by rw [projIcc_of_mem _ hu])) hβs
  have hfun : (fun t : unitInterval ↦ k (y, t)) =
      (fun u ↦ k (y, projIcc 0 1 zero_le_one u)) ∘ Subtype.val :=
    funext fun t ↦ by rw [Function.comp_apply, projIcc_val]
  rw [hfun, hK.mvfderiv_comp_subtypeVal_Icc_one, projIcc_val]
  ring

/-- If a map `g` pulls `θ` back to the differential of `p`, as an exact Lagrangian map with
primitive `p` does, then it pulls `-θ` back to the differential of `-p`: the convention of
`TauCeti.lagrangianPathAction`, for the primitive `-θ` of `σ = -dθ`. -/
private theorem mpullback_neg_eq_mextDeriv_neg {g : N → M} {p : N → ℝ}
    (hg : mpullback J I g θ.val = mextDeriv (RoughForm.ofFunction J p)) :
    mpullback J I g (-θ.val) = mextDeriv (RoughForm.ofFunction J fun y ↦ -p y) := by
  have hp : (fun y ↦ -p y) = (-1 : ℝ) • p := funext fun y ↦ by simp
  rw [hp, RoughForm.ofFunction_smul, mextDeriv_smul, ← hg, ← mpullback_smul, neg_one_smul]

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
    (fun _ ↦ by rw [Submodule.coe_neg]; exact mpullback_neg_eq_mextDeriv_neg hL₀) hc₀ hi₁ hk₁
    (fun s ↦ by rw [Submodule.coe_neg]; exact mpullback_neg_eq_mextDeriv_neg (hkL (β s))) hc₁ hab
    hu₀ hu₁
  rw [key, Submodule.coe_neg]
  -- The first Lagrangian is fixed, and the second has the moving-primitive terms `hK`.
  simp only [movingPrimitiveTerm_const, intervalIntegral.integral_zero, hK,
    intervalIntegral.integral_neg, zero_sub, neg_neg]

end SmoothTwoForm.IsNondegenerate

end TauCeti
