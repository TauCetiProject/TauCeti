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

`E(u; [a, b] × [0, 1]) = A_a - A_b - ∫ ∂_s H(u) + ∫ₐᵇ β' s · F (f₁ (c₁ s), β s) ds`

(`integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_hasHamiltonian`),
where `u (s, 1) = φ_{β s} (f₁ (c₁ s))` and `A_s` is the action of the path `u (s, ·)` computed with
the moving primitive at time `β s`. With `H_t = F_t ∘ φ_t⁻¹` the Hamiltonian at the current
position, the last term is `∫ β' s · H_{β s} (u (s, 1)) ds`, which is bounded by the oscillation of
`H` when `β` is monotone. This is the action and energy bookkeeping of the continuation maps
between the Floer complexes of `(L₀, L₁)` and `(L₀, φ₁(L₁))`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `IsExactLagrangianMap.exists_movingPrimitiveTerm_eq_of_hasHamiltonian`: the moving-primitive
  term of `s ↦ φ_{β s} ∘ f` is `-β' s F (f y, β s)`.
* `integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_hasHamiltonian`:
  the energy identity of a continuation strip with boundary on a Hamiltonian isotopy.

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

omit [IsManifold I ∞ M] in
/-- The trajectory `u ↦ φ_u x`, over real times clamped to `[0, 1]`, is the motion along the
segment `u ↦ (x, u)`. -/
private theorem trajectory_eq_cylinderMap_comp (x : M) :
    (fun u ↦ Φ (projIcc 0 1 zero_le_one u, x)) =
      Φ.cylinderMap ∘ fun u ↦ (x, projIcc 0 1 zero_le_one u) :=
  funext fun u ↦ (cylinderMap_apply Φ (x, projIcc 0 1 zero_le_one u)).symm

omit [IsManifold I ∞ M] in
/-- At an interior time `t`, a one-form `θ` takes the same value on the velocity of the trajectory
`u ↦ φ_u x`, as a curve of real times, as on the velocity field `X_t (φ_t x) = ∂ₜ φ_t x`. -/
private theorem apply_curveVelocity_projIcc (θ : RoughForm I M ℝ 1) (x : M) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    θ (Φ (projIcc 0 1 zero_le_one t, x))
        (fun _ ↦ Manifold.curveVelocity I (fun u ↦ Φ (projIcc 0 1 zero_le_one u, x)) t) =
      θ (Φ (projIcc 0 1 zero_le_one t, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one t) (Φ (projIcc 0 1 zero_le_one t, x))) := by
  have hp : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) t :=
    mdifferentiableAt_projIcc ht
  have hc : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡∂ 1)) (fun u ↦ (x, projIcc 0 1 zero_le_one u)) t :=
    mdifferentiableAt_const.prodMk hp
  have hΨ : MDifferentiableAt (I.prod (𝓡∂ 1)) I Φ.cylinderMap (x, projIcc 0 1 zero_le_one t) :=
    Φ.contMDiff_cylinderMap.mdifferentiableAt (by simp)
  -- The segment `u ↦ (x, u)` has velocity `(0, ∂ₜ)` at interior times.
  have hd : mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1)) (fun u ↦ (x, projIcc 0 1 zero_le_one u)) t 1 =
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t))) := by
    rw [mfderiv_prodMk mdifferentiableAt_const hp]
    exact Prod.ext (congrArg (· 1) (mfderiv_const (I := 𝓘(ℝ)) (I' := I) (c := x) (x := t)))
      (mfderiv_projIcc_one ht)
  have hpt : Φ (projIcc 0 1 zero_le_one t, x) = Φ.cylinderMap (x, projIcc 0 1 zero_le_one t) :=
    (cylinderMap_apply Φ (x, projIcc 0 1 zero_le_one t)).symm
  rw [velocity_apply, hpt, Manifold.curveVelocity_apply, trajectory_eq_cylinderMap_comp]
  -- The tangent spaces at `(φ_u x)` and at the motion of `(x, u)` are both `E`, so the chain rule
  -- is applied by `exact` rather than `rw`.
  exact congrArg _ (funext fun _ ↦ (mfderiv_comp_apply t hΨ hc 1).trans (congrArg _ hd))

/-- At an interior time, a continuous one-form `θ` evaluated on the velocity field along the
trajectory of `x` is continuous in time. -/
private theorem continuousAt_apply_velocity (θ : SmoothForm I M ℝ 1) (x : M) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun u ↦ θ.val (Φ (projIcc 0 1 zero_le_one u, x))
      (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x)))) t := by
  have hγ : ContMDiffAt 𝓘(ℝ) I 1 (fun u ↦ Φ (projIcc 0 1 zero_le_one u, x)) t := by
    have hp : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) 1 (projIcc 0 1 zero_le_one) t :=
      (contMDiffOn_projIcc t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)
    rw [trajectory_eq_cylinderMap_comp]
    exact (Φ.contMDiff_cylinderMap.of_le (by simp)).contMDiffAt.comp t
      (contMDiffAt_const.prodMk hp)
  refine (continuousAt_apply_curveVelocity ((θ.isSmoothForm.of_le (by simp)).contMDiff _)
    hγ).congr ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact apply_curveVelocity_projIcc θ.val x hu

omit [IsManifold I ∞ M] in
/-- Along the reparametrized trajectory `s ↦ φ_{β s} x`, a one-form `θ` takes on the velocity the
value `β' s` times its value on the velocity field `X_{β s} (φ_{β s} x)`, also where `β` meets an
end of `[0, 1]`. -/
private theorem apply_curveVelocity_comp (θ : RoughForm I M ℝ 1) (x : M) {β : ℝ → unitInterval}
    {s : ℝ} (hβ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) β s) :
    θ (Φ (β s, x)) (fun _ ↦ Manifold.curveVelocity I (fun r ↦ Φ (β r, x)) s) =
      deriv (fun r ↦ (β r : ℝ)) s * θ (Φ (β s, x)) (fun _ ↦ Φ.velocity (β s) (Φ (β s, x))) := by
  have hc : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡∂ 1)) (fun r ↦ (x, β r)) s :=
    mdifferentiableAt_const.prodMk hβ
  have hΨ : MDifferentiableAt (I.prod (𝓡∂ 1)) I Φ.cylinderMap (x, β s) :=
    Φ.contMDiff_cylinderMap.mdifferentiableAt (by simp)
  -- The curve `σ ↦ (x, β σ)` has velocity `β' s • (0, ∂ₜ)`.
  have hd : mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1)) (fun r ↦ (x, β r)) s 1 =
      deriv (fun r ↦ (β r : ℝ)) s •
        (((0 : E), (1 : TangentSpace (𝓡∂ 1) (β s))) : TangentSpace (I.prod (𝓡∂ 1)) (x, β s)) := by
    rw [mfderiv_prodMk mdifferentiableAt_const hβ]
    exact Prod.ext ((congrArg (· 1) (mfderiv_const (I := 𝓘(ℝ)) (I' := I) (c := x) (x := s))).trans
      (smul_zero _).symm) (mfderiv_apply_one_eq_deriv_smul hβ)
  have hpt : Φ (β s, x) = Φ.cylinderMap (x, β s) := (cylinderMap_apply Φ (x, β s)).symm
  have hcomp : (fun r ↦ Φ (β r, x)) = Φ.cylinderMap ∘ fun r ↦ (x, β r) :=
    funext fun r ↦ (cylinderMap_apply Φ (x, β r)).symm
  rw [velocity_apply, hpt, Manifold.curveVelocity_apply, hcomp]
  -- The tangent spaces at `φ_{β s} x` and at the motion of `(x, β s)` are both `E`, so the chain
  -- rule is applied by `exact` rather than `rw`.
  have hv : mfderiv 𝓘(ℝ) I (Φ.cylinderMap ∘ fun r ↦ (x, β r)) s 1 =
      deriv (fun r ↦ (β r : ℝ)) s • mfderiv (I.prod (𝓡∂ 1)) I Φ.cylinderMap (x, β s)
        (((0 : E), (1 : TangentSpace (𝓡∂ 1) (β s))) : TangentSpace (I.prod (𝓡∂ 1)) (x, β s)) :=
    (mfderiv_comp_apply s hΨ hc 1).trans ((congrArg _ hd).trans (map_smul _ _ _))
  refine (congrArg _ (funext fun _ ↦ hv)).trans ?_
  exact ((θ _).map_smul_univ (fun _ ↦ deriv (fun r ↦ (β r : ℝ)) s) _).trans (by simp)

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
    ((continuousAt_apply_velocity θ x hv).sub hFc.continuousAt).continuousWithinAt
  -- The fundamental theorem of calculus, on the interior of `[0, 1]` where `K` is the integral.
  refine ((intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((continuousAt_apply_velocity θ x ht).sub hFc.continuousAt)).const_add c).congr_of_eventuallyEq
      ?_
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
    rw [mfderiv_apply_one_eq_deriv_smul (hβ s), map_smul, mvfderiv_eq_fderiv_apply] at h1
    -- `deriv` is `fderiv` on `1`, and the unit of the tangent space of `ℝ` is `1 : ℝ`.
    exact h1.trans (smul_eq_mul _ _)
  rw [movingPrimitiveTerm_def, Pi.neg_apply, neg_apply,
    deriv.fun_neg,
    Diffeotopy.apply_curveVelocity_comp θ.val (f y) (hβ s), hderiv, ← hb]
  by_cases hb0 : b = 0
  · rw [hb0, zero_mul, zero_mul, zero_mul]
    simp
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
`H(s, t, x)` and `u` a `C²` map. Let `L₀` be the image of an exact Lagrangian map `i₀` with
primitive `h₀`, and let the second boundary condition move along a Hamiltonian isotopy `φ_t` with
Hamiltonian `F`, read along the motion: `u(s, 1) = φ_{β s}(f₁ (c₁ s))` for a `C¹` time
reparametrization `β : ℝ → [0, 1]` and an exact Lagrangian map `f₁`, whose images `φ_t ∘ f₁` have
the moving primitives `k (·, t)` with the moving-primitive terms
`-β' s · F (f₁ y, β s)` of `IsExactLagrangianMap.exists_movingPrimitiveTerm_eq`. Then the Floer
energy of `u` over `[a, b] × [0, 1]` is

`A_a - A_b - ∫ ∂_s H(u) + ∫ₐᵇ β' s · F (f₁ (c₁ s), β s) ds`,

where `A_s` is the action of the path `u(s, ·)` for `H(s, ·)`, computed with the primitive `-θ` of
`σ` and the primitives `-h₀` and `-k (·, β s)` of the two Lagrangians. -/
theorem integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add_of_hasHamiltonian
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
  have hi₁ : MDifferentiable (𝓘(ℝ, ℝ).prod J) I (uncurry fun s y ↦ Φ (β s, f₁ y)) := by
    have hcomp : (uncurry fun s y ↦ Φ (β s, f₁ y)) =
        Φ.cylinderMap ∘ fun p : ℝ × N ↦ (f₁ p.2, β p.1) :=
      funext fun p ↦ (Diffeotopy.cylinderMap_apply Φ (f₁ p.2, β p.1)).symm
    rw [hcomp]
    exact ((Φ.contMDiff_cylinderMap.of_le (by simp)).comp
      ((hf₁.comp contMDiff_snd).prodMk (hβ.comp contMDiff_fst))).mdifferentiable one_ne_zero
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
