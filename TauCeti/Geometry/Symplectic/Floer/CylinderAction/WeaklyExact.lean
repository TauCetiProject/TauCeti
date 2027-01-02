/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# The energy of a Floer cylinder in a weakly exact symplectic manifold

Let `ω` be a nondegenerate two-form on a Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional space, weakly exact in the sense that its integral over every sphere vanishes
(`TauCeti.IsWeaklyExact`, the area half of symplectic asphericity), and let `H` be a `C¹`
time-dependent Hamiltonian. The action of a contractible loop `γ` is

`A_H(γ) = ∫ v^* ω - ∫₀¹ H(t, γ(t)) dt`

for any cap `v` of `γ` (`TauCeti.contractibleLoopAction`). A Floer cylinder is a map
`u : ℝ × ℝ → M`, `1`-periodic in `t`, solving `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` with the
convention `ι_{X_H} ω = dH`, for almost complex structures tamed by `ω`. Over a rectangle
`[a, b] × [0, 1]` its energy is the drop `A_H(u(a, ·)) - A_H(u(b, ·))` of the action
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`).
This file passes to the whole cylinder, as
`TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact` does for an exact form.

Suppose that the loops `u(s, ·)` converge in `C¹` to loops `x₀` as `s → -∞` and `x₁` as `s → ∞`,
and that `x₁` has a cap. The loops `u(s, ·)` near `s = ∞` are joined to `x₁` by short cylinders
(`TauCeti.exists_isLoopCylinder_of_tendsto`), so they have caps, and through `u`
every loop `u(s, ·)` has one; the limit `x₀` of contractible loops has a cap as well
(`TauCeti.exists_isCap_of_tendsto`). The actions of the loops `u(s, ·)` converge to those of the
asymptotic loops (`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`), which gives
the **energy identity**

`E(u) = A_H(x₀) - A_H(x₁)`

(`IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub` in
`TauCeti.SmoothTwoForm`), an instance of the identity `E(u) = L₀ - L₁` for any limits `L₀` and `L₁`
of the action at the two ends
(`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction` in
`TauCeti.SmoothTwoForm`), and the action of the output orbit is at most that of the input orbit
(`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_of_tendsto`). This is the
monotonicity behind the action filtration of the Floer complex on symplectically aspherical
targets. The same exhaustion gives the energy over a half-strip `(-∞, b] × [0, 1]` or
`[b, ∞) × [0, 1]` as the drop of the action between the limit at that end and the loop at `b`
(`IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction`,
`IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction` in
`TauCeti.SmoothTwoForm`), the energy of a Floer cylinder below or above a level of a breaking
sequence.

Without any convergence of the loops, the action along a Floer cylinder of finite energy, one loop
of which has a cap, is antitone in `s` and bounded, so it has limits at both ends
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub`: the energy of a
  Floer cylinder is the difference of the actions of its asymptotic loops.
* `IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`: the
  energy of a Floer cylinder is the drop between the limits of the action at its two ends.
  `IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction` is the
  same identity for the integral of an integrable energy density.
* `IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction`,
  `IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction`: the
  energy over a half-strip is the drop of the action between its end and its boundary loop.
* `IsNondegenerate.contractibleLoopAction_le_of_tendsto`: the action of the asymptotic loop at
  `s = ∞` is at most that at `s = -∞`.
* `forall_exists_isCap_and_tendsto_contractibleLoopAction`: if the loops of a map converge in
  `C¹` at both ends, to a capped loop at `s = ∞`, then all its loops have caps and their actions
  converge to those of the asymptotic loops.
* `IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub`: the
  energy over a rectangle `[a, b] × [0, 1]` is the drop of the action, as a Lebesgue integral.
* `IsNondegenerate.antitone_contractibleLoopAction`: the action decreases along a Floer
  cylinder.
* `IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop`: along a Floer
  cylinder of finite energy, one loop of which has a cap, the action has limits at both ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4 and Exercise 1.23 (the energy identity for Floer cylinders).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
-/

public section

noncomputable section

open Filter Function Set MeasureTheory
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder over a rectangle is the drop of the action.** Let `ω` be a
nondegenerate weakly exact two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent
Hamiltonian, and `u` a `C²` map, `1`-periodic in its second coordinate, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for almost complex structures `J z`
tamed by `ω`. If the loop `u(b, ·)` bounds a cap, the Floer energy of `u` over
`[a, b] × [0, 1]`, as the Lebesgue integral of the nonnegative energy density, is
`A_H(u(a, ·)) - A_H(u(b, ·))`. -/
theorem IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ∫⁻ z in Icc a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (contractibleLoopAction ω.val H (fun t ↦ u (a, t)) -
        contractibleLoopAction ω.val H (fun t ↦ u (b, t))) := by
  rw [← hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper hab hv]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((hω.continuous_floerEnergyDensity_zero_left
      (Floer.contMDiff_uncurry_comp_snd hH) (hu.of_le one_le_two)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
      hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz))).symm

omit [I.Boundaryless] [T2Space M] in
/-- **The action decreases along a Floer cylinder.** For a nondegenerate weakly exact two-form, a
`C¹` Hamiltonian and almost complex structures `J_t` tamed by `ω`, the actions of the loops
`u(s, ·)` of a `C²` Floer cylinder `u`, one loop of which has a cap, form an antitone function of
`s`. -/
theorem IsNondegenerate.antitone_contractibleLoopAction (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    Antitone fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t) := fun _ b hab ↦
  hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu (fun z ↦ hper z.1 z.2) hab
    (exists_isCap_of_exists_isCap hu (fun z ↦ hper z.1 z.2) hcap b).choose_spec
    (fun z ↦ J z.2 (u z)) (fun _ _ ↦ hJt _ _) fun z _ ↦
      isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)

/-- Let `u` be a `C²` map, `1`-periodic in its second coordinate, whose loops converge in `C¹` to a
`C²`, `1`-periodic loop `x₀` as `s → -∞` and to a loop `x₁` with a cap as `s → ∞`. Then every loop
of `u` has a cap, and for a continuous weakly exact form and a continuous Hamiltonian the actions of
the loops of `u` tend to those of `x₀` and `x₁`. -/
theorem forall_exists_isCap_and_tendsto_contractibleLoopAction (hωe : IsWeaklyExact ω.val)
    (hH : Continuous (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀)
    (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M} (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    (∀ b, ∃ w, IsCap I w fun t ↦ u (b, t)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot
        (𝓝 (contractibleLoopAction ω.val H x₀)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H x₁)) := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ) I 2 (fun t ↦ u (s, t)) ∧ Periodic (fun t ↦ u (s, t)) 1 :=
    ⟨hu.comp (contDiff_const.prodMk contDiff_id).contMDiff, fun t ↦ hper (s, t)⟩
  -- The loops near `s = ∞` are joined to `x₁` by cylinders, and through `u` every loop is.
  have hcap (b : ℝ) : ∃ w, IsCap I w fun t ↦ u (b, t) := by
    obtain ⟨y, hv'⟩ := isCap_iff.1 hv
    obtain ⟨w, hw⟩ := exists_isLoopCylinder_of_tendsto hv'.contMDiff_left hv'.periodic_left
      (γ := fun s t ↦ u (s, t)) (.of_forall hloop) hlim₁
    obtain ⟨s, hws⟩ := hw.exists
    exact ⟨_, ((isLoopCylinder_comp_prodMap hu hper b s).trans (hws.trans hv')).isCap⟩
  obtain ⟨v₀, hv₀⟩ := exists_isCap_of_tendsto (γ := fun s t ↦ u (s, t)) hx₀ hx₀p
    (.of_forall hloop) hlim₀ (.of_forall hcap)
  exact ⟨hcap, hωe.tendsto_contractibleLoopAction_of_isCap hω₀ hH hv₀
    (.of_forall hloop) hlim₀, hωe.tendsto_contractibleLoopAction_of_isCap hω₀ hH hv
    (.of_forall hloop) hlim₁⟩

/-- **The action decreases along a Floer cylinder for a weakly exact form.** Let `ω` be a
nondegenerate weakly exact two-form on a Hausdorff boundaryless manifold modelled on a
finite-dimensional space, `H` a `C¹` time-dependent Hamiltonian, and `u` a `C²` map, `1`-periodic
in its second coordinate, solving the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on
`ℝ × [0, 1]` for almost complex structures `J z` tamed by `ω`. Suppose that the loops `u(s, ·)`
converge in `C¹` to a `C²`, `1`-periodic loop `x₀` as `s → -∞` and to a loop `x₁` with a cap as
`s → ∞`: for every `t₀ ∈ [0, 1]`, the point `u(s, t)` with the velocity `∂_t u(s, t)` tends to
`x₀(t₀)` with the velocity `x₀'(t₀)` in the tangent bundle as `s → -∞` and `t → t₀` within
`[0, 1]`, and likewise at `∞`. Then the contractible action of `x₁` is at most that of `x₀`. -/
theorem IsNondegenerate.contractibleLoopAction_le_of_tendsto
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    contractibleLoopAction ω.val H x₁ ≤ contractibleLoopAction ω.val H x₀ := by
  obtain ⟨hcap, hbot, htop⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction hωe
    hH.continuous hu hper hx₀ hx₀p hv hlim₀ hlim₁
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- On each rectangle `[-n, n] × [0, 1]` the energy is nonnegative and is the drop of the action.
  refine le_of_tendsto_of_tendsto' (htop.comp hn) (hbot.comp (tendsto_neg_atTop_atBot.comp hn))
    fun n ↦ ?_
  exact hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu hper
    (neg_le_self n.cast_nonneg) (hcap n).choose_spec J (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩)
    fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder is the drop between the limits of the action.** Let `ω` be a
nondegenerate weakly exact two-form, `H` a jointly `C¹` Hamiltonian, and `u` a `C²` map of period
one in `t` solving the Floer equation on `ℝ × [0, 1]` for almost complex structures tamed by `ω`,
one loop of which has a cap. If the actions of the loops `u(s, ·)` tend to `L₀` as `s → -∞` and to
`L₁` as `s → ∞`, then the energy of `u` over the strip `ℝ × [0, 1]` is `L₀ - L₁`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (L₀ - L₁) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  -- On each rectangle `[-n, n] × [0, 1]` the energy is the drop of the action.
  have hE (n : ℕ) : ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A n - -A (-n)) := by
    rw [neg_sub_neg]
    exact hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper
      (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap n).choose_spec J
      (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  rw [setLIntegral_univ_prod_eq_ofReal_of_tendsto (.of_forall hE) h₀.neg h₁.neg, neg_sub_neg]

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder as an integral.** Under the hypotheses of
`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`, if the
energy density of `u` is integrable over the strip `ℝ × [0, 1)`, its integral there is the drop
`L₀ - L₁` between the limits of the action at the two ends. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁)) :
    ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = L₀ - L₁ := by
  -- The action decreases along `u`, so `L₁ ≤ L₀`.
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : L₁ ≤ L₀ := le_of_tendsto_of_tendsto' (h₁.comp hn)
    (h₀.comp (tendsto_neg_atTop_atBot.comp hn)) fun n ↦
      hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu hper
        (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap _).choose_spec J
        (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  -- The density is nonnegative, so its integral is its lower integral, the same over `Icc`.
  have hnn : 0 ≤ᵐ[volume.restrict (univ ×ˢ Ico 0 1)]
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u :=
    ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ico) fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ z ⟨mem_univ _, Ico_subset_Icc_self hz.2⟩)
        (isComplexLinearMap_perturbedMFDeriv_zero_left_iff.2
          (hfloer z ⟨mem_univ _, Ico_subset_Icc_self hz.2⟩))
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
    Measure.volume_eq_prod,
    setLIntegral_congr (Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc),
    ← Measure.volume_eq_prod,
    hω.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe hH hu hper J hJ
      hfloer hcap h₀ h₁, ENNReal.toReal_ofReal (sub_nonneg.2 hL)]

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder below a height is the drop from the limit of the action.**
Let `ω` be a nondegenerate weakly exact two-form, `H` a jointly `C¹` Hamiltonian, and `u` a `C²`
map of period one in `t` solving the Floer equation on `(-∞, b] × [0, 1]` for almost complex
structures tamed by `ω`, one loop of which has a cap. If the actions of the loops `u(s, ·)` tend to
`L` as `s → -∞`, then the energy of `u` over the half-strip `(-∞, b] × [0, 1]` is
`L - A_H(u(b, ·))`. -/
theorem IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L : ℝ}
    (hL : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L)) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (L - contractibleLoopAction ω.val H fun t ↦ u (b, t)) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  -- On each rectangle `[b - n, b] × [0, 1]` the energy is the drop of the action.
  have hE (n : ℕ) : ∫⁻ z in Icc (b - n) b ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A b - -A (b - n)) := by
    rw [neg_sub_neg]
    exact hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper
      (sub_le_self b n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap b).choose_spec J
      (fun z hz ↦ hJ z ⟨hz.1.2, hz.2⟩) fun z hz ↦ hfloer z ⟨hz.1.2, hz.2⟩
  rw [setLIntegral_Iic_prod_eq_ofReal_of_tendsto (.of_forall hE) hL.neg, sub_neg_eq_add,
    neg_add_eq_sub]

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder above a height is the drop to the limit of the action.**
Let `ω` be a nondegenerate weakly exact two-form, `H` a jointly `C¹` Hamiltonian, and `u` a `C²`
map of period one in `t` solving the Floer equation on `[b, ∞) × [0, 1]` for almost complex
structures tamed by `ω`, one loop of which has a cap. If the actions of the loops `u(s, ·)` tend to
`L` as `s → ∞`, then the energy of `u` over the half-strip `[b, ∞) × [0, 1]` is
`A_H(u(b, ·)) - L`. -/
theorem IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Ici b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Ici b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L : ℝ}
    (hL : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L)) :
    ∫⁻ z in Ici b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((contractibleLoopAction ω.val H fun t ↦ u (b, t)) - L) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  -- On each rectangle `[b, b + n] × [0, 1]` the energy is the drop of the action.
  have hE (n : ℕ) : ∫⁻ z in Icc b (b + n) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A (b + n) - -A b) := by
    rw [neg_sub_neg]
    exact hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper
      (le_add_of_nonneg_right n.cast_nonneg)
      (exists_isCap_of_exists_isCap hu hper hcap (b + n)).choose_spec J
      (fun z hz ↦ hJ z ⟨hz.1.1, hz.2⟩) fun z hz ↦ hfloer z ⟨hz.1.1, hz.2⟩
  rw [setLIntegral_Ici_prod_eq_ofReal_of_tendsto (.of_forall hE) hL.neg, sub_neg_eq_add,
    neg_add_eq_sub]

/-- **The energy identity of a Floer cylinder for a weakly exact form.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_of_tendsto`, the energy of `u` is
the drop of the contractible action `A_H(γ) = ∫ v^* ω - ∫₀¹ H(t, γ(t)) dt` between its asymptotic
loops:

`E(u) = A_H(x₀) - A_H(x₁)`.

The energy is a Lebesgue integral of the nonnegative energy density, so its finiteness is part of
the conclusion, not a hypothesis. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁) := by
  obtain ⟨hcap, hbot, htop⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction hωe
    hH.continuous hu hper hx₀ hx₀p hv hlim₀ hlim₁
  exact hω.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe hH hu hper J
    hJ hfloer ⟨0, hcap 0⟩ hbot htop

omit [I.Boundaryless] [T2Space M] in
/-- **The action along a finite-energy Floer cylinder has limits at both ends.** Let `ω` be a
nondegenerate weakly exact two-form, `H` a jointly `C¹` Hamiltonian, and `u` a `C²` map of period
one in `t` solving the Floer equation on `ℝ × [0, 1]` for almost complex structures tamed by `ω`,
with integrable energy density over the strip `ℝ × [0, 1)`, one loop of which has a cap. Then the
actions of the loops `u(s, ·)` converge as `s → -∞` and as `s → ∞`: they are antitone in `s`, and
their drop over any rectangle is the energy there, at most the total energy. -/
theorem IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    ∃ L₀ L₁, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  set ρ : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  -- Over `[a, b] × [0, 1]` the energy is the drop `A a - A b` of the action, which is nonnegative.
  have hdrop {a b : ℝ} (hab : a ≤ b) :=
    hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper hab
      (exists_isCap_of_exists_isCap hu hper hcap b).choose_spec J
      (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  have hanti : Antitone A := fun a b hab ↦
    hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu hper hab
      (exists_isCap_of_exists_isCap hu hper hcap b).choose_spec J
      (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  -- The total energy is finite, so the drop of the action is bounded.
  have hsets : ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Icc 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc
  have hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ρ z) ≠ ⊤ :=
    (hint.congr_set_ae hsets.symm).lintegral_lt_top.ne
  set T := (∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ρ z)).toReal
  have hle {a b : ℝ} (hab : a ≤ b) : A a - A b ≤ T :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 <| hdrop hab ▸
      lintegral_mono_set (prod_mono (subset_univ _) le_rfl)
  have htot : 0 ≤ T := ENNReal.toReal_nonneg
  refine ⟨_, _, tendsto_atBot_ciSup hanti ⟨A 0 + T, ?_⟩, tendsto_atTop_ciInf hanti ⟨A 0 - T, ?_⟩⟩
  · rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · linarith [hle hs]
    · linarith [hanti hs]
  · rintro _ ⟨s, rfl⟩
    rcases le_total 0 s with hs | hs
    · linarith [hle hs]
    · linarith [hanti hs]

end TauCeti.SmoothTwoForm
