/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Slice
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Stationary Floer cylinders in a manifold

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, such as a closed
symplectic manifold, and `H : ℝ → M → ℝ` a time-dependent Hamiltonian. The Floer differential, and
the cylinders inserted at the ends of a pair of pants, count maps `u : ℝ × ℝ → M` solving

`∂_s u + J (∂_t u - X_{H_t}(u)) = 0`

for the cylindrical perturbation `K = H_t dt`, up to the translations `(s, t) ↦ (s + c, t)`, with
the convention `ι_{X_H} ω = dH`. This file is the manifold-target counterpart of
`TauCeti.Geometry.Symplectic.Floer.Translation`: it identifies the fixed points of the translation
action and shows that the action is free elsewhere.

The *stationary* maps `u(s, t) = x(t)` are fixed by every translation. Such a map has
`∂_s u = 0` and `∂_t u = x'`, so the Floer equation for `u` holds at `(s, t)` exactly when
`x'(t) = X_{H_t}(x(t))`, whatever the almost complex structure
(`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_snd_iff`). This equivalence holds for
every curve `x`, with Mathlib's totalized derivatives, which are `0` where `x` is not
differentiable; it says that `x` solves Hamilton's equation classically only when `x` is
differentiable. In particular the stationary
cylinder over a `1`-periodic orbit (`TauCeti.periodicSolutions`) is a Floer cylinder
(`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_snd_of_mem_periodicSolutions`), and its
energy density vanishes.

Conversely, for almost complex structures tamed by `ω`, the energy density of a solution vanishes
exactly where `∂_s u` does
(`SmoothTwoForm.IsNondegenerate.floerEnergyDensity_cylindrical_eq_zero_iff`). The energy density
of a `C¹` map is continuous
(`SmoothTwoForm.IsNondegenerate.continuous_floerEnergyDensity_zero_left`), so a `C¹` solution
on the strip `ℝ × [0, 1]` has zero energy exactly when it is stationary there
(`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_zero_iff`).

A solution of finite energy that is invariant under a translation by `c ≠ 0` has the same energy
over each of the infinitely many disjoint period rectangles of the strip, so its energy is zero
(`SmoothTwoForm.lintegral_floerEnergyDensity_eq_zero_of_periodic`, from
`TauCeti.setLIntegral_univ_prod_eq_zero_of_periodic`), and it is stationary. Hence a
nonstationary finite-energy solution is fixed by no nontrivial translation
(`SmoothTwoForm.IsNondegenerate.eq_zero_of_lintegral_floerEnergyDensity_ne_top_of_periodic`).

For a weakly exact form, the energy of a Floer cylinder over a rectangle `[a, b] × [0, 1]` is the
drop of the action of its loops
(`IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub` in
`SmoothTwoForm`). So a Floer cylinder along which the action is constant has zero energy, and it
is stationary (`SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_forall_contractibleLoopAction_eq`).
Likewise the limits `L₀` and `L₁` of the action at the two ends of a nonstationary Floer cylinder
satisfy `L₁ < L₀` (`SmoothTwoForm.IsNondegenerate.lt_of_tendsto_contractibleLoopAction`).

Apart from that totalized equivalence and the pointwise step
`SmoothTwoForm.mfderiv_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq`, which is also stated
for totalized derivatives, these are statements about classical solutions; no Sobolev completion,
compactness or transversality is asserted.

## Main results

* `SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_snd_iff`: a stationary map solves the
  Floer equation exactly when its velocity is the Hamiltonian vector field, an identity of
  totalized derivatives; for differentiable curves, stationary solutions are the Hamiltonian
  orbits.
* `SmoothTwoForm.mem_periodicSolutions_of_forall_apply_eq`: a differentiable Floer cylinder of
  period one in `t` that does not depend on `s` lies over a one-periodic Hamiltonian orbit; the
  pointwise step is `SmoothTwoForm.mfderiv_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq`,
  an identity of totalized derivatives.
* `SmoothTwoForm.IsNondegenerate.eqOn_floerEnergyDensity_zero_of_setLIntegral_eq_zero`: the
  energy density of a solution of zero energy over a strip, half-strip or rectangle vanishes there.
* `SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_zero_iff`: a solution has zero
  energy exactly when it is stationary.
* `SmoothTwoForm.IsNondegenerate.apply_eq_of_setLIntegral_floerEnergyDensity_eq_zero`: a solution
  of zero energy over `S × [0, 1]`, for an interval `S`, does not depend on `s` there.
* `SmoothTwoForm.IsNondegenerate.apply_eq_apply_boundary_of_setLIntegral_eq_zero`: a solution of
  zero energy over a half-strip `(-∞, b] × [0, 1]` is stationary there.
* `SmoothTwoForm.IsNondegenerate.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero`: a solution
  of zero energy over a rectangle `[a, b] × [0, 1]` does not depend on `s` there.
* `SmoothTwoForm.lintegral_floerEnergyDensity_eq_zero_of_periodic`: a finite-energy map invariant
  under a nontrivial translation has zero energy.
* `SmoothTwoForm.IsNondegenerate.eq_zero_of_lintegral_floerEnergyDensity_ne_top_of_periodic`:
  translations act freely on nonstationary finite-energy solutions.
* `SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_lintegral_floerEnergyDensity_eq_zero`: a
  Floer cylinder of period one in `t` with zero energy over the strip `ℝ × [0, 1]` is stationary.
* `SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_forall_contractibleLoopAction_eq`: for a
  weakly exact form, a Floer cylinder along which the action is constant is stationary.
* `SmoothTwoForm.IsNondegenerate.lt_of_tendsto_contractibleLoopAction`: for a weakly exact form,
  the action drops strictly along a nonstationary Floer cylinder.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the translation action on connecting trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the energy of Floer cylinders and the stationary solutions.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M]

/-! ### Stationary maps -/

section Stationary

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {x : ℝ → M} {z : ℝ × ℝ}

/-- **Stationary Floer cylinders are Hamiltonian orbits.** For the cylindrical perturbation
`K = H_t dt` and any almost complex structure `J` on the tangent space, the stationary map
`(s, t) ↦ x(t)` solves the Floer equation at `z` exactly when `x'(t) = X_{H_t}(x(t))`, where
`t = z.2`. Both derivatives are Mathlib's totalized ones, which vanish where `x` is not
differentiable, so for an arbitrary curve this is an identity of totalized derivatives: it says
that `x` solves Hamilton's equation classically at `t` only when `x` is differentiable at `t`
(for `H = 0`, both sides hold at every `t` where `x` is not differentiable). -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_snd_iff
    {J : AlmostComplexStructure (TangentSpace I (x z.2))} :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) z).toLinearMap ↔
      Manifold.curveVelocity I x z.2 = ω.hamiltonianVectorField (H z.2) (x z.2) := by
  rw [ω.isComplexLinearMap_perturbedMFDeriv_iff _ _ (fun w ↦ x w.2) z J,
    stdComplexLineReal_eq, stdComplexLineImag_eq, mfderiv_comp_snd_apply_mk_zero,
    Manifold.mfderiv_comp_snd_apply_zero_one, hamiltonianVectorField_const, Pi.zero_apply,
    sub_zero, zero_add]
  -- An almost complex structure is injective, since `J (J v) = -v`.
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, map_zero]⟩
  have h' := congrArg J h
  rw [AlmostComplexStructure.apply_apply, map_zero, neg_eq_zero] at h'
  exact sub_eq_zero.1 h'

/-- **The stationary cylinder over a periodic orbit is a Floer cylinder.** If `x` is a periodic
solution of the Hamiltonian vector field of `H`, then the stationary map `(s, t) ↦ x(t)` solves the
Floer equation for the cylindrical perturbation `K = H_t dt` at every point, for every almost
complex structure. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_snd_of_mem_periodicSolutions {T : ℝ}
    (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) T) (z : ℝ × ℝ)
    (J : AlmostComplexStructure (TangentSpace I (x z.2))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) z).toLinearMap := by
  have h := (mem_periodicSolutions.1 hx).1 z.2
  rw [isComplexLinearMap_perturbedMFDeriv_comp_snd_iff]
  exact Manifold.curveVelocity_eq_of_hasMFDerivAt h

/-- **The energy density of a stationary map.** For the cylindrical perturbation `K = H_t dt`,
the Floer energy density of `(s, t) ↦ x(t)` vanishes. -/
@[simp]
theorem floerEnergyDensity_comp_snd :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) z = 0 := by
  rw [floerEnergyDensity_def, perturbedMFDeriv_apply_stdComplexLineReal,
    stdComplexLineReal_eq, mfderiv_comp_snd_apply_mk_zero,
    hamiltonianVectorField_const, Pi.zero_apply, sub_zero, SmoothBundleForm.eval₂_apply]
  exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl

/-- **A Floer cylinder that does not move in `s` moves along the Hamiltonian vector field.** Let
`v` solve the Floer equation `∂_s v + J_t(v) (∂_t v - X_{H_t}(v)) = 0` for `K = H_t dt` at
`(a, t)`. If `v (r, t) = v (a, t)` for `r` near `a`, then both components of the perturbed
derivative vanish at `(a, t)`: `∂_s v = 0` and `∂_t v = X_{H_t}(v)`. No differentiability is needed:
the derivatives are Mathlib's totalized ones, `0` where `v` is not differentiable, so
`∂_t v = X_{H_t}(v)` is Hamilton's equation in the classical sense only when `v` is differentiable
at `(a, t)`. -/
theorem mfderiv_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {v : ℝ × ℝ → M} {a t : ℝ}
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J t (v (a, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v (a, t)).toLinearMap)
    (hst : ∀ᶠ r in 𝓝 a, v (r, t) = v (a, t)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I v (a, t) stdComplexLineReal = 0 ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) I v (a, t) stdComplexLineImag =
        ω.hamiltonianVectorField (H t) (v (a, t)) := by
  have hs0 : mfderiv 𝓘(ℝ, ℝ × ℝ) I v (a, t) stdComplexLineReal = 0 := by
    rw [stdComplexLineReal_eq]
    exact mfderiv_apply_mk_zero_eq_zero_of_apply_eq hst
  refine ⟨hs0, ?_⟩
  -- The Floer equation `∂_s v + J (∂_t v - X) = 0` with `∂_s v = 0` gives `J (∂_t v - X) = 0`, and
  -- an almost complex structure is injective, since `J (J w) = -w`.
  have hF := (ω.isComplexLinearMap_perturbedMFDeriv_iff _ _ v (a, t) _).1 hfl
  rw [hs0, hamiltonianVectorField_const, Pi.zero_apply, sub_zero, zero_add] at hF
  have h' := congrArg (J t (v (a, t))) hF
  rw [AlmostComplexStructure.apply_apply, map_zero, neg_eq_zero] at h'
  exact sub_eq_zero.1 h'

/-- **A stationary Floer cylinder lies over a periodic orbit.** Let `g` be a differentiable map of
period one in `t` solving the Floer equation `∂ₛ g + J_t(g) (∂ₜ g - X_{H_t}(g)) = 0` everywhere.
If `g` does not depend on `s`, then `t ↦ g(0, t)` is a one-periodic orbit of the Hamiltonian vector
field of `H`. -/
theorem mem_periodicSolutions_of_forall_apply_eq
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {g : ℝ × ℝ → M}
    (hg : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap)
    (hst : ∀ s t, g (s, t) = g (0, t)) :
    (fun t ↦ g (0, t)) ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  refine mem_periodicSolutions.2 ⟨fun t ↦ ?_, fun t ↦ hgper 0 t⟩
  have hgt := hg (0, t)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ g (0, t)) t :=
    hgt.comp t ((differentiableAt_const 0).prodMk differentiableAt_id).mdifferentiableAt
  have h := Manifold.hasMFDerivAt_curveVelocity hc
  rwa [← hgt.mfderiv_stdComplexLineImag_eq_curveVelocity,
    (mfderiv_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq
      (hgfl (0, t)) (.of_forall fun r ↦ hst r t)).2] at h

end Stationary

/-! ### Zero energy and translations -/

section Energy

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- For a solution of the Floer equation for the cylindrical perturbation `K = H_t dt` with `J`
tamed by `ω` at `u z`, the Floer energy density at `z` vanishes exactly when `∂_s u` does. -/
theorem IsNondegenerate.floerEnergyDensity_cylindrical_eq_zero_iff (hω : ω.IsNondegenerate)
    {z : ℝ × ℝ} {J : AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : (hω.symplecticFormAt (u z)).Tames J)
    (hfloer : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0 ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal = 0 := by
  set a := mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal
  -- The Floer equation `a + J b = 0` says `b = J a`, so the density is `ω(a, J a)`.
  have hb : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
      ω.hamiltonianVectorField (H z.2) (u z) = J a := by
    have h := congrArg J hfloer
    rw [map_add, AlmostComplexStructure.apply_apply, map_zero] at h
    exact (add_neg_eq_zero.1 h).symm
  have hρ : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      hω.symplecticFormAt (u z) a (J a) := by
    rw [floerEnergyDensity_def, perturbedMFDeriv_apply_stdComplexLineImag,
      perturbedMFDeriv_apply_stdComplexLineReal, hb, hamiltonianVectorField_const, Pi.zero_apply,
      sub_zero, IsNondegenerate.symplecticFormAt_apply]
  rw [hρ]
  refine ⟨fun h ↦ by_contra fun ha ↦ (hJ a ha).ne' h, fun h ↦ ?_⟩
  rw [h]
  simp

variable {J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z))}

/-- The open strip `ℝ × (0, 1)` lies in the closed strip `ℝ × [0, 1]`. -/
private theorem strip_Ioo_subset_Icc :
    (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
  prod_mono subset_rfl Ioo_subset_Icc_self

variable [FiniteDimensional ℝ E]

/-- **Zero energy forces zero energy density.** Let `u` be a `C¹` map solving the Floer equation for
the cylindrical perturbation `K = H_t dt` on a set `S` contained in the closure of its interior,
such as a closed strip, half-strip or rectangle, for almost complex structures tamed by `ω`. If the
energy of `u` over `S` vanishes, then so does its energy density at every point of `S`. -/
theorem IsNondegenerate.eqOn_floerEnergyDensity_zero_of_setLIntegral_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {S : Set (ℝ × ℝ)} (hS : S ⊆ closure (interior S))
    (hJ : ∀ z ∈ S, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ S, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hE : ∫⁻ z in S,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0) :
    EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) 0 S := by
  have hρ := hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH) hu
  -- A continuous function with zero integral over the interior of `S` vanishes there.
  have hc := ENNReal.continuous_ofReal.comp hρ
  have hae := (lintegral_eq_zero_iff' hc.measurable.aemeasurable).1
    (le_antisymm (hE ▸ lintegral_mono_set interior_subset) zero_le)
  have h0 : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) 0 (interior S) :=
    fun z hz ↦ by
      have h := Measure.eqOn_open_of_ae_eq hae isOpen_interior hc.continuousOn
        continuous_zero.continuousOn hz
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 h)
        (hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2)
          (hJ z (interior_subset hz)) (hfloer z (interior_subset hz)))
  -- By continuity it vanishes on `S`.
  exact h0.of_subset_closure hρ.continuousOn continuous_zero.continuousOn interior_subset hS

/-- **A Floer cylinder does not move where its energy vanishes.** Let `ω` be a nondegenerate
two-form, `H` a `C¹` time-dependent Hamiltonian and `S` a set of heights that is connected and
contained in the closure of its interior, such as an interval with more than one point. Let `u` be a
`C¹` map solving the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `S × [0, 1]` for almost
complex structures `J z` tamed by `ω`. If the energy of `u` over `S × [0, 1]` vanishes, then
`u(s, t)` does not depend on `s ∈ S`, for `t ∈ [0, 1]`. -/
theorem IsNondegenerate.apply_eq_of_setLIntegral_floerEnergyDensity_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {S : Set ℝ} (hSc : IsPreconnected S)
    (hS : S ⊆ closure (interior S))
    (hJ : ∀ z ∈ S ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ S ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hE : ∫⁻ z in S ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0)
    {s s' t : ℝ} (hs : s ∈ S) (hs' : s' ∈ S) (ht : t ∈ Icc (0 : ℝ) 1) : u (s, t) = u (s', t) := by
  have h0 := hω.eqOn_floerEnergyDensity_zero_of_setLIntegral_eq_zero hH hu
    (by
      rw [interior_prod_eq, interior_Icc, closure_prod_eq, closure_Ioo zero_ne_one]
      exact prod_mono hS subset_rfl) hJ hfloer hE
  -- Along `S × {t}` the derivative in `s` vanishes, so `u` is constant there.
  refine hSc.apply_eq_of_hasMFDerivWithinAt_zero (I := I) (γ := fun q ↦ u (q, t))
    isOpen_univ (hu.continuous.comp (by fun_prop)).continuousOn (fun r hr _ ↦ ?_) hs'
    (mem_univ _) hs
  have hz : ((r, t) : ℝ × ℝ) ∈ S ×ˢ Icc (0 : ℝ) 1 := ⟨hr, ht⟩
  have hr' := Manifold.hasMFDerivAt_apply_fst ((hu (r, t)).mdifferentiableAt one_ne_zero)
  rw [← stdComplexLineReal_eq,
    (hω.floerEnergyDensity_cylindrical_eq_zero_iff (hJ _ hz) (hfloer _ hz)).1 (h0 hz),
    ContinuousLinearMap.smulRight_zero] at hr'
  exact hr'.hasMFDerivWithinAt

/-- **Zero energy characterizes stationary Floer cylinders.** Let `H` be a jointly `C¹`
time-dependent Hamiltonian and let `u` be a `C¹` map solving the Floer equation for the
cylindrical perturbation `K = H_t dt` on the strip `ℝ × [0, 1]`, for almost complex structures
`J z` tamed by `ω`. Then the energy of `u` over the strip vanishes exactly when `u` is stationary
there, `u(s, t) = u(0, t)`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_zero_iff (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0 ↔
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) = u (0, t) := by
  -- On the closed strip, the energy density vanishes exactly where `∂_s u` does.
  have hiff (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ Icc 0 1) :
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0 ↔
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal = 0 :=
    hω.floerEnergyDensity_cylindrical_eq_zero_iff (hJ z hz) (hfloer z hz)
  constructor
  · exact fun hE s t ht ↦ hω.apply_eq_of_setLIntegral_floerEnergyDensity_eq_zero hH hu
      isPreconnected_univ (by simp) hJ hfloer hE (mem_univ s) (mem_univ 0) ht
  · intro hst
    have hs (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ Icc 0 1) :
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal = 0 := by
      rw [stdComplexLineReal_eq]
      exact mfderiv_apply_mk_zero_eq_zero_of_apply_eq
        (.of_forall fun s ↦ hst s z.2 hz.2)
    rw [setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦ by
      rw [(hiff z hz).2 (hs z hz), ENNReal.ofReal_zero]]
    exact lintegral_zero

/-- **A Floer half-cylinder of zero energy is stationary.** Let `ω` be a nondegenerate two-form, `H`
a `C¹` time-dependent Hamiltonian and `u` a `C¹` map solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, b] × [0, 1]` for almost complex structures `J z` tamed
by `ω`. If the energy of `u` over the half-strip vanishes, then `u(s, t) = u(b, t)` there. -/
theorem IsNondegenerate.apply_eq_apply_boundary_of_setLIntegral_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {b : ℝ}
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hE : ∫⁻ z in Iic b ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0)
    {s t : ℝ} (hs : s ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) : u (s, t) = u (b, t) :=
  hω.apply_eq_of_setLIntegral_floerEnergyDensity_eq_zero hH hu isPreconnected_Iic
    (by rw [interior_Iic, closure_Iio]) hJ hfloer hE hs self_mem_Iic ht

/-- **A Floer cylinder does not move where its energy vanishes.** Let `ω` be a nondegenerate
two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C¹` map solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the rectangle `[a, b] × [0, 1]` for almost complex
structures `J z` along `u` tamed by `ω` there. If the energy of `u` over the rectangle vanishes,
then `u (s, t)` does not depend on `s ∈ [a, b]`, for `t ∈ [0, 1]`. -/
theorem IsNondegenerate.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hE : ∫ z in Icc a b ×ˢ Icc 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    {s s' t : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    u (s, t) = u (s', t) := by
  rcases le_or_gt b a with hba | hab
  · rw [le_antisymm (hs.2.trans (hba.trans hs'.1)) (hs'.2.trans (hba.trans hs.1))]
  -- The continuous nonnegative energy density vanishes on the rectangle.
  have hρ0 : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) 0
      (Icc a b ×ˢ Icc 0 1) :=
    eqOn_zero_of_setIntegral_rect_eq_zero hab zero_lt_one
      (hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
        hu).continuousOn
      (fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)) hE
  -- So the energy vanishes as a Lebesgue integral as well.
  refine hω.apply_eq_of_setLIntegral_floerEnergyDensity_eq_zero hH hu isPreconnected_Icc
    (by rw [interior_Icc, closure_Ioo hab.ne]) hJ hfloer ?_ hs hs' ht
  exact setLIntegral_eq_zero (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ by simp [hρ0 hz]

omit [FiniteDimensional ℝ E] in
/-- **Translation-invariant maps have zero energy.** Suppose that a differentiable map `u` has
finite energy over the strip `ℝ × [0, 1]` for the cylindrical perturbation `K = H_t dt`, and is
invariant there under the translation `(s, t) ↦ (s + c, t)` for some `c ≠ 0`. Then the energy of
`u` vanishes. No Floer equation, regularity of `H` or nondegeneracy of `ω` is needed; for a Floer
cylinder, `TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_zero_iff` then
shows that `u` is stationary. -/
theorem lintegral_floerEnergyDensity_eq_zero_of_periodic (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u)
    (hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {c : ℝ} (hc : c ≠ 0) (hper : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, u (s + c, t) = u (s, t)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0 := by
  set f : ℝ × ℝ → ENNReal := fun z ↦
    ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)
  -- `u` is also invariant under the translation by the positive period `|c|`.
  have hper' : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, u (s + |c|, t) = u (s, t) := by
    intro s t ht
    rcases abs_cases c with ⟨hc', -⟩ | ⟨hc', -⟩
    · rw [hc', hper s t ht]
    · rw [hc', ← hper (s + -c) t ht, neg_add_cancel_right]
  -- So is its energy density on the open strip, where the translate agrees with `u` nearby.
  have hf : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, f (s + |c|, t) = f (s, t) := by
    intro s t ht
    have hev : (fun w : ℝ × ℝ ↦ u (w.1 + |c|, w.2)) =ᶠ[𝓝 (s, t)] u :=
      Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ s, ht⟩)
        fun w hw ↦ hper' w.1 w.2 (Ioo_subset_Icc_self hw.2)
    -- By the chain rule for the translation, `u` has the same derivative at `(s, t)` and at
    -- `(s + |c|, t)`, up to the identification of the tangent spaces at equal points.
    have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun w : ℝ × ℝ ↦ (w.1 + |c|, w.2)) (s, t)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
      have hfun : (fun w : ℝ × ℝ ↦ id w + ((|c|, (0 : ℝ)) : ℝ × ℝ)) =
          fun w ↦ (w.1 + |c|, w.2) :=
        funext fun w ↦ Prod.ext (by simp) (by simp)
      have h := ((hasFDerivAt_id (𝕜 := ℝ) (s, t)).add_const ((|c|, 0) : ℝ × ℝ)).hasMFDerivAt
      rwa [hfun] at h
    have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s + |c|, t) =
        (tangentSpaceCast I (u (s, t)) (u (s + |c|, t)) :
          TangentSpace I (u (s, t)) →L[ℝ] TangentSpace I (u (s + |c|, t))) ∘L
          mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) := by
      have h1 := ((hu (s + |c|, t)).hasMFDerivAt.comp (s, t) hτ).mfderiv
      -- `h1` reads `mfderiv u (s + |c|, t) ∘L id`, with the point written as `τ (s, t)`; both
      -- agree with the stated form by unfolding `ContinuousLinearMap.comp` and the projections.
      exact h1.symm.trans (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I))
    simp only [f, floerEnergyDensity_def, perturbedMFDeriv_apply]
    rw [hd, hper' s t (Ioo_subset_Icc_self ht)]
    -- `tangentSpaceCast` between the tangent spaces at two equal points is the identity.
    rfl
  have hμ : MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1 + |c|, z.2)) volume volume :=
    (measurePreserving_add_right volume |c|).prod (MeasurePreserving.id volume)
  -- The energy over the open strip vanishes, and the open and closed strips differ by the null
  -- set `ℝ × {0, 1}`.
  have hE := setLIntegral_univ_prod_eq_zero_of_periodic measurableSet_Ioo (abs_pos.2 hc) hμ hf
    (ne_top_of_le_ne_top hfin (lintegral_mono_set strip_Ioo_subset_Icc))
  have hae : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 =ᵐ[volume] (univ : Set ℝ) ×ˢ Icc 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ioo_ae_eq_Icc
  rwa [← setLIntegral_congr hae]

/-- **Translations act freely on nonstationary finite-energy Floer cylinders.** Under the
hypotheses of `TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_zero_iff`, if
`u` has finite energy over the strip `ℝ × [0, 1]` and is not stationary there, then the only
translation `(s, t) ↦ (s + c, t)` leaving `u` invariant on the strip is the identity, `c = 0`. -/
theorem IsNondegenerate.eq_zero_of_lintegral_floerEnergyDensity_ne_top_of_periodic
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hns : ∃ s, ∃ t ∈ Icc (0 : ℝ) 1, u (s, t) ≠ u (0, t))
    {c : ℝ} (hper : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, u (s + c, t) = u (s, t)) :
    c = 0 := by
  by_contra hc
  obtain ⟨s, t, ht, hne⟩ := hns
  exact hne ((hω.lintegral_floerEnergyDensity_eq_zero_iff hH hu hJ hfloer).1
    (lintegral_floerEnergyDensity_eq_zero_of_periodic (hu.mdifferentiable one_ne_zero) hfin hc
      hper) s t ht)

end Energy

/-! ### Floer cylinders of constant action -/

section Action

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- A Floer cylinder of period one in `t` with zero energy over the strip `ℝ × [0, 1]` is
stationary: every loop `u(s, ·)` is `u(0, ·)`. -/
theorem IsNondegenerate.forall_apply_eq_of_lintegral_floerEnergyDensity_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0) :
    ∀ s t, u (s, t) = u (0, t) := by
  have hperₛ (s : ℝ) : Periodic (fun t ↦ u (s, t)) 1 := fun t ↦ hper s t
  have hst₀ := (hω.lintegral_floerEnergyDensity_eq_zero_iff hH hu hJ hfloer).1 hE
  -- Every loop of `u` is periodic and agrees with `u(0, ·)` on `[0, 1)`, so everywhere.
  intro s t
  refine congrFun ((hperₛ s).eq_of_eqOn_Ico (hperₛ 0) one_pos 0 fun t ht ↦ ?_) t
  rw [zero_add] at ht
  exact hst₀ s t (Ico_subset_Icc_self ht)

/-- **A Floer cylinder along which the action is constant is stationary.** Let `ω` be a
nondegenerate weakly exact two-form on a manifold `M`, `H` a jointly `C¹` Hamiltonian, and `u` a
`C²` cylinder of period one in `t`, one loop of which has a cap, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the strip `ℝ × [0, 1]` for almost complex structures `J z`
along `u` tamed by `ω` there. If all the loops `u(s, ·)` have the same action, then `u` does not
depend on `s`: its energy over each rectangle `[a, b] × [0, 1]` is the drop of the action, which
vanishes. -/
theorem IsNondegenerate.forall_apply_eq_of_forall_contractibleLoopAction_eq
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t))
    (hA : ∀ s, contractibleLoopAction ω.val H (fun t ↦ u (s, t)) =
      contractibleLoopAction ω.val H (fun t ↦ u (0, t))) :
    ∀ s t, u (s, t) = u (0, t) := by
  have hper₂ (z : ℝ × ℝ) : u (z.1, z.2 + 1) = u z := hper z.1 z.2
  -- The energy over each rectangle `[-n, n] × [0, 1]` is the drop of the action, which vanishes.
  have hE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0 := by
    rw [← iUnion_Icc_neg_prod]
    refine le_antisymm ((lintegral_iUnion_le _ _).trans_eq (tsum_eq_zero_iff.2 fun n ↦ ?_))
      zero_le
    rw [hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper₂
      (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper₂ hcap _).choose_spec J
      (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) (fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩), hA (-n),
      hA n, sub_self, ENNReal.ofReal_zero]
  exact hω.forall_apply_eq_of_lintegral_floerEnergyDensity_eq_zero hH (hu.of_le one_le_two) hper J
    hJ hfloer hE

/-- **The action drops strictly along a nonstationary Floer cylinder.** Let `ω`, `H`, `J` and `u`
be as in `IsNondegenerate.forall_apply_eq_of_forall_contractibleLoopAction_eq`. If the actions of
the loops `u(s, ·)` tend to `L₀` as `s → -∞` and to `L₁` as `s → ∞`, and `u` depends on `s`, then
`L₁ < L₀`: the energy `L₀ - L₁` of `u` is positive, since a Floer cylinder of zero energy is
stationary. -/
theorem IsNondegenerate.lt_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁))
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) : L₁ < L₀ := by
  by_contra! hle
  -- The energy `L₀ - L₁` of `u` vanishes, so `u` is stationary.
  obtain ⟨s, t, hst⟩ := hns
  refine hst (hω.forall_apply_eq_of_lintegral_floerEnergyDensity_eq_zero hH (hu.of_le one_le_two)
    hper J hJ hfloer ?_ s t)
  rw [hω.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe hH hu
    (fun z ↦ hper z.1 z.2) J hJ hfloer hcap h₀ h₁]
  exact ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hle)

end Action

end TauCeti.SmoothTwoForm
