/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.WeaklyExact
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Convergence
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops

/-!
# Levels of Floer cylinders at regular action values in a weakly exact manifold

Let `ω` be a two-form on a compact boundaryless manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold, and let `H` be a Hamiltonian of period one in time. The action
of a contractible loop `γ` is `A_H(γ) = ∫ w^* ω - ∫₀¹ H(t, γ(t)) dt` for any cap `w` of `γ`
(`TauCeti.contractibleLoopAction`), and along a Floer cylinder it decreases by the energy
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`).

A sequence of Floer cylinders of bounded energy can break: its energy may split into pieces that
drift apart in `s`, and the limit is a broken trajectory, a chain of nonstationary Floer cylinders,
its *levels*, joined at periodic orbits. In a weakly exact manifold no sphere bubbles off, and
bounded-energy Floer cylinders converge in `C¹` on compact sets, along a subsequence, to a Floer
cylinder (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`), but that limit
may be stationary, the cylinder over a periodic orbit at which the energy has escaped. Call `a` a
*regular action value* if it is not the action of any contractible one-periodic orbit of `H`.
This file shows that normalizing the cylinders at a regular action value selects a level: a limit of
Floer cylinders whose loops at `s = 0` have actions tending to a regular action value is not
stationary (`TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`).
The hypotheses on the convergence are the conclusions of the compactness theorem: the cylinders
converge locally uniformly after an injective continuous map `e : M → F`, such as a Whitney
embedding, and their derivatives converge locally uniformly in every extended chart. Applied to the
translates `(s, t) ↦ u_k(s + σ_k, t)` of Floer cylinders `u_k` by shifts `σ_k` at which the action
of the loop is the regular value, this gives a nonstationary level of the sequence.

* **A stationary Floer cylinder lies over a periodic orbit.** If a differentiable Floer cylinder
  `g` of period one in `t` does not depend on `s`, then `t ↦ g(0, t)` is a one-periodic orbit of
  `X_H` (`TauCeti.SmoothTwoForm.mem_periodicSolutions_of_forall_apply_eq`): `∂ₛ g = 0`, so the
  Floer equation `∂ₛ g + J (∂ₜ g - X_H(g)) = 0` gives `∂ₜ g = X_H(g)`.
* **The loops converge in `C¹`.** The hypotheses give the convergence of the points `u_k(0, t)`
  with the velocities `∂ₜ u_k(0, t)` in the tangent bundle, jointly as `k → ∞` and `t → t₀`
  (`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly`). This is the
  convergence along which the actions of loops converge
  (`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`) and their caps pass to the limit
  (`TauCeti.exists_isCap_of_tendsto`).
  So the limit loop `g(0, ·)` has a cap and the actions of the loops at `s = 0` tend to its action
  (in the namespace `TauCeti.SmoothTwoForm`,
  `exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly`).
* **The level is not stationary.** If the limit `g` were stationary, the loop `x = g(0, ·)` would be
  a one-periodic orbit with a cap, and the actions of the loops at `s = 0` would tend to its action,
  which is not regular.

**Selecting the level.** Let `u_k` be smooth Floer cylinders of bounded energy and `σ_k` shifts at
which the loops `u_k(σ_k, ·)` have caps and actions tending to a regular action value `a`. The
translates `(s, t) ↦ u_k(s + σ_k, t)` are Floer cylinders
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`) with the same energy
(`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_cylindrical_comp_add_right`), so for any
shifts a subsequence converges, to a limit that is `C²` by elliptic regularity (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`). At these shifts the limit is a
nonstationary Floer cylinder whose loop at `s = 0` has a cap and action `a` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`). Such shifts, with
actions exactly `a`, exist when one loop of each `u_k` has a cap and `a` lies between the actions
of two loops of each `u_k`: a cylinder joins any two loops of `u_k`, so every loop has a cap, the
action of the loop `u_k(s, ·)` is differentiable in `s` by the first variation formula, and it
takes the value `a` by the intermediate value theorem
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_uIcc_contractibleLoopAction_eq`; in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`).
This is one level of the broken limit of the sequence. Consecutive levels meet at the neck orbits
when no energy is lost along the neck and the orbits are isolated
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`); that energy count, for
consecutive levels whose action values enclose at most one critical value, is in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EnergyCount`. The extreme levels and the
assembly of all levels into a broken trajectory are not treated here.

The vector-space version of the criterion, with the action of a symplectic vector space and
Lipschitz bounds in place of the compactness theorem, is
`TauCeti.SymplecticForm.exists_apply_ne_apply_zero_of_tendstoLocallyUniformly`.

## Main results

* `exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly` and
  `exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly`, in the namespace
  `TauCeti.SmoothTwoForm`: along converging Floer cylinders, or converging translates of them, the
  loops of the limit have caps and the actions of the loops converge.
* `TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`: a limit of
  Floer cylinders at a regular action value is not stationary.
* `contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: a `C¹` Floer cylinder is as regular as `H` and `J` allow.
* `exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: Floer cylinders of bounded energy, translated by any
  shifts, converge along a subsequence to a `C²` Floer cylinder.
* `exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: Floer cylinders of bounded energy, translated to capped
  loops whose actions tend to a regular action value, converge along a subsequence to a
  nonstationary Floer cylinder whose loop at `s = 0` has a cap and that action.
* `exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: Floer cylinders of bounded energy, translated to loops
  of a regular action value, converge along a subsequence to a nonstationary Floer cylinder whose
  loop at `s = 0` has a cap and that action.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories of symplectically aspherical
  manifolds.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of Floer trajectories to broken trajectories.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold Uniformity

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [UniformSpace F] [T2Space F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {g : ℝ × ℝ → M}

/-- **Actions of loops converging in `C¹`.** Let `ω` be a weakly exact two-form on a compact
boundaryless manifold `M` and `H` a continuous Hamiltonian. Let `u_k` be `C²` maps of period one
in `t` whose loops `t ↦ u_k(0, t)` have caps, converging to a `C²` map `g` of period one in `t` in
the form given by the compactness theorem: locally uniformly after an injective continuous map `e`
of `M` into a Hausdorff uniform space, with their derivatives converging locally uniformly in every
extended chart. Then the loop `t ↦ g(0, t)` has a cap, and the actions of the loops of `u_k` at
`s = 0` tend to its action. -/
theorem exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    [CompactSpace M] (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k)) (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (0, t)) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ u k) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) :
    (∃ w, IsCap I w fun t ↦ g (0, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (0, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (0, t))) := by
  have hloop : ∀ {P : ℝ × ℝ → M}, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 P →
      ContMDiff 𝓘(ℝ) I 2 fun t ↦ P (0, t) :=
    fun hP ↦ hP.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hγ : ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ) I 2 (fun t ↦ u k (0, t)) ∧
      Periodic (fun t ↦ u k (0, t)) 1 :=
    .of_forall fun k ↦ ⟨hloop (hu k), fun t ↦ hper k 0 t⟩
  -- The loops at `s = 0` converge in `C¹` to the loop `g(0, ·)`.
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℕ × ℝ ↦
      (⟨u p.1 (0, p.2), Manifold.curveVelocity I (fun τ ↦ u p.1 (0, τ)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨g (0, t), Manifold.curveVelocity I (fun τ ↦ g (0, τ)) t⟩) :=
    fun t _ ↦ (tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly he he_inj
      (fun k ↦ (hu k).mdifferentiable two_ne_zero) (hg.of_le one_le_two) hconv hd 0 t).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds)
  obtain ⟨w, hw⟩ := exists_isCap_of_tendsto (hloop hg) (fun t ↦ hgper 0 t) hγ hlim
    (.of_forall hcap)
  exact ⟨⟨w, hw⟩, hωe.tendsto_contractibleLoopAction_of_isCap
    (ω.isSmoothForm.of_le (by simp)) hH hw hγ hlim⟩

/-- **Actions of loops of converging translates.** Under the hypotheses of
`exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly`, but for the translates
`u_k(· + σ_k, ·)` converging to `g`, and with some loop of each `u_k` having a cap: at every height
`r` the loop `g(r, ·)` has a cap, and the actions of the loops `u_k(σ_k + r, ·)` tend to its
action. -/
theorem exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly
    [CompactSpace M] (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    {σ : ℕ → ℝ} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) (r : ℝ) :
    (∃ w, IsCap I w fun t ↦ g (r, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (σ k + r, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (r, t))) := by
  -- Translate everything by `(r, 0)` and read the loops at `s = 0`.
  have htr : ContDiff ℝ ⊤ (· + ((r, 0) : ℝ × ℝ)) := contDiff_id.add contDiff_const
  have hd' (α : M) : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (r, 0) + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ fun z ↦ g (z + (r, 0)))) atTop
      ((fun z ↦ g (z + (r, 0))) ⁻¹' (extChartAt I α).source) := by
    convert (hd α).comp (t := (fun z ↦ g (z + (r, 0))) ⁻¹' (extChartAt I α).source)
      (· + ((r, 0) : ℝ × ℝ)) (fun _ hz ↦ hz) (continuous_id.add continuous_const).continuousOn
      using 1
    · exact funext fun k ↦ funext fun z ↦ fderiv_comp_add_right
        (f := extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))) ((r, 0) : ℝ × ℝ)
    · exact funext fun z ↦ fderiv_comp_add_right (f := extChartAt I α ∘ g) ((r, 0) : ℝ × ℝ)
  have hloop (k : ℕ) : (fun t ↦ u k ((0, t) + (r, 0) + (σ k, 0))) = fun t ↦ u k (σ k + r, t) :=
    funext fun t ↦ by simp [add_comm]
  have hgloop : (fun t ↦ g ((0, t) + (r, 0))) = fun t ↦ g (r, t) := funext fun t ↦ by simp
  have hcap' (k : ℕ) : ∃ w, IsCap I w fun t ↦ u k ((0, t) + (r, 0) + (σ k, 0)) :=
    hloop k ▸ exists_isCap_of_exists_isCap (hu k) (fun z ↦ hper k z.1 z.2) (hcap k) _
  obtain ⟨hgcap, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    (ω := ω) hωe hH he he_inj (u := fun k z ↦ u k (z + (r, 0) + (σ k, 0)))
    (g := fun z ↦ g (z + (r, 0)))
    (fun k ↦ (hu k).comp ((htr.add contDiff_const).contMDiff.of_le le_top))
    (fun k s t ↦ by simpa using hper k (s + r + σ k) t) hcap' (hg.comp (htr.contMDiff.of_le le_top))
    (fun s t ↦ by simpa using hgper (s + r) t) (hconv.comp _ (continuous_id.add continuous_const))
    hd'
  rw [hgloop] at hgcap hA
  simp only [hloop] at hA
  exact ⟨hgcap, hA⟩

/-- **A limit of Floer cylinders at a regular action value is not stationary.** Let `ω` be a
weakly exact two-form on a compact boundaryless manifold `M` and `H` a continuous Hamiltonian. Let
`u_k` be `C²` maps of period one in `t` whose loops `t ↦ u_k(0, t)` have caps, and whose actions
`A_H(u_k(0, ·))` tend to a value `a` that is not the action of any one-periodic orbit of `X_H`
with a cap. Let the `u_k` converge to a `C²` Floer cylinder `g` of period one in `t` (for smooth
data the `C¹` limit of the compactness theorem is smooth by elliptic regularity,
`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), as in that theorem:
locally uniformly after an injective continuous map `e` of `M` into a Hausdorff uniform space, with
their derivatives converging locally uniformly in every extended chart. Then `g` depends on `s`:
`g(s, t) ≠ g(0, t)` for some `s` and `t`. -/
theorem exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction [CompactSpace M]
    (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F} (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (0, t))
    {a : ℝ} (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hua : Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (0, t)) atTop (𝓝 a))
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap)
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ u k) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) :
    ∃ s t, g (s, t) ≠ g (0, t) := by
  by_contra! hst
  obtain ⟨⟨w, hw⟩, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    hωe hH he he_inj hu hper hcap hg hgper hconv hd
  -- A stationary limit lies over a periodic orbit, whose action is not regular.
  exact ha ⟨_, ⟨mem_periodicSolutions_of_forall_apply_eq (hg.mdifferentiable two_ne_zero) hgper
    hgfl hst, w, hw⟩, tendsto_nhds_unique hA hua⟩

namespace IsNondegenerate

omit [T2Space M] in
/-- **Elliptic regularity of Floer cylinders.** For a nondegenerate two-form `ω`, a `C^(n+1)`
Hamiltonian `H` and almost complex structures `J_t` that are `C^n` in the charts of `M`, a `C¹`
solution `g` of the Floer equation `∂ₛg + J_t(g) (∂ₜg - X_{H_t}(g)) = 0` is `C^n`. -/
theorem contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical (hω : ω.IsNondegenerate)
    {n : ℕ∞} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ n (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 g)
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n g := by
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical hH hJ α
  rw [← contMDiffOn_univ]
  exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ (fun α ↦ (hreg α).1)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun α ↦ (hreg α).2)
    hg.contMDiffOn fun y _ ↦ hgfl y

/-! ### Selecting a level at a regular action value -/

section Shift

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

omit [T2Space M] in
/-- **Translates of Floer cylinders converge.** Under the hypotheses of the compactness theorem
(`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`, in this namespace), let
`σ_k` be any shifts. Then along a subsequence `φ` the translates `(s, t) ↦ u_k(s + σ_k, t)`
converge to a `C²` Floer cylinder `g` of period one in `t`: locally uniformly after `e`, pointwise
in `M`, and in `C¹` in every extended chart. The limit `g` has integrable energy density over the
strip and energy at most `E₀`. -/
theorem exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {e : M → F'} (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) (σ : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ g) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ (φ n), 0))) atTop (𝓝 (g z))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g y ≤ E₀ := by
  -- The translates are Floer cylinders of energy at most `E₀`, so a subsequence converges.
  have hv (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ u k (z + (σ k, 0)) :=
    (hu k).comp (contDiff_id.add contDiff_const).contMDiff
  have hper' (k : ℕ) (s t : ℝ) : u k ((s, t + 1) + (σ k, 0)) = u k ((s, t) + (σ k, 0)) := by
    simpa using hper k (s + σ k) t
  have hS (k : ℕ) : (· + ((σ k, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico 0 1) = univ ×ˢ Ico 0 1 := by
    ext z; simp
  obtain ⟨φ, g, hφ, -, hg, hgper, hconv, hpt, hd, hgfl, hgint, hgE⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact hωe hH hHper hJ
      hJper hJt hJ₀ he he_inj hv hper'
      (fun k z ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp)
        ((show (z + (σ k, 0)).2 = z.2 by simp) ▸ hfl k (z + (σ k, 0))))
      (fun k ↦ hS k ▸
        (ω.integrableOn_floerEnergyDensity_cylindrical_comp_add_right_iff H _ _ _).2 (hint k))
      fun k ↦ hS k ▸
        (ω.setIntegral_floerEnergyDensity_cylindrical_comp_add_right H _ _ _).trans_le (hE k)
  -- By elliptic regularity the `C¹` limit is `C²`.
  exact ⟨φ, g, hφ, contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical hω (n := 2) hH hJ hg
    hgfl, hgper, hconv, hpt, hd, hgfl, hgint, hgE⟩

omit [T2Space M] in
/-- **Floer cylinders normalized at a regular action value converge to a level.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, as for the symplectic form of
a closed symplectically aspherical manifold, `H` a `C³` Hamiltonian of period one in time, and
`J_t` almost complex structures as in the compactness theorem
(`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`, in this namespace),
with `e : M → F'` an injective `C¹` map into a normed space. Let `u_k` be smooth Floer cylinders of
period one in `t`, with integrable energy density over the strip `ℝ × [0, 1)` and energy at most
`E₀`, and `σ_k` shifts at which the loops `u_k(σ_k, ·)` have caps and actions tending to a value
`a` that is not the action of any one-periodic orbit with a cap.

Then along a subsequence `φ` the translates `(s, t) ↦ u_k(s + σ_k, t)` converge to a `C²` Floer
cylinder `g` of period one in `t`: locally uniformly after `e`, pointwise in `M`, and in `C¹` in
every extended chart. The limit `g` has integrable energy density over the strip and energy at most
`E₀`, its loop at `s = 0` has a cap and action `a`, and it is not stationary
(`TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`): it is a
level of the sequence. The `C¹` limit of the compactness theorem is `C²` by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`). -/
theorem exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {e : M → F'} (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀)
    {σ : ℕ → ℝ} (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (σ k, t)) {a : ℝ}
    (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hσa : Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (σ k, t)) atTop (𝓝 a)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ g) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ (φ n), 0))) atTop (𝓝 (g z))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g y ≤ E₀ ∧
      (∃ w, IsCap I w fun t ↦ g (0, t)) ∧
      contractibleLoopAction ω.val H (fun t ↦ g (0, t)) = a ∧ ∃ s t, g (s, t) ≠ g (0, t) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- The translates converge along a subsequence to a `C²` Floer cylinder.
  obtain ⟨φ, g, hφ, hg₂, hgper, hconv, hpt, hd, hgfl, hgint, hgE⟩ :=
    exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt
      hJ₀ he he_inj hu hper hfl hint hE σ
  have hv (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ u k (z + (σ k, 0)) :=
    (hu k).comp (contDiff_id.add contDiff_const).contMDiff
  have hper' (k : ℕ) (s t : ℝ) : u k ((s, t + 1) + (σ k, 0)) = u k ((s, t) + (σ k, 0)) := by
    simpa using hper k (s + σ k) t
  -- The loops of the translates at `s = 0` are the loops of the `u_k` at `σ_k`.
  have hloop (n : ℕ) : (fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0))) = fun t ↦ u (φ n) (σ (φ n), t) :=
    funext fun t ↦ by simp
  have hcapσ (n : ℕ) : ∃ w, IsCap I w fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0)) :=
    hloop n ▸ hcap (φ n)
  have hua : Tendsto (fun n ↦ contractibleLoopAction ω.val H
      fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0))) atTop (𝓝 a) :=
    (hσa.comp hφ.tendsto_atTop).congr fun n ↦ congr_arg _ (hloop n).symm
  have hv₂ (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 fun z ↦ u (φ n) (z + (σ (φ n), 0)) :=
    (hv (φ n)).of_le (by simp)
  have hH₀ : Continuous (uncurry H) := hH.continuous
  -- The loop of `g` at `s = 0` has a cap and the limit action `a`, and `g` is not stationary.
  obtain ⟨hw, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    hωe hH₀ he.continuous he_inj hv₂ (fun n ↦ hper' (φ n)) hcapσ hg₂ hgper hconv hd
  exact ⟨φ, g, hφ, hg₂, hgper, hconv, hpt, hd, hgfl, hgint, hgE, hw, tendsto_nhds_unique hA hua,
    exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction hωe hH₀ he.continuous he_inj hv₂
      (fun n ↦ hper' (φ n)) hcapσ ha hua hg₂ hgper hgfl hconv hd⟩

omit [T2Space M] in
/-- **A level of a breaking sequence of Floer cylinders at a regular action value.** Let `ω`, `H`,
`J_t`, `e` and the Floer cylinders `u_k` be as in
`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction` (in this namespace),
one loop of each `u_k` having a cap. Let `a` be a regular action value, not the action of any
one-periodic orbit with a cap, lying between the actions of two loops of each `u_k`, as for
Floer cylinders running from an orbit of action above `a` to an orbit of action below `a`.

Then there are shifts `σ_k` at which the loop of `u_k` has action exactly `a`, chosen by the
continuity of the action along the cylinder
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_uIcc_contractibleLoopAction_eq`), and along a
subsequence `φ` the translates `(s, t) ↦ u_k(s + σ_k, t)` converge to a `C²` Floer cylinder `g` of
period one in `t`: locally uniformly after `e`, pointwise in `M`, and in `C¹` in every extended
chart. The limit `g` has integrable energy density over the strip and energy at most `E₀`, its loop
at `s = 0` has a cap and action `a`, and it is not stationary: it is a level of the sequence. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {e : M → F'} (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a : ℝ}
    (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hlo : ∀ k, ∃ s, contractibleLoopAction ω.val H (fun t ↦ u k (s, t)) ≤ a)
    (hhi : ∀ k, ∃ s, a ≤ contractibleLoopAction ω.val H (fun t ↦ u k (s, t))) :
    ∃ σ : ℕ → ℝ, (∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = a) ∧
      ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → M), StrictMono φ ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ g)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ (φ n), 0))) atTop (𝓝 (g z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g y ≤ E₀ ∧
        (∃ w, IsCap I w fun t ↦ g (0, t)) ∧
        contractibleLoopAction ω.val H (fun t ↦ g (0, t)) = a ∧ ∃ s t, g (s, t) ≠ g (0, t) := by
  have hu₂ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k) := (hu k).of_le (by simp)
  have hper₂ (k : ℕ) (z : ℝ × ℝ) : u k (z.1, z.2 + 1) = u k z := hper k z.1 z.2
  -- Shift each cylinder to a loop of action `a`, by the intermediate value theorem.
  have hσ (k : ℕ) : ∃ σ, contractibleLoopAction ω.val H (fun t ↦ u k (σ, t)) = a := by
    obtain ⟨s₁, h₁⟩ := hlo k
    obtain ⟨s₂, h₂⟩ := hhi k
    obtain ⟨σ, -, hσ⟩ := hω.exists_mem_uIcc_contractibleLoopAction_eq hωe
      (hH.of_le (by norm_num)) (hu₂ k) (hper₂ k) (hcap k) h₂ h₁
    exact ⟨σ, hσ⟩
  choose σ hσ using hσ
  -- Every loop of `u_k` has a cap, so the normalized cylinders converge to a level.
  exact ⟨σ, hσ, hω.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction hωe
    hH hHper hJ hJper hJt hJ₀ he he_inj hu hper hfl hint hE
    (fun k ↦ exists_isCap_of_exists_isCap (hu₂ k) (hper₂ k) (hcap k) (σ k)) ha
    (by simp only [hσ, tendsto_const_nhds])⟩

end Shift

end IsNondegenerate

end TauCeti.SmoothTwoForm
