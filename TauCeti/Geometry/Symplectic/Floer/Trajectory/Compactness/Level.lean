/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Convergence
import TauCeti.Geometry.Symplectic.Floer.Breaking.Manifold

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
* **The level is not stationary.** If the limit `g` were stationary, the loop `x = g(0, ·)` would be
  a one-periodic orbit with a cap, and the actions of the loops at `s = 0` would tend to its action,
  which is not regular.

The vector-space version, with the action of a symplectic vector space and Lipschitz bounds in
place of the compactness theorem, is
`TauCeti.SymplecticForm.exists_apply_ne_apply_zero_of_tendstoLocallyUniformly`. The selection of
the shifts and the assembly of the levels into a broken trajectory on a manifold are not treated
here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories of symplectically aspherical
  manifolds.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of Floer trajectories to broken trajectories.
-/

public section

open Filter Function Set Topology
open scoped Manifold Uniformity

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [UniformSpace F] [T2Space F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {g : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- **A stationary Floer cylinder lies over a periodic orbit.** Let `g` be a differentiable map of
period one in `t` solving the Floer equation `∂ₛ g + J_t(g) (∂ₜ g - X_{H_t}(g)) = 0` everywhere.
If `g` does not depend on `s`, then `t ↦ g(0, t)` is a one-periodic orbit of the Hamiltonian vector
field of `H`. -/
theorem mem_periodicSolutions_of_forall_apply_eq (hg : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I g)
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
  rwa [Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ g (a, b)) hgt,
    ← stdComplexLineImag_eq, (mfderiv_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq hgt
      (hgfl (0, t)) fun r ↦ hst r t).2] at h

/-- **A limit of Floer cylinders at a regular action value is not stationary.** Let `ω` be a
weakly exact two-form on a compact boundaryless manifold `M` and `H` a continuous Hamiltonian. Let
`u_k` be `C²` maps of period one in `t` whose loops `t ↦ u_k(0, t)` have caps, and whose actions
`A_H(u_k(0, ·))` tend to a value `a` that is not the action of any one-periodic orbit of `X_H`
with a cap. Let the `u_k` converge to a `C²` Floer cylinder `g` of period one in `t` (for smooth
data the `C¹` limit of the compactness theorem is smooth by elliptic regularity,
`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), as in that theorem:
locally uniformly after an injective continuous map `e` of `M` into a Hausdorff uniform space, with
their derivatives converging locally uniformly in every extended chart. Then `g` depends on `s`:
`g(s, t) ≠ g(0, t)` for some `s` and `t`. -/ theorem
    exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction [CompactSpace M] (hωe :
    IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F} (he : Continuous e) (he_inj :
    Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k)) (hper : ∀ k s t, u
    k (s, t + 1) = u k (s, t)) (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (0, t)) {a : ℝ}
    (ha : a ∉ contractibleLoopAction ω.val H ''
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
  have hloop : ∀ {P : ℝ × ℝ → M}, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 P →
      ContMDiff 𝓘(ℝ) I 2 fun t ↦ P (0, t) :=
    fun hP ↦ hP.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hγ : ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ) I 2 (fun t ↦ u k (0, t)) ∧
      Periodic (fun t ↦ u k (0, t)) 1 :=
    .of_forall fun k ↦ ⟨hloop (hu k), fun t ↦ hper k 0 t⟩
  -- The loops at `s = 0` converge in `C¹` to the loop `x = g(0, ·)`.
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℕ × ℝ ↦
      (⟨u p.1 (0, p.2), Manifold.curveVelocity I (fun τ ↦ u p.1 (0, τ)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨g (0, t), Manifold.curveVelocity I (fun τ ↦ g (0, τ)) t⟩) :=
    fun t _ ↦ (tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly he he_inj
      (fun k ↦ (hu k).of_le one_le_two) (hg.of_le one_le_two) hconv hd 0 t).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds)
  obtain ⟨w, hw⟩ := exists_isCap_of_tendsto (hloop hg) (fun t ↦ hgper 0 t) hγ hlim
    (.of_forall hcap)
  have hA := hωe.tendsto_contractibleLoopAction_of_isCap (ω.isSmoothForm.of_le (by simp)) hH hw
    hγ hlim
  -- A stationary limit lies over a periodic orbit, whose action is not regular.
  exact ha ⟨_, ⟨mem_periodicSolutions_of_forall_apply_eq (hg.mdifferentiable two_ne_zero) hgper
    hgfl hst, w, hw⟩, tendsto_nhds_unique hA hua⟩

end TauCeti.SmoothTwoForm
