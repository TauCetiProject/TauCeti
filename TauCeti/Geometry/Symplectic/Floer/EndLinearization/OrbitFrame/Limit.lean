/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Frame

/-!
# The linearized Floer operator at an end, in a unitary frame near the orbit

Let `u` be a map from the `(s, t)`-plane to a manifold `M` which, for `s` far out along a filter,
solves the Floer equation `∂_s u + J_t (∂_t u - X_{G_t}) = 0`, and let `Θ` be a unitary frame near a
trajectory `x(t) = φ_{0,t}(x)` of the Hamiltonian flow of `G`, with the family `Ψ_t`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). If `∂_s u → 0` over the trajectory, then the
zeroth-order coefficient of the linearized operator along `u` in the frame `Θ_t(u)` converges to
`-i S_t` with `S_t = -Ψ_t⁻¹ Ψ'_t`, uniformly on compact sets of times
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.tendstoUniformlyOn_floerFrameCoeff`).

The Floer equation supplies the convergence `∂_t u → X_{G_t}`, so the decay of `∂_s u` is the only
asymptotic hypothesis. The filter is arbitrary, so the statement applies to positive and negative
ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the asymptotic operators in a unitary trivialization).
-/

public section

open Bundle CovariantDerivative Filter Function TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SmoothTwoForm I M} {J : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {G : ℝ → M → ℝ} {x : M} {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}

/-- **The linearized Floer operator at an end, in a unitary frame.** Let `ω` be nondegenerate, `∇` a
torsion-free connection, `G` a `C³` time-dependent Hamiltonian, and `Θ` a unitary frame near the
trajectory `x(t) = φ_{0,t}(x)` of its flow, with the family `Ψ_t`. Let `T` be a compact set of times
such that `J` is `C¹` at the points `(t, x(t))` with `t ∈ T`. Suppose that, for `s` far out along
`l` and all `t ∈ T`, the map `u` is differentiable at `(s, t)` and solves the Floer equation
`∂_s u + J_t (∂_t u - X_{G_t}) = 0` there. If `∂_s u → 0` over the trajectory, in the tangent bundle
and locally uniformly in `t ∈ T`, then the zeroth-order coefficient of the linearized operator along
`u` in the frame `Θ_t(u)` converges to `-i S_t` with `S_t = -Ψ_t⁻¹ Ψ'_t`, uniformly in `t ∈ T`. -/
theorem tendstoUniformlyOn_floerFrameCoeff
    (hΘ : ω.IsUnitaryOrbitFrame (fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) G x Θ Ψ)
    (hω : ω.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G)) {T : Set ℝ} (hT : IsCompact T)
    (hJ : ∀ t ∈ T, ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (t, timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x))
    (hx : ∀ t ∈ T, ((0, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    {l : Filter ℝ} {u : ℝ × ℝ → M}
    (hu : ∀ᶠ s in l, ∀ t ∈ T, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t))
    (hfl : ∀ᶠ s in l, ∀ t ∈ T, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J t (u (s, t))) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G w.2) u (s, t)).toLinearMap)
    (hus : ∀ t ∈ T, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M)) (l ×ˢ 𝓝[T] t)
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x, 0⟩)) :
    TendstoUniformlyOn (fun s t ↦ ω.floerFrameCoeff cov
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ G w.2) u
        (fun w ↦ Θ w.2 (u w)) (s, t))
      (fun t ↦ -(Complex.I • trivializedCoeff Ψ (fun _ ↦ 0) t)) l T := by
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2 (fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)) :=
    hω.contMDiff_hamiltonianVectorField_uncurry (n := 2) (by simp)
      (by rw [two_add_one_eq_three]; exact hG)
  have hev {P : ℝ × ℝ → Prop} (h : ∀ᶠ s in l, ∀ t ∈ T, P (s, t)) (t : ℝ) :
      ∀ᶠ z in l ×ˢ 𝓝[T] t, P z := by
    filter_upwards [h.prod_inl (𝓝[T] t), tendsto_snd.eventually self_mem_nhdsWithin] with z hz hzT
    exact hz z.2 hzT
  -- By the Floer equation, `∂_t u` converges too.
  exact ω.tendstoUniformlyOn_floerFrameCoeff_of_tendsto_timeDependentFlowOf cov htor
    (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) hT hJ hX hx
    (hΘ.contDiff.of_le (by norm_num)) hΘ.isInvertible (fun v t _ ↦ hΘ.contMDiffAt v t)
    hΘ.apply_flow (fun t _ ↦ hΘ.apply_I_smul t) hu hus fun t ht ↦
      ω.tendsto_curveVelocity_snd_of_floer (hJ t ht).continuousAt hX.contMDiffAt.continuousAt
        (tendsto_snd.mono_right nhdsWithin_le_nhds) (hev hu t) (hev hfl t) (hus t ht)

end TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame
