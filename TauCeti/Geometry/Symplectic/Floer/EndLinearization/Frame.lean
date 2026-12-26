/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UnitaryFrame
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# The linearized Floer operator on a cylindrical end of a manifold, in a frame

Let `u` be a map from the `(s, t)`-plane to a manifold `M`, let `J_t` and `H_t` be time-dependent
Floer data, and let `D_u` be the intrinsic linearized Floer operator for the cylindrical
perturbation `Ks = 0`, `Kt = H_t` (`TauCeti.SmoothTwoForm.floerLinearization`). In a frame `Φ` of
`u^* TM` it is a real Cauchy–Riemann operator `∂_s + i ∂_t + C(s, t)` with zeroth-order
coefficient `C` (`TauCeti.SmoothTwoForm.floerFrameCoeff`). This file computes the limit of `C` on an
end of `u` which converges to an orbit `x(t) = φ_{s₀, t}(x)` of the Hamiltonian flow `φ` of `H`.

Write a frame along the orbit relative to the linearized flow, as `dφ_{s₀, t}(x) ∘ Ψ_t`. If it
carries `i` to `J`, the linearized operator at the stationary cylinder over the orbit reads
`∂_s + i (∂_t - S_t)` with `S_t = -Ψ_t⁻¹ Ψ'_t` (`TauCeti.trivializedCoeff Ψ 0`), by
`TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UnitaryFrame`. The result here is that,
for a torsion-free connection `∇`, `C(s, t) → -i S_t`: the linearized operator along `u` is
asymptotic to the stationary cylinder operator of the orbit, in one frame of `u^* TM` and with no
chart of `M`.

* `TauCeti.SmoothTwoForm.tendsto_floerLinearization`: if the points `u z`, the velocities `∂_t u`,
  the values of a field `ξ` along `u` and its covariant derivatives `∇_s ξ`, `∇_t ξ` converge in the
  tangent bundle, so does `D_u ξ`, to the value of its formula on the limits.
* `TauCeti.SmoothTwoForm.tendsto_floerFrameCoeff`: the resulting convergence of the coefficient `C`
  in a frame which converges with its two covariant derivatives.
* `TauCeti.SmoothTwoForm.tendsto_floerFrameCoeff_of_tendsto_timeDependentFlowOf`: for a
  torsion-free connection `∇`, when the limits are those of the stationary cylinder over an orbit,
  `C` converges to `-i S_t`.
* `TauCeti.SmoothTwoForm.tendsto_curveVelocity_snd_of_floer`: along a solution of the Floer equation
  the decay `∂_s u → 0` over the orbit already gives the convergence `∂_t u → X_{G_t}`.
* `tendstoUniformlyOn_floerFrameCoeff_of_tendsto_timeDependentFlowOf` (in the namespace
  `TauCeti.SmoothTwoForm`): for a torsion-free connection `∇` and a frame `Φ(s, t) = Θ_t(u(s, t))`
  coming from a `C¹` time-dependent frame `Θ` of `TM` near the orbit, `C¹` convergence of `u` to
  the orbit gives `C(s, t) → -i S_t` uniformly on compact sets of times.

The first four statements are along an arbitrary filter on the `(s, t)`-plane on which `t`
converges, so that they apply to positive and negative ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator `∂s + J₀ ∂t + S(s, t)` with `S(s, t) → S^±(t)`
  obtained from the linearized operator in a unitary trivialization.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator) and Section 8.1 (Hamiltonian perturbations).
-/

public section

open Bundle CovariantDerivative Filter TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {G : ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {l : Filter (ℝ × ℝ)} {t₀ : ℝ} {y₀ : M}

/-- **The linearized Floer operator passes to limits.** Let `J` and `X_{G}` be jointly `C¹` at
`(t₀, y₀)`, and let `z = (s, t)` run along a filter on which `t → t₀`. If the velocities
`∂_t u`, the field `ξ` along `u` and its covariant derivatives `∇_s ξ`, `∇_t ξ` converge in the
tangent bundle to vectors `η`, `ξ₀`, `ξs`, `ξt` at `y₀`, then

`D_u ξ → ξs + (∇_{ξ₀} J)(η - X_{G_{t₀}}) + J (ξt - ∇_{ξ₀} X_{G_{t₀}})`

in the tangent bundle, for the cylindrical perturbation `Ks = 0`, `Kt = G_t`. -/
theorem tendsto_floerLinearization
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2)) (t₀, y₀))
    (hX : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M))
      (t₀, y₀))
    (hl : Tendsto Prod.snd l (𝓝 t₀)) {η : TangentSpace I y₀}
    (hu : Tendsto (fun z ↦ (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M)) l
      (𝓝 ⟨y₀, η⟩))
    {ξ : ∀ z, TangentSpace I (u z)} {ξ₀ ξs ξt : TangentSpace I y₀}
    (hξ : Tendsto (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)) l (𝓝 ⟨y₀, ξ₀⟩))
    (hξs : Tendsto (fun z ↦ (⟨u z, alongCurve cov (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) z.1⟩ :
      TangentBundle I M)) l (𝓝 ⟨y₀, ξs⟩))
    (hξt : Tendsto (fun z ↦ (⟨u z, alongCurve cov (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) z.2⟩ :
      TangentBundle I M)) l (𝓝 ⟨y₀, ξt⟩)) :
    Tendsto (fun z ↦ (⟨u z, ω.floerLinearization cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ G w.2)
        u ξ z⟩ : TangentBundle I M)) l
      (𝓝 ⟨y₀, ξs + cov.hom cov (J t₀) y₀ ξ₀ (η - ω.hamiltonianVectorField (G t₀) y₀) +
        J t₀ y₀ (ξt - cov (ω.hamiltonianVectorField (G t₀)) y₀ ξ₀)⟩) := by
  have h0 : ContMDiffCovariantDerivative cov 0 :=
    .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) inferInstance (by simp)
  have h0' : ContMDiffCovariantDerivative (cov.hom cov) 0 :=
    .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) inferInstance (by simp)
  have hy : Tendsto u l (𝓝 y₀) :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hξ
  have hXu : Tendsto (fun z ↦ (⟨u z, ω.hamiltonianVectorField (G z.2) (u z)⟩ :
      TangentBundle I M)) l (𝓝 ⟨y₀, ω.hamiltonianVectorField (G t₀) y₀⟩) :=
    hX.continuousAt.tendsto.comp (hl.prodMk_nhds hy)
  have hJu := hJ.continuousAt.tendsto.comp (hl.prodMk_nhds hy)
  have hdX := cov.tendsto_family_apply (W := fun t y ↦ ω.hamiltonianVectorField (G t) y) hX hl hξ
  have hdJ := (cov.hom cov).tendsto_family_apply hJ hl hξ
  have h := tendsto_mk_add ℝ
    (tendsto_mk_add ℝ hξs (tendsto_mk_clm_apply hdJ (tendsto_mk_sub ℝ hu hXu)))
    (tendsto_mk_clm_apply hJu (tendsto_mk_sub ℝ hξt hdX))
  refine h.congr fun z ↦ congrArg (TotalSpace.mk' E (u z)) ?_
  rw [floerLinearization_def]
  simp only [hamiltonianVectorField_const, CovariantDerivative.zero, Pi.zero_apply, zero_apply,
    sub_zero]

/-- **The zeroth-order coefficient in a converging frame converges.** In the setting of
`TauCeti.SmoothTwoForm.tendsto_floerLinearization`, let `Φ` be a frame along `u` which converges in
the tangent bundle to an isomorphism `Φ₀ : F → T_{y₀} M`, together with its covariant derivatives
`∇_s (Φ v) → Φs v` and `∇_t (Φ v) → Φt v` for every vector `v`. Then the zeroth-order coefficient of
`D_u` in the frame converges to the map `C₀` determined by

`Φ₀ (C₀ v) = Φs v + (∇_{Φ₀ v} J)(η - X_{G_{t₀}}) + J (Φt v - ∇_{Φ₀ v} X_{G_{t₀}})`. -/
theorem tendsto_floerFrameCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2)) (t₀, y₀))
    (hX : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M))
      (t₀, y₀))
    (hl : Tendsto Prod.snd l (𝓝 t₀)) {η : TangentSpace I y₀}
    (hu : Tendsto (fun z ↦ (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M)) l
      (𝓝 ⟨y₀, η⟩))
    {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {Φ₀ : F →L[ℝ] TangentSpace I y₀}
    {Φs Φt : F → TangentSpace I y₀} (hΦ₀ : Φ₀.IsInvertible)
    (hΦ : ∀ v, Tendsto (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) l (𝓝 ⟨y₀, Φ₀ v⟩))
    (hΦs : ∀ v, Tendsto (fun z ↦ (⟨u z, alongCurve cov (fun s ↦ u (s, z.2))
      (fun s ↦ Φ (s, z.2) v) z.1⟩ : TangentBundle I M)) l (𝓝 ⟨y₀, Φs v⟩))
    (hΦt : ∀ v, Tendsto (fun z ↦ (⟨u z, alongCurve cov (fun t ↦ u (z.1, t))
      (fun t ↦ Φ (z.1, t) v) z.2⟩ : TangentBundle I M)) l (𝓝 ⟨y₀, Φt v⟩))
    {C₀ : F →L[ℝ] F} (hC₀ : ∀ v, Φ₀ (C₀ v) =
      Φs v + cov.hom cov (J t₀) y₀ (Φ₀ v) (η - ω.hamiltonianVectorField (G t₀) y₀) +
        J t₀ y₀ (Φt v - cov (ω.hamiltonianVectorField (G t₀)) y₀ (Φ₀ v))) :
    Tendsto (fun z ↦ ω.floerFrameCoeff cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ G w.2) u Φ z) l
      (𝓝 C₀) := by
  refine ω.tendsto_floerFrameCoeff_of_tendsto_floerLinearization cov _ _ _ u hΦ₀ hΦ fun v ↦ ?_
  rw [hC₀]
  exact ω.tendsto_floerLinearization cov hJ hX hl hu (hΦ v) (hΦs v) (hΦt v)

variable [BoundarylessManifold I M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {s₀ : ℝ} {x : M} {Ψ : ℝ → F →L[ℝ] E}

/-- **The zeroth-order coefficient at an orbit.** Let `∇` be a torsion-free connection and let
`x(t) = φ_{s₀, t}(x)` be a trajectory of the Hamiltonian flow `φ` of `G`, defined at time `t₀`, and
let `Ψ_t : F → T_x M` be differentiable and invertible at `t₀`, such that `dφ_{s₀, t₀}(x) ∘ Ψ_{t₀}`
carries `i` to `J_{t₀}`. Let `u` be a map and `Φ` a frame along it such that, along a filter on
which `t → t₀`, the velocities `∂_t u` converge to `X_{G_{t₀}}(x(t₀))` and, for every `v`, the
fields `Φ v`, `∇_s (Φ v)`, `∇_t (Φ v)` converge to the values at `t₀` of the field
`dφ_{s₀, t}(x) (Ψ_t v)` along the orbit, of `0`, and of its covariant derivative along the orbit.
Then the zeroth-order coefficient of `D_u` in the frame `Φ` converges to `-i S_{t₀}`, where
`S_t = -Ψ_t⁻¹ Ψ'_t` is the coefficient of the stationary cylinder operator `∂s + i (∂t - S_t)` of
the orbit. -/
theorem tendsto_floerFrameCoeff_of_tendsto_timeDependentFlowOf (htor : cov.IsTorsionFree)
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2))
      (t₀, timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀ x))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    (h : ((s₀, t₀), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hΨ : DifferentiableAt ℝ Ψ t₀) (hΨi : (Ψ t₀).IsInvertible)
    (hJΨ : ∀ v, J t₀ (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀ x)
        (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀) x
          (Ψ t₀ v)) =
      mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀) x
        (Ψ t₀ (Complex.I • v)))
    (hl : Tendsto Prod.snd l (𝓝 t₀))
    (hu : Tendsto (fun z ↦ (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M)) l
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀ x,
        ω.hamiltonianVectorField (G t₀)
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀ x)⟩))
    {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)}
    (hΦ : ∀ v, Tendsto (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) l
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀ x,
        mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀) x
          (Ψ t₀ v)⟩))
    (hΦs : ∀ v, Tendsto (fun z ↦ (⟨u z, alongCurve cov (fun s ↦ u (s, z.2))
      (fun s ↦ Φ (s, z.2) v) z.1⟩ : TangentBundle I M)) l
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀ x, 0⟩))
    (hΦt : ∀ v, Tendsto (fun z ↦ (⟨u z, alongCurve cov (fun t ↦ u (z.1, t))
      (fun t ↦ Φ (z.1, t) v) z.2⟩ : TangentBundle I M)) l
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀ x,
        alongCurve cov (fun t ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x)
          (fun t ↦ mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t) x
            (Ψ t v)) t₀⟩)) :
    Tendsto (fun z ↦ ω.floerFrameCoeff cov (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ G w.2) u Φ z) l
      (𝓝 (-(Complex.I • trivializedCoeff Ψ (fun _ ↦ 0) t₀))) := by
  have hdφ : (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀) x :
      E →L[ℝ] E).IsInvertible :=
    (isLocalDiffeomorphAt_timeDependentFlowOf le_rfl (hX.of_le one_le_two) h).isInvertible_mfderiv
      one_ne_zero
  refine ω.tendsto_floerFrameCoeff cov hJ (hX.of_le one_le_two).contMDiffAt hl hu
    (Φ₀ := (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀) x).comp
      (Ψ t₀)) (hdφ.comp hΨi) hΦ hΦs hΦt fun v ↦ ?_
  -- The limit is the linearization at the stationary cylinder over the orbit, in the frame.
  have h₁ := ω.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff cov
    htor (fun w ↦ J w.2) hX (ζ := fun _ ↦ v) (z := (0, t₀)) h hΨ hΨi hJΨ
    (differentiableAt_const _) (differentiableAt_const _)
  rw [floerLinearization_timeDependentFlowOf ω cov _ (hX.of_le one_le_two) _ h,
    Floer.stationaryJetCoeff_apply] at h₁
  simp only [zero_add, deriv_const, zero_sub, smul_neg,
    AlmostComplexStructure.ofComplexModule_apply] at h₁
  simp only [sub_self, map_zero, add_zero, zero_add]
  exact h₁.symm.trans (add_eq_right.2 (alongCurve_const_const cov _
    (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t₀) x
      (Ψ t₀ v)) 0))

omit [T2Space M] [BoundarylessManifold I M] in
/-- **On a Floer solution, `∂_s u → 0` gives `∂_t u → X`.** Let `J` and `X_G` be continuous at
`(t₀, y₀)`, and let `u` solve the Floer equation `∂_s u + J_t (∂_t u - X_{G_t}) = 0` at the points
`z = (s, t)` of a filter along which `t → t₀`. If `∂_s u` converges in the tangent bundle to the
zero vector at `y₀`, then `∂_t u = X_{G_t} + J_t ∂_s u` converges to `X_{G_{t₀}}(y₀)`. -/
theorem tendsto_curveVelocity_snd_of_floer
    {J : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    (hJ : ContinuousAt (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (t₀, y₀))
    (hX : ContinuousAt
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)) (t₀, y₀))
    (hl : Tendsto Prod.snd l (𝓝 t₀))
    (hu : ∀ᶠ z in l, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hfl : ∀ᶠ z in l, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G w.2) u z).toLinearMap)
    (hus : Tendsto (fun z ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M)) l
      (𝓝 ⟨y₀, 0⟩)) :
    Tendsto (fun z ↦ (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M)) l
      (𝓝 ⟨y₀, ω.hamiltonianVectorField (G t₀) y₀⟩) := by
  have hy : Tendsto u l (𝓝 y₀) :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hus
  have hXu : Tendsto (fun z ↦ (⟨u z, ω.hamiltonianVectorField (G z.2) (u z)⟩ :
      TangentBundle I M)) l (𝓝 ⟨y₀, ω.hamiltonianVectorField (G t₀) y₀⟩) :=
    hX.tendsto.comp (hl.prodMk_nhds hy)
  have h := tendsto_mk_add ℝ hXu
    (tendsto_mk_clm_apply (hJ.tendsto.comp (hl.prodMk_nhds hy)) hus)
  rw [map_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hu, hfl] with z hz hfz
  refine congrArg (TotalSpace.mk' E (u z)) ?_
  have hF := (ω.floerOperator_eq_zero_iff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ G w.2) hz).2 hfz
  rw [floerOperator_def, hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    LinearMap.coe_toContinuousLinearMap'] at hF
  -- Apply `J` to the equation.
  have h' := congrArg (J z.2 (u z)) (eq_neg_of_add_eq_zero_left hF)
  rw [map_neg, AlmostComplexStructure.apply_apply, neg_neg] at h'
  rw [LinearMap.coe_toContinuousLinearMap', h', add_sub_cancel]

/-- **The linearized Floer operator on an end converging to an orbit.** Let `∇` be a torsion-free
connection, and let `u(s, ·)` converge in `C¹` along `l`, on a compact set `T` of times, to a
trajectory `x(t) = φ_{s₀, t}(x)` of the Hamiltonian flow `φ` of `G`: for each `t₀ ∈ T`, as `s` runs
along `l` and `t → t₀` in `T`, the velocities `∂_s u` and `∂_t u` converge in the tangent bundle to
`0` and to `X_{G_{t₀}}` at `x(t₀)`. Let `Θ_t(y) : F → T_y M` be a time-dependent frame of `TM`,
jointly `C¹` at the points `(t, x(t))` with `t ∈ T`, which carries `i` to `J` there and is
`dφ_{s₀, t}(x) ∘ Ψ_t` along the orbit for a `C¹` family of invertible maps `Ψ_t : F → T_x M`. Then
the zeroth-order coefficient `C` of the linearized operator `D_u` in the frame
`Φ(s, t) = Θ_t(u(s, t))` satisfies

`C(s, t) → -i S_t` uniformly for `t ∈ T`,

where `S_t = -Ψ_t⁻¹ Ψ'_t` is the coefficient of the stationary cylinder operator
`∂s + i (∂t - S_t)` of the orbit in this frame. -/
theorem tendstoUniformlyOn_floerFrameCoeff_of_tendsto_timeDependentFlowOf (htor : cov.IsTorsionFree)
    {l : Filter ℝ} {T : Set ℝ} (hT : IsCompact T)
    (hJ : ∀ t ∈ T, ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2))
      (t, timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    (h : ∀ t ∈ T, ((s₀, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hΨ : ContDiff ℝ 1 Ψ) (hΨi : ∀ t, (Ψ t).IsInvertible)
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}
    (hΘ : ∀ v, ∀ t ∈ T, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, Θ p.1 p.2 v⟩ : TangentBundle I M))
      (t, timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x))
    (hΘΨ : ∀ t v, Θ t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x) v =
      mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t) x (Ψ t v))
    (hJΘ : ∀ t ∈ T, ∀ v,
      J t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x)
        (Θ t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x) v) =
      Θ t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x) (Complex.I • v))
    (hu : ∀ᶠ s in l, ∀ t ∈ T, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t))
    (hus : ∀ t ∈ T, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M)) (l ×ˢ 𝓝[T] t)
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x, 0⟩))
    (hut : ∀ t ∈ T, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u z, curveVelocity I (fun t ↦ u (z.1, t)) z.2⟩ : TangentBundle I M)) (l ×ˢ 𝓝[T] t)
      (𝓝 ⟨timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x,
        ω.hamiltonianVectorField (G t)
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x)⟩)) :
    TendstoUniformlyOn (fun s t ↦ ω.floerFrameCoeff cov (fun w ↦ J w.2) (fun _ _ ↦ 0)
        (fun w ↦ G w.2) u (fun w ↦ Θ w.2 (u w)) (s, t))
      (fun t ↦ -(Complex.I • trivializedCoeff Ψ (fun _ ↦ 0) t)) l T := by
  have h0 : ContMDiffCovariantDerivative cov 0 :=
    .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) inferInstance (by simp)
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hS : Continuous fun t ↦ -(Complex.I • trivializedCoeff Ψ (fun _ ↦ 0) t) :=
    ((continuous_trivializedCoeff hΨ hΨi continuous_const).const_smul Complex.I).neg
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hT,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t₀ ht₀
  have hl : Tendsto Prod.snd (l ×ˢ 𝓝[T] t₀) (𝓝 t₀) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hud : ∀ᶠ z in l ×ˢ 𝓝[T] t₀, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z := by
    filter_upwards [hu.prod_inl (𝓝[T] t₀), tendsto_snd.eventually self_mem_nhdsWithin] with z hz hzT
    exact hz z.2 hzT
  refine Tendsto.mono_right (Tendsto.prodMk_nhds (hS.continuousAt.tendsto.comp hl) ?_)
    (nhds_le_uniformity _)
  have hxt := hasMFDerivAt_timeDependentFlowOf (hX.of_le one_le_two) (h t₀ ht₀)
  refine ω.tendsto_floerFrameCoeff_of_tendsto_timeDependentFlowOf cov htor (hJ t₀ ht₀) hX (h t₀ ht₀)
    (hΨ.differentiable one_ne_zero t₀) (hΨi t₀)
    (fun v ↦ by simpa only [hΘΨ] using hJΘ t₀ ht₀ v) hl (hut t₀ ht₀) (fun v ↦ ?_) (fun v ↦ ?_)
    fun v ↦ ?_
  · rw [← hΘΨ]
    exact (hΘ v t₀ ht₀).continuousAt.tendsto.comp (hl.prodMk_nhds
      (((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp (hus t₀ ht₀)))
  · have hlim := cov.tendsto_alongCurve_family_apply (Y := fun t y ↦ Θ t y v) (hΘ v t₀ ht₀)
      (l := l ×ˢ 𝓝[T] t₀) (c := fun z s ↦ u (s, z.2)) (τ := fun z _ ↦ z.2) (r := Prod.fst)
      (τ' := fun _ ↦ 0) (.of_forall fun z ↦ hasDerivAt_const _ _)
      (hud.mono fun z hz ↦ hz.comp z.1 (f := fun s : ℝ ↦ (s, z.2))
        (differentiableAt_id.prodMk (differentiableAt_const _)).mdifferentiableAt)
      hl tendsto_const_nhds (hus t₀ ht₀)
    -- The limit is the covariant derivative on the zero vector.
    exact hlim.trans_eq (congrArg (fun w ↦ 𝓝 (TotalSpace.mk' E _ w)) (map_zero _))
  · have hlim := cov.tendsto_alongCurve_family_apply (Y := fun t y ↦ Θ t y v) (hΘ v t₀ ht₀)
      (l := l ×ˢ 𝓝[T] t₀) (c := fun z t ↦ u (z.1, t)) (τ := fun _ t ↦ t) (r := Prod.snd)
      (τ' := fun _ ↦ 1) (.of_forall fun z ↦ hasDerivAt_id _)
      (hud.mono fun z hz ↦ hz.comp z.2 (f := fun t : ℝ ↦ (z.1, t))
        ((differentiableAt_const _).prodMk differentiableAt_id).mdifferentiableAt)
      hl tendsto_const_nhds (hut t₀ ht₀)
    refine hlim.trans_eq (congrArg (fun w ↦ 𝓝 (TotalSpace.mk' E _ w)) ?_)
    -- The limit is the covariant derivative along the orbit, whose velocity is `X`.
    simp only [← hΘΨ]
    have hcomp := cov.alongCurve_family_apply_eq_alongMap_snd (Y := fun t y ↦ Θ t y v)
      (τ := fun t ↦ t) ((hΘ v t₀ ht₀).mdifferentiableAt one_ne_zero) (hasDerivAt_id t₀)
      hxt.mdifferentiableAt
    rw [curveVelocity_timeDependentFlowOf (hX.of_le one_le_two) (h t₀ ht₀)] at hcomp
    exact hcomp.symm

end TauCeti.SmoothTwoForm
