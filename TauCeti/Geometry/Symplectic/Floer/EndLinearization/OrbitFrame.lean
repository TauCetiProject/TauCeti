/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.FrameTrivialization
public import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# Unitary frames near a periodic orbit

Let `x(t) = φ_{0,t}(x)` be a trajectory of the Hamiltonian flow `φ` of a time-dependent Hamiltonian
`G_t` on a manifold `M` with a two-form `ω` and time-dependent almost complex structures `J_t`. The
linearized Floer operator of a map converging to the orbit is read in a frame of `TM` near the
orbit, a time-dependent family `Θ_t(y) : F → T_y M` modelled on a complex inner product space `F`.
This file packages what such a frame has to satisfy for the operator to be asymptotic to a
stationary cylinder operator (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`): it is `C¹`, it carries
`i` to `J` along the orbit, it is periodic along the orbit, and relative to the linearized flow it
is `Θ_t(x(t)) = dφ_{0,t}(x) ∘ Ψ_t` for a `C⁴` family `Ψ_t : F → T_x M` of isomorphisms, each of
which carries `Im ⟪·, ·⟫` to `ω` at the base point `x`. Only this is required: `ω` need not be
closed, so the linearized flow need not preserve it, and nothing is asked of `Θ_t` and `ω` at the
other points of the orbit.

In this frame the operator of the orbit is `∂_s + i (∂_t - S_t)` with
`S_t = -Ψ_t⁻¹ Ψ'_t` (`TauCeti.trivializedCoeff Ψ 0`). The loop `S` has the properties under which
the index theory of cylindrical ends applies:

* it is `C³`, one-periodic, and infinitesimally symplectic for `Im ⟪·, ·⟫`
  (`contDiff_trivializedCoeff`, `periodic_trivializedCoeff`, `im_inner_trivializedCoeff_add_eq_zero`
  in the namespace `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`);
* the frame carries its propagator to the linearized flow along the orbit, read forwards
  (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.apply_dysonSeriesLeft`) and over the previous
  period (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.apply_sub_one_dysonSeriesLeft`).

The file also shows that along a solution of the Floer equation the decay `∂_s u → 0` over the orbit
already gives `∂_t u → X_{G_t}` (`TauCeti.SmoothTwoForm.tendsto_curveVelocity_snd_of_floer`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the asymptotic operators in a unitary trivialization).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (unitary trivializations).
-/

public section

open Bundle Filter Function TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-! ### The Floer equation at the end of a solution -/

/-- **On a Floer solution, `∂_s u → 0` gives `∂_t u → X`.** Let `J` and `X_G` be continuous at
`(t₀, y₀)`, and let `u` solve the Floer equation `∂_s u + J_t (∂_t u - X_{G_t}) = 0` at the points
`z = (s, t)` of a filter along which `t → t₀`. If `∂_s u` converges in the tangent bundle to the
zero vector at `y₀`, then `∂_t u = X_{G_t} + J_t ∂_s u` converges to `X_{G_{t₀}}(y₀)`. -/
theorem tendsto_curveVelocity_snd_of_floer (ω : SmoothTwoForm I M)
    {J : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {G : ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {l : Filter (ℝ × ℝ)} {t₀ : ℝ} {y₀ : M}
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

/-! ### Unitary frames near an orbit -/

variable [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A **unitary frame near an orbit.** For a two-form `ω`, time-dependent endomorphisms `J_t` of
`TM`, such as almost complex structures, and a time-dependent Hamiltonian `G_t` with flow `φ`, a
time-dependent family `Θ_t(y) : F → T_y M` of linear maps from a complex inner product space is a
unitary frame near the trajectory `x(t) = φ_{0,t}(x)`, with the family `Ψ_t : F → T_x M`, if it is
`C¹` near the trajectory, if along it `Θ_t(x(t)) = dφ_{0,t}(x) ∘ Ψ_t` is one-periodic and carries
`i` to `J_t`, and if the maps `Ψ_t` are isomorphisms carrying `Im ⟪·, ·⟫` to `ω` and depend on `t`
in a `C⁴` way. The tangent spaces of `M` are the model space `E` by definition, and `Ψ_t` is a
family of maps into `E`, which is `T_x M`. -/
structure IsUnitaryOrbitFrame (ω : SmoothTwoForm I M)
    (J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (G : ℝ → M → ℝ) (x : M)
    (Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y) (Ψ : ℝ → F →L[ℝ] E) : Prop where
  /-- The frame is `C¹`, in the time and the point jointly, at the points of the trajectory. -/
  contMDiffAt : ∀ v t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, Θ p.1 p.2 v⟩ : TangentBundle I M))
    (t, timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x)
  /-- Along the trajectory the frame is `dφ_{0,t}(x) ∘ Ψ_t`. -/
  apply_flow : ∀ t v, Θ t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x) v =
    mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t) x (Ψ t v)
  /-- Along the trajectory the frame carries `i` to `J`. -/
  apply_I_smul : ∀ t v, J t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x)
      (Θ t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x) v) =
    Θ t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x) (Complex.I • v)
  /-- Along the trajectory the frame is one-periodic, as a family of maps into the model space. -/
  mfderiv_add_one : ∀ t v,
    (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 (t + 1)) x
        (Ψ (t + 1) v) : E) =
      mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t) x (Ψ t v)
  /-- The frame relative to the linearized flow is `C⁴`. -/
  contDiff : ContDiff ℝ 4 Ψ
  /-- The frame relative to the linearized flow consists of isomorphisms. -/
  isInvertible : ∀ t, (Ψ t).IsInvertible
  /-- The frame carries `Im ⟪·, ·⟫` to `ω`. -/
  eval₂_apply : ∀ t v w, ω.eval₂ x (Ψ t v) (Ψ t w) = (inner ℂ v w).im

namespace IsUnitaryOrbitFrame

variable {ω : SmoothTwoForm I M} {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
  {G : ℝ → M → ℝ} {x : M} {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- The coefficient `S_t = -Ψ_t⁻¹ Ψ'_t` of the orbit in a unitary frame is `C³`. -/
theorem contDiff_trivializedCoeff [CompleteSpace F] (h : IsUnitaryOrbitFrame ω J G x Θ Ψ) :
    ContDiff ℝ 3 (trivializedCoeff Ψ fun _ ↦ 0) :=
  TauCeti.contDiff_trivializedCoeff (n := 3) h.contDiff h.isInvertible contDiff_const

omit [T2Space M] [BoundarylessManifold I M] in
/-- The coefficient `S_t = -Ψ_t⁻¹ Ψ'_t` of the orbit in a unitary frame is infinitesimally
symplectic for `Im ⟪·, ·⟫`. -/
theorem im_inner_trivializedCoeff_add_eq_zero (hω : ω.IsNondegenerate)
    (h : IsUnitaryOrbitFrame ω J G x Θ Ψ) (t : ℝ) (v w : F) :
    (inner ℂ (trivializedCoeff Ψ (fun _ ↦ 0) t v) w).im +
      (inner ℂ v (trivializedCoeff Ψ (fun _ ↦ 0) t w)).im = 0 := by
  let σ : SymplecticForm E := hω.symplecticFormAt x
  exact σ.im_inner_trivializedCoeff_add_eq_zero
    (h.contDiff.differentiable (by norm_num) t) (h.isInvertible t)
    (fun r v w ↦ (hω.symplecticFormAt_apply x _ _).trans (h.eval₂_apply r v w))
    (fun v w ↦ by simp) v w

variable (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
  (hG : Periodic G 1)
  (hx : ((0, 0 + 1), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
  (hfix : IsFixedPt (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 (0 + 1)) x)
include hX hG hx hfix

/-- For a periodic orbit, the return map `P = dφ_{0,1}(x)` satisfies `P ∘ Ψ_{t+1} = Ψ_t`. -/
private theorem mfderiv_comp_add_one (h : IsUnitaryOrbitFrame ω J G x Θ Ψ) (t : ℝ) :
    (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 (0 + 1)) x :
      E →L[ℝ] E) ∘L Ψ (t + 1) = Ψ t := by
  have hper : Periodic (fun t ↦ ω.hamiltonianVectorField (G t)) 1 := fun t ↦ by simp only [hG t]
  ext v
  exact injective_mfderiv_timeDependentFlowOf hX
    (mem_timeDependentFlowDomain_of_isFixedPt hX hper one_ne_zero hx hfix t)
    ((mfderiv_timeDependentFlowOf_add_period_apply_of_isFixedPt hX hper hx hfix
      (Ψ (t + 1) v) t).symm.trans (h.mfderiv_add_one t v))

/-- The coefficient `S_t = -Ψ_t⁻¹ Ψ'_t` of a one-periodic orbit in a unitary frame is
one-periodic. -/
theorem periodic_trivializedCoeff (h : IsUnitaryOrbitFrame ω J G x Θ Ψ) :
    Periodic (trivializedCoeff Ψ fun _ ↦ 0) 1 :=
  periodic_trivializedCoeff_of_comp (h.contDiff.differentiable (by norm_num)) h.isInvertible
    (h.mfderiv_comp_add_one hX hG hx hfix)
    fun _ ↦ (ContinuousLinearMap.comp_zero _).trans (ContinuousLinearMap.zero_comp _).symm

omit hX hG hx hfix [T2Space M] [BoundarylessManifold I M] in
/-- **The frame carries the propagator to the linearized flow.** In a unitary frame, the propagator
of the coefficient `S` of the orbit is `Ψ_t⁻¹ Ψ_0`. So the frame `dφ_{0,t}(x) ∘ Ψ_t` carries it to
`dφ_{0,t}(x) ∘ Ψ_0`, the linearized flow on the initial frame. -/
theorem apply_dysonSeriesLeft [CompleteSpace F] (h : IsUnitaryOrbitFrame ω J G x Θ Ψ)
    (t : ℝ) (v : F) :
    Ψ t (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v) = Ψ 0 v := by
  rw [dysonSeriesLeft_trivializedCoeff_apply (h.contDiff.of_le (by norm_num)) h.isInvertible
    continuous_const, (h.isInvertible t).self_apply_inverse, dysonSeriesLeft_const, smul_zero,
    NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- **The propagator over the previous period.** In a unitary frame along a one-periodic orbit, the
map `Ψ_{t-1}` carries the propagator of the coefficient `S` of the orbit at the time `t` to
`Ψ_{-1}`. So the frame `dφ_{0,t-1}(x) ∘ Ψ_{t-1}` carries it to the linearized flow at the time
`t - 1` on the vectors `Ψ_{-1} v`. -/
theorem apply_sub_one_dysonSeriesLeft [CompleteSpace F]
    (h : IsUnitaryOrbitFrame ω J G x Θ Ψ) (t : ℝ) (v : F) :
    Ψ (t - 1) (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v) = Ψ (-1) v := by
  have h₁ := h.mfderiv_comp_add_one hX hG hx hfix (t - 1)
  have h₂ := h.mfderiv_comp_add_one hX hG hx hfix (-1)
  rw [sub_add_cancel] at h₁
  rw [neg_add_cancel] at h₂
  -- With `P` the derivative of the return map, both sides are `P (Ψ_0 v)`.
  exact (DFunLike.congr_fun h₁ _).symm.trans
    ((congrArg _ (h.apply_dysonSeriesLeft t v)).trans (DFunLike.congr_fun h₂ v))

end IsUnitaryOrbitFrame

end TauCeti.SmoothTwoForm
