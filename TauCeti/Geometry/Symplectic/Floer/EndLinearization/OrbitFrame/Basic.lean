/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.FrameTrivialization
public import TauCeti.Geometry.Manifold.Flow.Periodic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Section.LinearFamily
import TauCeti.LinearAlgebra.Eigenspace.Transport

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
  in the namespace `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), so for a one-periodic orbit, which
  need not be contractible, it is an infinitesimally symplectic loop on the circle
  (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.exists_loop_trivializedCoeff`);
* the frame carries its propagator to the linearized flow along the orbit, read forwards
  (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.apply_dysonSeriesLeft`) and over the previous
  period (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.apply_sub_one_dysonSeriesLeft`);
* at a nondegenerate orbit its return map does not have the eigenvalue `1`
  (`not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff`, in the same namespace).

A `C⁴` loop `g_t : F → F` of unitary automorphisms changes a unitary frame near the orbit into
another (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.comp_unitary_loop`).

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
  [T2Space M] [BoundarylessManifold I M]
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

/-- Along the trajectory a unitary frame is injective, for a Hamiltonian with `C¹` Hamiltonian
vector field. -/
theorem injective (h : IsUnitaryOrbitFrame ω J G x Θ Ψ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {t : ℝ} (hx : ((0, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t)) :
    Injective (Θ t (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x)) := by
  intro v w hvw
  obtain ⟨e, he⟩ := h.isInvertible t
  simp only [h.apply_flow, ← he] at hvw
  exact e.injective (injective_mfderiv_timeDependentFlowOf hX hx hvw)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- **Change of the frame by a unitary loop.** If `Θ` is a unitary frame near an orbit, with the
family `Ψ`, and `g_t` is a `C⁴` loop of unitary automorphisms of `F`, then `Θ_t(y) ∘ g_t` is a
unitary frame near the orbit, with the family `Ψ_t ∘ g_t`. -/
theorem comp_unitary_loop [FiniteDimensional ℂ F] (h : IsUnitaryOrbitFrame ω J G x Θ Ψ)
    {g : ℝ → F ≃ₗᵢ[ℂ] F} (hg : ∀ v, ContDiff ℝ 4 fun t ↦ g t v) (hgp : Periodic g 1) :
    ω.IsUnitaryOrbitFrame J G x
      (fun t y ↦ Θ t y ∘L (g t : F →L[ℂ] F).restrictScalars ℝ)
      (fun t ↦ Ψ t ∘L (g t : F →L[ℂ] F).restrictScalars ℝ) where
  contMDiffAt v t := by
    have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
    exact contMDiffAt_totalSpaceMk_comp_of_linear (b := fun p : ℝ × M ↦ p.2)
      (fun w p ↦ Θ p.1 p.2 w) (fun p ↦ ⟨Θ p.1 p.2, fun _ ↦ rfl⟩) (fun w ↦ h.contMDiffAt w t)
      ((((hg v).of_le (by norm_num)).contMDiff.comp contMDiff_fst).contMDiffAt) contMDiffAt_id
  apply_flow t v := h.apply_flow t (g t v)
  apply_I_smul t v := (h.apply_I_smul t (g t v)).trans (congrArg _ (map_smul (g t) _ v).symm)
  mfderiv_add_one t v := by simpa [hgp t] using h.mfderiv_add_one t (g t v)
  contDiff := by
    have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
    exact h.contDiff.clm_comp (contDiff_clm_apply_iff.2 hg)
  isInvertible t := (h.isInvertible t).comp
    ⟨(g t).toContinuousLinearEquiv.restrictScalars ℝ, rfl⟩
  eval₂_apply t v w := (h.eval₂_apply t (g t v) (g t w)).trans
    (congrArg Complex.im ((g t).inner_map_map v w))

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

omit hx hfix in
/-- **The coefficient of an orbit as a loop.** Let `ω` be a nondegenerate two-form, not necessarily
closed. For a unitary frame near a one-periodic orbit `γ` of a periodic Hamiltonian `G` with `C¹`
Hamiltonian vector field, with the family `Ψ`, the coefficient `S_t = -Ψ_t⁻¹ Ψ'_t` of the orbit is
a loop `S` on the circle which is infinitesimally symplectic for `Im ⟪·, ·⟫`. The orbit need be
neither contractible nor nondegenerate; when it is nondegenerate, the return map of `S` has no
eigenvalue `1` (`not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff`). -/
theorem exists_loop_trivializedCoeff (hω : ω.IsNondegenerate)
    {γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1}
    (h : IsUnitaryOrbitFrame ω J G (γ.val 0) Θ Ψ) :
    ∃ S : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      (fun t : ℝ ↦ S t) = trivializedCoeff Ψ (fun _ ↦ 0) ∧
      ∀ θ v w, (inner ℂ (S θ v) w).im + (inner ℂ v (S θ w)).im = 0 := by
  -- `Ψ_0` identifies `F` with the finite-dimensional space `E`, so `F` is complete.
  obtain ⟨e, -⟩ := h.isInvertible 0
  have : FiniteDimensional ℝ F := e.symm.toLinearEquiv.finiteDimensional
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hγ := (mem_periodicSolutions.1 γ.property).1
  have hfix : IsFixedPt
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 (0 + 1)) (γ.val 0) :=
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 (0 + 1)).trans
      ((mem_periodicSolutions.1 γ.property).2 0)
  have hper := h.periodic_trivializedCoeff hX hG
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 (0 + 1)) hfix
  refine ⟨⟨hper.lift, h.contDiff_trivializedCoeff.continuous.quotient_liftOn' _⟩,
    funext fun t ↦ hper.lift_coe t, fun θ v w ↦ ?_⟩
  induction θ using QuotientAddGroup.induction_on with
  | H t => exact h.im_inner_trivializedCoeff_add_eq_zero hω t v w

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

omit hX hG hx hfix [T2Space M] [BoundarylessManifold I M] in
/-- **Nondegeneracy in a unitary frame.** If `x` is a nondegenerate fixed point of the time-one map
of the flow, the return map of the coefficient `S_t = -Ψ_t⁻¹ Ψ'_t` of its orbit in a unitary frame
does not have the eigenvalue `1`: the frame `Ψ_0` conjugates it to the differential of the time-one
map. -/
theorem not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff [CompleteSpace F]
    (h : IsUnitaryOrbitFrame ω J G x Θ Ψ)
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 1) x) :
    ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  obtain ⟨e, he⟩ := h.isInvertible 0
  refine (hasEigenvalue_iff_of_intertwine (e := e.toLinearEquiv) (fun v ↦ ?_) 1).not.2
    ((isNondegenerateFixedPt_iff_not_hasEigenvalue_one hnd.isFixedPt hnd.mdifferentiableAt).1 hnd)
  -- The frame closes up over the period, and `Ψ_1` carries the propagator to `Ψ_0`.
  have h₁ := h.mfderiv_add_one 0 (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) 1 v)
  rw [zero_add, h.apply_dysonSeriesLeft, mfderiv_timeDependentFlowOf_self, ← he] at h₁
  exact h₁.symm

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
