/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.PropagatorIndex
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Topology.FiberBundle.Separation

/-!
# Unitary frames near the orbits on the ends of a surface

Let `x` be a contractible one-periodic orbit of a Hamiltonian `H_q` on a closed manifold, on the end
`q` of a surface with cylindrical ends. All ends are read as positive ends, for the end Hamiltonians
`H'_q(t) = ±H_q(±t)` (`TauCeti.Floer.positiveEndHamiltonian`). Their flow is that of `H_q` with the
time `±t` (`TauCeti.Floer.timeDependentFlowOf_positiveEndHamiltonian`), so at an output end the
trajectory through `x(0)` is the reversed orbit `t ↦ x(-t)`.

This file translates the end data between the two readings. A unitary frame `Θ` near the trajectory
of `H'_q` (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), with the family `Ψ`, gives along the loop
of `x` the frame `ρ_t = Θ_{±t}(x(t)) = dφ_{0,t}(x(0)) ∘ Ψ_{±t}`, for the flow `φ` of `H_q`. At an
output end this frame carries the propagator of the coefficient `S_t = -Ψ_t⁻¹ Ψ'_t` of the orbit to
the linearized flow of `H_q`, run backwards from the time `1`. In particular the return map of `S`
has no eigenvalue `1` when `x` is nondegenerate for `H_q`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`:

* `periodic_trivializedCoeff_of_positiveEnd`: the coefficient of the orbit is one-periodic.
* `apply_orbitLoop_of_positiveEnd`: the frame along the loop of the orbit.
* `apply_eq_mfderiv_of_tendsto`: the limit along the end of a frame which far out is `Θ_t(u)`.
* `apply_symm_dysonSeriesLeft_eq_orbitLinearizedFlow`: the propagator at an output end.
* `not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff_of_positiveEnd`: if the orbit is nondegenerate
  for `H_q`, the return map of its coefficient has no eigenvalue `1`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Function Set Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.Manifold
open scoped Topology Manifold

namespace TauCeti

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {q : Puncture}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)))
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
    (⟨p.2, σ.hamiltonianVectorField (Floer.positiveEndHamiltonian H q p.1) p.2⟩ :
      TangentBundle I M)))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

include hX hX'

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}

namespace SmoothTwoForm.IsUnitaryOrbitFrame

open Floer

/-- In a unitary frame near a one-periodic orbit of `H_q`, for the end Hamiltonian of the positive
end, the coefficient of the orbit is one-periodic. -/
theorem periodic_trivializedCoeff_of_positiveEnd
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ)
    (hH : Periodic (H q) 1) : Periodic (trivializedCoeff Ψ fun _ ↦ 0) 1 :=
  hΘ.periodic_trivializedCoeff hX' (periodic_positiveEndHamiltonian hH)
    (mem_timeDependentFlowDomain_positiveEndHamiltonian hX' _)
    (isFixedPt_timeDependentFlowOf_positiveEndHamiltonian hX hX')

/-- **The frame along the loop of an orbit on a positive end.** At the point `x(t)` a unitary frame
`Θ` near a one-periodic orbit `x` of `H_q`, for the end Hamiltonian of the positive end, is
`dφ_{0,t}(x(0)) ∘ Ψ_{±t}` at the angle `±t`, for the flow `φ` of `H_q`. -/
theorem apply_orbitLoop_of_positiveEnd
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ) (t : 𝕀) (v : F) :
    (Θ (q.endSign * t) (orbitLoop x t) v : E) =
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 t) (x.val 0)
        (Ψ (q.endSign * t) v) := by
  have h := hΘ.apply_flow (q.endSign * t) v
  rw [timeDependentFlowOf_positiveEndHamiltonian_apply hX hX', endSign_mul_endSign_mul,
    ← orbitLoop_apply] at h
  rwa [timeDependentFlowOf_positiveEndHamiltonian hX hX'
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX),
    endSign_mul_endSign_mul] at h

/-- If a family of vectors `ξ` along the end `q`, equal to `Θ_t(u) v` far out on the end for a
unitary frame `Θ` near the orbit `x`, converges at the angle `±t` to a vector `w` at the point
`x(t)`, then `w = dφ_{0,t}(x(0)) (Ψ_{±t} v)` for the flow `φ` of `H_q`. -/
theorem apply_eq_mfderiv_of_tendsto
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ) {T₀ : ℝ}
    {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)} (t : 𝕀) {v : F}
    (hξ : ∀ z : ℝ × ℝ, T₀ ≤ z.1 → ξ z = Θ z.2 (u z) v) {w : TangentSpace I (orbitLoop x t)}
    (hlim : Tendsto (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 (q.endSign * t))
      (𝓝 ⟨orbitLoop x t, w⟩)) :
    (w : E) = mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 t)
      (x.val 0) (Ψ (q.endSign * t) v) := by
  have hT : T2Space (TangentBundle I M) :=
    inferInstanceAs (T2Space (TotalSpace E (TangentSpace I : M → Type _)))
  have hx : timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 (q.endSign * t)
        (x.val 0) = orbitLoop x t := by
    rw [timeDependentFlowOf_positiveEndHamiltonian_apply hX hX', endSign_mul_endSign_mul,
      orbitLoop_apply]
  have hu : Tendsto u (atTop ×ˢ 𝓝 (q.endSign * (t : ℝ))) (𝓝 (orbitLoop x t)) :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hlim
  -- By continuity of the frame, the limit is the value of the frame on the orbit.
  have hlim' := (hx ▸ hΘ.contMDiffAt v (q.endSign * t)).continuousAt.tendsto.comp
    ((tendsto_snd (f := (atTop : Filter ℝ))).prodMk_nhds hu)
  have h := tendsto_nhds_unique (hlim.congr' ?_) hlim'
  · rw [TotalSpace.mk.injEq] at h
    exact (eq_of_heq h.2).trans (hΘ.apply_orbitLoop_of_positiveEnd hX hX' t v)
  · filter_upwards [(eventually_ge_atTop T₀).prod_inl _] with z hz
    exact congrArg (TotalSpace.mk' E (u z)) (hξ z hz)

/-- At an output the frame along the loop of the orbit carries the propagator of the coefficient of
the orbit to the linearized flow, run backwards from the time `1`. -/
theorem apply_symm_dysonSeriesLeft_eq_orbitLinearizedFlow [FiniteDimensional ℂ F]
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ)
    (hH : Periodic (H q) 1)
    {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x t)} (hρ : ∀ (t : 𝕀) v, (ρ t v : E) =
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 t) (x.val 0)
        (Ψ (-t) v)) (t : 𝕀) {v : F} {w : TangentSpace I (orbitLoop x 0)}
    (hw : ρ 1 v = orbitLinearizedFlow hX x 1 w) :
    ρ (unitInterval.symm t) (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v) =
      orbitLinearizedFlow hX x (unitInterval.symm t) w := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hcX : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H q t)) :=
    isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX
  -- The linearized flow is injective, so `w = Ψ_{-1} v`.
  have hv : Ψ (-1) v = w := by
    have h := (hρ 1 v).symm.trans (hw.trans (orbitLinearizedFlow_apply hX x 1 w))
    rw [Set.Icc.coe_one] at h
    exact injective_mfderiv_timeDependentFlowOf hX (s := 0) (t := 1) (x := x.val 0)
      (mem_timeDependentFlowDomain.2 (hcX.mem_flowDomain _ _)) h
  have h := hρ (unitInterval.symm t) (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v)
  rw [unitInterval.coe_symm_eq, neg_sub, hΘ.apply_sub_one_dysonSeriesLeft hX'
    (periodic_positiveEndHamiltonian hH)
    (mem_timeDependentFlowDomain_positiveEndHamiltonian hX' _)
    (isFixedPt_timeDependentFlowOf_positiveEndHamiltonian hX hX'), hv] at h
  exact h.trans (orbitLinearizedFlow_apply hX x (unitInterval.symm t) w).symm

/-- **Nondegeneracy of the coefficient on a positive end.** For a unitary frame near a one-periodic
orbit of `H_q`, nondegenerate as a fixed point of the time-one map of `H_q`, and for the end
Hamiltonian of the positive end, the return map of the coefficient of the orbit has no
eigenvalue `1`. -/
theorem not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff_of_positiveEnd [FiniteDimensional ℂ F]
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ)
    (hH : Periodic (H q) 1) (hx : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (x.val 0)) :
    ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rw [positiveEndHamiltonian_of_endSign_eq_one H h] at hΘ
    exact hΘ.not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff hx
  -- At an output, read the coefficient in the frame `dφ_{0,t}(x(0)) ∘ Ψ_{-t}` along the loop.
  choose e he using hΘ.isInvertible
  let ρ (t : 𝕀) : F ≃L[ℝ] TangentSpace I (orbitLoop x t) :=
    (e (-t) : F ≃L[ℝ] TangentSpace I (orbitLoop x 0)).trans (orbitLinearizedFlow hX x t)
  have hρ (t : 𝕀) (v : F) : (ρ t v : E) = mfderiv I I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 t) (x.val 0) (Ψ (-t) v) :=
    (orbitLinearizedFlow_apply hX x t _).trans
      (congrArg _ (DFunLike.congr_fun (he (-t)) v))
  refine not_hasEigenvalue_dysonSeriesLeft_of_forall_apply_symm_eq (ρ := ρ)
    (Φ := orbitLinearizedFlow hX x) (fun v ↦ ?_)
    (fun t v w hw ↦ hΘ.apply_symm_dysonSeriesLeft_eq_orbitLinearizedFlow hX hX' hH hρ t hw)
    (orbitLinearizedFlow_zero hX x) ((isNondegenerateFixedPt_iff_orbitLinearizedFlow hX x).1 hx)
  -- The frame closes up, because the unitary frame is one-periodic along the trajectory.
  have hflow (t : ℝ) (w : E) : (mfderiv I I (timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 t) (x.val 0) w : E) =
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 (-t))
        (x.val 0) w := by
    rw [timeDependentFlowOf_positiveEndHamiltonian hX hX'
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX), h, neg_one_mul]
  have h₁ := (hflow _ _).symm.trans ((hΘ.mfderiv_add_one (-1) v).trans (hflow _ _))
  rw [neg_add_cancel, neg_neg, neg_zero] at h₁
  refine (hρ 0 v).trans (Eq.trans ?_ (hρ 1 v).symm)
  rw [Set.Icc.coe_zero, Set.Icc.coe_one, neg_zero]
  exact h₁

end SmoothTwoForm.IsUnitaryOrbitFrame

end TauCeti
