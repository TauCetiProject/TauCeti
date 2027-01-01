/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.LocalEstimate
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Complex.ImInner.Propagator
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.AsymptoticLoop
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Frame
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p

/-!
# The linearized Floer operator along a PSS plane in a manifold is Fredholm

Let `M` be a manifold with a nondegenerate two-form `σ`, and let `p` be a PSS plane with end sign
`ε = ±1`. Let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on `ℂ`, for a perturbation `K`
equal to `H(t) dt` far out on the end and almost complex structures `J` which there depend only on
the angle, and suppose that `u` converges along the end to a one-periodic orbit `x` of `H`. Read in
a complex frame of `u^* TM` over the whole plane which far out on the end is a unitary frame near
`x` (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), the linearized Floer operator `D_u`
(`TauCeti.SmoothTwoForm.floerLinearization`) is an operator on conformal jets for the cylindrical
weight of the plane. This file proves that its coefficient field is essentially bounded and that,
when `x` is nondegenerate, `D_u : W^{1,2} → L²` is Fredholm of index `n + ε CZ(P)`. Here `P` is the
propagator on `[0, 1]` of `ζ' = S(t) ζ`, for the coefficient `S` of the linearized flow along `x` in
the unitary frame.

The manifold need not be compact, `σ` need not be closed, and neither caps of the orbit nor the
first Chern class enter. For a closed symplectic manifold the index is expressed through the
grading of capped orbits in `TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.Linearization`.

**Proof.** In the end lift `φ(s, t) = exp (2π ε (s + i t))` the operator `D_u` approaches
`∂_s + i (∂_t - S(t))`
(`TauCeti.Floer.PSSPlane.tendstoUniformlyOn_floerFrameCoeff_cylindricalEndLift`), and its
zeroth-order coefficient is continuous on the plane, so the coefficient field is bounded. The index
theorem for Cauchy–Riemann operators on the plane with a nondegenerate asymptotic loop then applies.

**The exponent.** The nonlinear theory takes place in `W^{1,q}` with `q > 2`. In the frame `D_u` is
a Cauchy–Riemann operator for the constant complex structure `i`, so for every `2 ≤ q < ∞` it is
Fredholm from `W^{1,q}` to `L^q`, for the norms of the cylindrical metric, with the same index, and
it is onto there if and only if it is onto on `W^{1,2}`.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `memLp_top_floerFrameConformalJetCoeff`: the coefficient field on conformal jets of the linearized
  Floer operator is essentially bounded.
* `isFredholm_jetOperator_floerFrameConformalJetCoeff`: the linearized Floer operator is Fredholm.
* `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul`:
  its index is `n + ε CZ(P)`.
* `isCauchyRiemannField_floerFrameConformalJetCoeff`: its coefficient field is a Cauchy–Riemann
  field.
* `isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_H1`: the operator on
  `W^{1,q}` is Fredholm of the index on `W^{1,2}`, for `2 ≤ q < ∞`.
* `isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul`:
  the operator on `W^{1,q}` is Fredholm of index `n + ε CZ(P)`, for `2 ≤ q < ∞`.
* `surjective_jetOperator_W1p_floerFrameConformalJetCoeff_iff`: it is onto on `W^{1,q}` if and only
  if it is on `W^{1,2}`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  linearized operators along the planes of the PSS maps.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm index of surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold
open TauCeti.Complex (realChart)
open scoped Topology Manifold ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti.Floer.PSSPlane

open SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {x : ℝ → M}
  {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
  (p : PSSPlane) (hσ : σ.IsNondegenerate)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
  (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
  (hKH : ∀ w y, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w y = H (p.endCoord w).im y • p.endAngularForm w)
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
  (hJₑ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        (Jₑ q.1 q.2).toLinearMap.toContinuousLinearMap))
  (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
  (hK : ∀ v : ℂ, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
    (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
  (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
  (hx : x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
  (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u (realChart p.cylindricalEndLift (p.endSign * z.1, z.2)), curveVelocity I
        (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) (p.endSign * z.1)⟩ :
          TangentBundle I M)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, 0⟩))
  (hχs : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M))
  (hχJ : ∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v))
  (hΘ : σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) H (x 0) Θ Ψ)
  (hχe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ v,
    χ (realChart p.cylindricalEndLift ζ) v = Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v)

include hσ htor hH hHs hKH hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe

/-- The zeroth-order coefficient of the linearized operator, read in the end lift, converges to the
coefficient of the limit orbit in the unitary frame near it. -/
private theorem tendstoUniformlyOn_floerFrameCoeff_of_mem_periodicSolutions :
    TendstoUniformlyOn (fun s t : ℝ ↦
      (Complex.I * conj (deriv p.cylindricalEndLift ((p.endSign * s : ℝ) + t * Complex.I))) •
        σ.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
          (realChart p.cylindricalEndLift (p.endSign * s, t)))
      (trivializedCoeff Ψ fun _ ↦ 0) atTop (Icc 0 1) := by
  have hX := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hHs.of_le (by norm_num))
  have hγ := (mem_periodicSolutions.1 hx).1
  refine p.tendstoUniformlyOn_floerFrameCoeff_cylindricalEndLift hσ cov htor hKH hH hHs hJe hJₑ hJ
    hK hfl hχs hχJ hχe hΘ (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0) fun t ht ↦ ?_
  rw [timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ]
  exact hus t ht

/-- The zeroth-order term on conformal jets of the linearized operator is essentially bounded. -/
private theorem memLp_top_inv_sqrt_cylindricalWeight_smul_floerFrameCoeff :
    MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
      σ.floerFrameCoeff cov (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) z) ∞ (volume.restrict univ) :=
  p.memLp_inv_sqrt_cylindricalWeight_smul_of_tendstoUniformlyOn
    (hσ.continuous_floerFrameCoeff cov hJ hK (fun _ ↦ ContinuousLinearMap.isInvertible_equiv) hχs)
    (p.tendstoUniformlyOn_floerFrameCoeff_of_mem_periodicSolutions hσ cov htor hH hHs hKH hJe hJₑ
      hJ hK hfl hx hus hχs hχJ hΘ hχe)

/-- **The coefficient field of the linearized Floer operator along a PSS plane is bounded.** Let `u`
be a solution of the Floer equation on a PSS plane, for data which are cylindrical far out on the
end, which converges along the end to a one-periodic orbit `x`, as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul`.
Let `χ` be a `C¹` complex frame along `u` over the whole plane which far out on the end is a
unitary frame near the orbit. Then the coefficient field on conformal jets of the linearized Floer
operator along `u` for a torsion-free connection, read in the frame `χ`, is essentially bounded for
the cylindrical weight of the plane. The orbit need not be nondegenerate. -/
theorem memLp_top_floerFrameConformalJetCoeff :
    MemLp (σ.floerFrameConformalJetCoeff cov cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
      fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) ∞ (volume.restrict univ) := by
  rw [funext (σ.floerFrameConformalJetCoeff_def cov _ _ _ _ _ _)]
  exact memLp_top_firstOrderJetCoeff (memLp_top_const _)
    (p.memLp_top_inv_sqrt_cylindricalWeight_smul_floerFrameCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ
      hK hfl hx hus hχs hχJ hΘ hχe)

/-- **The linearized Floer operator along a PSS plane is a Cauchy–Riemann operator.** In the
situation of `memLp_top_floerFrameConformalJetCoeff`, the coefficient field on conformal jets of the
linearized Floer operator along `u`, read in the complex frame `χ`, is a Cauchy–Riemann field for
the cylindrical weight of the plane and the constant complex structure `i` of `F`. -/
theorem isCauchyRiemannField_floerFrameConformalJetCoeff :
    IsCauchyRiemannField univ cylindricalWeight
      (fun _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (σ.floerFrameConformalJetCoeff cov cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) :=
  isCauchyRiemannField_const
    (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self
    (p.memLp_top_floerFrameConformalJetCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl hx hus hχs hχJ
      hΘ hχe)
    (.of_forall fun z b d ↦ by simp [floerFrameConformalJetCoeff_apply])

variable (hnd : IsNondegenerateFixedPt I
  (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))
include hnd

/-- **The index of the linearized Floer operator along a PSS plane, in a frame.** Let `M` be a
manifold with a nondegenerate two-form `σ`, let `p` be the PSS plane with end sign `ε = ±1` and end
lift `φ`, and let `x` be a one-periodic orbit of a `C³` one-periodic Hamiltonian `H`, nondegenerate
as a fixed point of the time-one map. Let `u : ℂ → M` solve the Floer equation
`(du - X_K)^{0,1} = 0`, where beyond the height `T₀` on the end `K = H(t) dt` and the almost complex
structure is `J = J_e(t)`, and suppose that near the graph of `u` the `J` are `C¹` and `K` is `C²`.
Suppose that `∂_s (u ∘ φ)` at `(ε s, t)` tends to `0` over `x(t)` as `s → ∞`, in the tangent bundle
and locally uniformly in `t`. Let `χ` be a `C¹` complex frame along `u` over the whole plane which
beyond `T₀` is `Θ_t(u)`, for a unitary frame `Θ` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`) with the family `Ψ`.

Then the linearized operator `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` in the frame `χ`, for the cylindrical
metric of the plane and any torsion-free connection, is Fredholm of index `n + ε CZ(P)`. Here `n` is
the complex dimension of `F` and `P` is the propagator on `[0, 1]` of `ζ' = S(t) ζ`, for the
coefficient `S_t = -Ψ_t⁻¹ Ψ'_t` of the orbit, given as a path between unspecified endpoints. -/
theorem isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul
    {A B : F →L[ℝ] F} (P : Path A B)
    (hPω : ∀ t v w, imInnerSymplecticForm F (P t v) (P t w) = imInnerSymplecticForm F v w)
    (hP : ∀ t : unitInterval, P t = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t) :
    let D := (jetOperator 2 (volume.restrict univ)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F univ cylindricalWeight).subtypeL
    D.IsFredholm ∧ (D.index : ℝ) = Module.finrank ℂ F +
      p.endSign * (imInnerSymplecticForm F).conleyZehnderIndex P hPω := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hX := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hHs.of_le (by norm_num))
  have hγ := mem_periodicSolutions.1 hx
  have hS : Periodic (trivializedCoeff Ψ fun _ ↦ 0) 1 :=
    hΘ.periodic_trivializedCoeff hX hH
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ.1 0 _)
      ((timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ.1 0 _).trans
        (hγ.2 0))
  -- The propagator starts at the identity.
  have hA : 1 = A := by simpa using (hP 0).symm
  subst hA
  rw [funext (σ.floerFrameConformalJetCoeff_def cov _ _ _ _ _ _)]
  exact isFredholm_jetOperator_comp_subtypeL_and_index_eq_finrank_add_endSign_mul_conleyZehnderIndex
    p (p.memLp_top_inv_sqrt_cylindricalWeight_smul_floerFrameCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ
      hK hfl hx hus hχs hχJ hΘ hχe)
    hΘ.contDiff_trivializedCoeff.continuous hS (hΘ.im_inner_trivializedCoeff_add_eq_zero hσ)
    (hΘ.not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff hnd)
    (p.tendstoUniformlyOn_floerFrameCoeff_of_mem_periodicSolutions hσ cov htor hH hHs hKH hJe hJₑ
      hJ hK hfl hx hus hχs hχJ hΘ hχe) P hPω hP

/-- **The linearized Floer operator along a PSS plane is Fredholm.** Let `u` be a solution of the
Floer equation on a PSS plane, for data which are cylindrical far out on the end, which converges
along the end to a nondegenerate one-periodic orbit `x`, and let `χ` be a `C¹` complex frame along
`u` which far out on the end is a unitary frame near the orbit, as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul`,
which also computes the index. Then the linearized operator `W^{1,2}(ℂ, F) → L²(ℂ, F)` along `u`
in the frame `χ`, for the cylindrical metric of the plane and any torsion-free connection, is
Fredholm. -/
theorem isFredholm_jetOperator_floerFrameConformalJetCoeff :
    ((jetOperator 2 (volume.restrict univ)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F univ cylindricalWeight).subtypeL).IsFredholm := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hSc := hΘ.contDiff_trivializedCoeff.continuous
  exact (p.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul
    hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hnd (propagatorPath hSc)
    (imInnerSymplecticForm_propagatorPath_apply hSc (hΘ.im_inner_trivializedCoeff_add_eq_zero hσ))
    (propagatorPath_apply hSc)).1

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞)
include hq hqt

/-- **The Fredholm index of a PSS plane does not depend on the exponent.** In the situation of
`isFredholm_jetOperator_floerFrameConformalJetCoeff`, for every `2 ≤ q < ∞` the linearized operator
`W^{1,q}(ℂ, F) → L^q(ℂ, F)` along `u` in the frame `χ`, for the norms of the cylindrical metric of
the plane, is Fredholm, with the index of the operator `W^{1,2}(ℂ, F) → L²(ℂ, F)`. -/
theorem isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_H1 :
    let D₂ := (jetOperator 2 (volume.restrict univ)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F univ cylindricalWeight).subtypeL
    let D := (jetOperator q (areaMeasure univ cylindricalWeight)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (W1p F univ cylindricalWeight q).subtypeL
    D.IsFredholm ∧ D.index = D₂.index :=
  (p.isCauchyRiemannField_floerFrameConformalJetCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl hx
    hus hχs hχJ hΘ hχe).isFredholm_and_index_eq_of_H1 hasBoundedGeometry_cylindricalWeight
      isHeight_cylindricalHeight hq hqt
      (p.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl
        hx hus hχs hχJ hΘ hχe hnd)

/-- **The index of the linearized Floer operator along a PSS plane on `W^{1,q}`, in a frame.** Let
the data, the solution `u` of the Floer equation, its nondegenerate asymptotic orbit `x`, the frame
`χ` and the propagator `P` be as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul`. Then for
every `2 ≤ q < ∞` the linearized operator `D_u : W^{1,q}(ℂ, F) → L^q(ℂ, F)` in the frame `χ`, for
the norms of the cylindrical metric of the plane, is Fredholm of index `n + ε CZ(P)`, independently
of `q`. -/
theorem isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul
    {A B : F →L[ℝ] F} (P : Path A B)
    (hPω : ∀ t v w, imInnerSymplecticForm F (P t v) (P t w) = imInnerSymplecticForm F v w)
    (hP : ∀ t : unitInterval, P t = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t) :
    let D := (jetOperator q (areaMeasure univ cylindricalWeight)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (W1p F univ cylindricalWeight q).subtypeL
    D.IsFredholm ∧ (D.index : ℝ) = Module.finrank ℂ F +
      p.endSign * (imInnerSymplecticForm F).conleyZehnderIndex P hPω := by
  obtain ⟨hF, hind⟩ := p.isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_H1
    hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hnd hq hqt
  refine ⟨hF, ?_⟩
  rw [hind]
  exact (p.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul
    hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hnd P hPω hP).2

/-- **Regularity of a PSS plane does not depend on the exponent.** In the situation of
`isFredholm_jetOperator_floerFrameConformalJetCoeff`, for every `2 ≤ q < ∞` the linearized operator
`W^{1,q}(ℂ, F) → L^q(ℂ, F)` along `u` in the frame `χ` is onto if and only if the operator
`W^{1,2}(ℂ, F) → L²(ℂ, F)` is. -/
theorem surjective_jetOperator_W1p_floerFrameConformalJetCoeff_iff :
    Surjective ((jetOperator q (areaMeasure univ cylindricalWeight)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (W1p F univ cylindricalWeight q).subtypeL) ↔
    Surjective ((jetOperator 2 (volume.restrict univ)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F univ cylindricalWeight).subtypeL) :=
  (p.isCauchyRiemannField_floerFrameConformalJetCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl hx
    hus hχs hχJ hΘ hχe).surjective_iff_of_H1 hasBoundedGeometry_cylindricalWeight
      isHeight_cylindricalHeight hq hqt
      (p.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl
        hx hus hχs hχJ hΘ hχe hnd)

end TauCeti.Floer.PSSPlane
