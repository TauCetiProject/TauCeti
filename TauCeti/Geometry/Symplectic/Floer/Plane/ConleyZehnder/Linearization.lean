/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.FrameIndex
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.AsymptoticLoop
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Frame
import TauCeti.Geometry.Symplectic.Floer.Plane.UnitaryFrame

/-!
# The index of the linearized Floer operator along a PSS plane in a symplectic manifold

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`, and let `p` be a PSS plane with end
sign `ε = ±1`: the positive plane carries its end at `+∞`, the negative one at `-∞`. Let `u` solve
the Floer equation `(du - X_K)^{0,1} = 0` on `ℂ`, for a perturbation `K` equal to `H(t) dt` far out
on the end and almost complex structures `J` which there depend only on the angle, and suppose that
`u` converges along the end to a contractible nondegenerate one-periodic orbit `x` of `H`. This file
proves that the linearized Floer operator `D_u` (`TauCeti.SmoothTwoForm.floerLinearization`), read
in a unitary frame of `u^* TM` over the whole plane which far out on the end is a unitary frame near
`x`, is a Fredholm operator `W^{1,2} → L²` for the cylindrical metric of the plane, of index

`n + ε (μ(x, κ) + 2 c₁(κ_u - κ))`

for every cap class `κ` of `x`, where `μ` is the grading by the Conley–Zehnder index
(`TauCeti.Floer.CappedOrbit.grading`) and `κ_u` is the cap class of `x` swept by the plane itself
(`TauCeti.Floer.PSSPlane.orbitCapClass`):
`TauCeti.Floer.PSSPlane.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`.
For `κ = κ_u` this is `n + ε μ(x, κ_u)`. It is the virtual dimension of the moduli space of planes
which define the PSS maps between the quantum and the Floer homology of `M`.

**Proof.** In the end lift `φ(s, t) = exp (2π ε (s + i t))` the operator `D_u` approaches
`∂_s + i (∂_t - S(t))`, where `S` is the coefficient of the linearized flow along `x` in the unitary
frame (`TauCeti.Floer.PSSPlane.tendstoUniformlyOn_floerFrameCoeff_cylindricalEndLift`). The index
theorem for Cauchy–Riemann operators on the plane then gives the index `n + ε CZ(Ψ)`, for the
propagator `Ψ` of `ζ' = S(t) ζ`. This propagator is the linearized flow along `x` read in the limit
`ρ` of the frame along the end. As the frame is defined over the whole plane, the Conley–Zehnder
index read in `ρ` is the one at the cap `κ_u`
(`TauCeti.Floer.PSSPlane.conleyZehnderIndex_capClass`), that is, the grading of `(x, κ_u)`. The
recapping formula `μ(x, κ_u) = μ(x, κ) + 2 c₁(κ_u - κ)` passes to an arbitrary cap class.

## Main results

* `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
  `TauCeti.Floer.PSSPlane`: the linearized Floer operator along a PSS plane in a closed symplectic
  manifold, read in a frame as the operator on conformal jets of the coefficient field
  `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`, is Fredholm, with the index above.
* `exists_unitary_frame_isFredholm_and_index_eq`: the same statement with no frame among the
  hypotheses. Every `C⁴` solution has a unitary frame over the whole plane in which its linearized
  operator is Fredholm with this index.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps and the dimension of their moduli spaces.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm index of surfaces with cylindrical ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1, Appendix C and Section 12.1.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory CategoryTheory
  AlgebraicTopology TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold HomotopyGroup
open TauCeti.Complex (realChart realChart_mk)
open scoped Topology Manifold ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti.Floer.PSSPlane

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The index theorem on the plane for a continuous coefficient field, with the propagator `P` of
the asymptotic loop `S` given as a path between unspecified endpoints. -/
private theorem isFredholm_and_index_eq_of_path (p : PSSPlane) {C : ℝ × ℝ → F →L[ℝ] F}
    {S : ℝ → F →L[ℝ] F} (hC : Continuous C) (hSc : Continuous S) (hSp : Periodic S 1)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (Complex.I * conj (deriv p.cylindricalEndLift ((p.endSign * s : ℝ) + t * Complex.I))) •
        C (realChart p.cylindricalEndLift (p.endSign * s, t))) S atTop (Icc 0 1))
    {A B : F →L[ℝ] F} (P : Path A B)
    (hPω : ∀ t v w, imInnerSymplecticForm F (P t v) (P t w) = imInnerSymplecticForm F v w)
    (hP : ∀ t : 𝕀, P t = dysonSeriesLeft S t) :
    let D := (jetOperator 2 (volume.restrict univ) fun z ↦ firstOrderJetCoeff
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
      ((√(cylindricalWeight z))⁻¹ • C z)).comp (H1 F univ cylindricalWeight).subtypeL
    D.IsFredholm ∧ (D.index : ℝ) = Module.finrank ℂ F +
      p.endSign * (imInnerSymplecticForm F).conleyZehnderIndex P hPω := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hP₀ : 1 = A := by simpa using (hP 0).symm
  subst hP₀
  have hCm := p.memLp_inv_sqrt_cylindricalWeight_smul_of_tendstoUniformlyOn hC hend
  exact isFredholm_jetOperator_comp_subtypeL_and_index_eq_finrank_add_endSign_mul_conleyZehnderIndex
    p hCm hSc hSp hSω hnd hend P hPω hP

/-! ### The asymptotic frame of an orbit -/

section Orbit

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun q : ℝ × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)))

omit [FiniteDimensional ℂ F] in
/-- A frame along a plane which far out on the end is a unitary frame near an orbit converges to
the frame along the loop of the orbit. -/
private theorem tendsto_endLoopMap_frame (p : PSSPlane)
    (hΘ : σ.IsUnitaryOrbitFrame J H (x.val 0) Θ Ψ) {T₀ : ℝ} {u : ℝ × ℝ → M}
    (hux : ∀ t : 𝕀, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.val t)))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ v,
      χ (realChart p.cylindricalEndLift ζ) v = Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v)
    {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x t)}
    (hρΨ : ∀ (t : 𝕀) v, ρ t v = orbitLinearizedFlow hX x t (Ψ t v)) (t : 𝕀) (v : F) :
    Tendsto (p.endLoopMap fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ⟨orbitLoop x t, ρ t v⟩) := by
  have hflow := timeDependentFlowOf_contractiblePeriodicSolutions_apply hX x 0 t
  have h := (hΘ.contMDiffAt v t).continuousAt.tendsto.comp
    ((tendsto_snd (f := (atTop : Filter ℝ))).prodMk_nhds (hflow.symm ▸ hux t))
  refine (h.congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [(eventually_ge_atTop T₀).prod_inl _] with z hz
    have hζ := hχe (p.endSign * z.1, z.2) (by rwa [← mul_assoc, endSign_mul_endSign, one_mul]) v
    rw [realChart_mk] at hζ
    rw [endLoopMap_apply, comp_apply, p.endLoopMap_apply u]
    exact congrArg (TotalSpace.mk' E _) hζ.symm
  · refine TotalSpace.ext (hflow.trans (orbitLoop_apply x t).symm) (heq_of_eq ?_)
    exact (hΘ.apply_flow t v).trans
      ((hρΨ t v).trans (orbitLinearizedFlow_apply hX x t _)).symm

end Orbit

/-! ### The index formula -/

variable {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

/-- The linearized operator along a plane is Fredholm, with its index expressed through the index of
the linearized flow along the limit orbit read in the frame `ρ = dφ ∘ Ψ` along the orbit. -/
private theorem isFredholm_and_index_eq_frameConleyZehnderIndex (p : PSSPlane)
    (hω : σ.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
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
    (hx : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0))
    (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (realChart p.cylindricalEndLift (p.endSign * z.1, z.2)), curveVelocity I
          (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) (p.endSign * z.1)⟩ :
            TangentBundle I M)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x.val t, 0⟩))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχs : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M))
    (hχJ : ∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v))
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
    (hΘ : σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) H
      (x.val 0) Θ Ψ)
    (hχe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ v,
      χ (realChart p.cylindricalEndLift ζ) v = Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v)
    {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x t)}
    (hρ : IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop x) ρ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)))
    (hρΨ : ∀ (t : 𝕀) v, ρ t v = orbitLinearizedFlow hX x t (Ψ t v))
    (hΦσ : ∀ t v w, σ.eval₂ (orbitLoop x t) (orbitLinearizedFlow hX x t v)
      (orbitLinearizedFlow hX x t w) = σ.eval₂ (orbitLoop x 0) v w) :
    let D := (jetOperator 2 (volume.restrict univ)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F univ cylindricalWeight).subtypeL
    D.IsFredholm ∧ (D.index : ℝ) = Module.finrank ℂ F + p.endSign *
      frameConleyZehnderIndex (imInnerSymplecticForm F) hρ
        (continuous_orbitLinearizedFlow hX x) hΦσ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hdom (t : ℝ) : ((0, t), x.val 0) ∈
      timeDependentFlowDomain fun t ↦ σ.hamiltonianVectorField (H t) :=
    mem_timeDependentFlowDomain.2 <| IsCompleteVectorField.mem_flowDomain
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX) _ _
  have hflow := timeDependentFlowOf_contractiblePeriodicSolutions_apply hX x 0
  have hS : Periodic (trivializedCoeff Ψ fun _ ↦ 0) 1 :=
    hΘ.periodic_trivializedCoeff hX hH (hdom _) (by
      rw [IsFixedPt, hflow, zero_add]
      simpa using (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2 0)
  have hend := p.tendstoUniformlyOn_floerFrameCoeff_cylindricalEndLift hω cov htor hKH hH
    hHs hJe hJₑ hJ hK hfl hχs hχJ hχe hΘ hdom
    (fun t ht ↦ by rw [hflow]; exact hus t ht)
  have hind := p.isFredholm_and_index_eq_of_path
    (hω.continuous_floerFrameCoeff cov hJ hK (fun _ ↦ ContinuousLinearMap.isInvertible_equiv) hχs)
    hΘ.contDiff_trivializedCoeff.continuous hS (hΘ.im_inner_trivializedCoeff_add_eq_zero hω)
    (hΘ.not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff hx) hend (framePath _ _)
    (apply_framePath_apply hρ (continuous_orbitLinearizedFlow hX x) hΦσ)
    (hΘ.framePath_orbitLoop_eq_dysonSeriesLeft hX hρ.continuous hρΨ)
  dsimp only
  rw [frameConleyZehnderIndex_def, funext (σ.floerFrameConformalJetCoeff_def cov cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
    fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))]
  exact hind

/-- **The index of the linearized Floer operator along a PSS plane.** Let `(M, σ)` be a closed
symplectic manifold of dimension `2n`, let `p` be the PSS plane with end sign `ε = ±1` and end lift
`φ`, and let `H` be a smooth one-periodic Hamiltonian with a contractible nondegenerate one-periodic
orbit `x`. Let `u : ℂ → M` solve the Floer equation `(du - X_K)^{0,1} = 0`, where beyond the height
`T₀` on the end `K = H(t) dt` and the almost complex structure is `J = J_e(t)`. Suppose that
`u(φ(ε s, t))` converges to `x(t)` and `∂_s (u ∘ φ)` at `(ε s, t)` to `0` as `s → ∞`, locally
uniformly in `t`. Let `χ` be a `C¹` unitary frame along `u` over the whole plane which beyond `T₀`
is `Θ_t(u)`, for a unitary frame `Θ` near the orbit (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).

Then the linearized operator `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` in the frame `χ`, for the cylindrical
metric of the plane and any torsion-free connection, is Fredholm. For every cap class `κ` of `x` its
index is `n + ε (μ(x, κ) + 2 c₁(κ_u - κ))`, where `μ` is the Conley–Zehnder grading and `κ_u` the
cap class of `x` swept by the plane: it is `n + ε μ(x, κ_u)`. -/
theorem isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq (p : PSSPlane)
    (hσ : σ.IsSymplectic)
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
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
    (hx : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0))
    (hu : Continuous u)
    (hux : ∀ t : 𝕀, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.val t)))
    (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (realChart p.cylindricalEndLift (p.endSign * z.1, z.2)), curveVelocity I
          (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) (p.endSign * z.1)⟩ :
            TangentBundle I M)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x.val t, 0⟩))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ (imInnerSymplecticForm F) u χ)
    (hχs : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M))
    (hχJ : ∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v))
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
    (hΘ : σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) H
      (x.val 0) Θ Ψ)
    (hχe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ v,
      χ (realChart p.cylindricalEndLift ζ) v = Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v)
    (κ : OrbitCapClass ω c x) :
    let D := (jetOperator 2 (volume.restrict univ)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F univ cylindricalWeight).subtypeL
    let μ : ℤ := CappedOrbit.grading
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) hσ
      (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
      (fun t ↦ (hHs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
      hc ⟨x, κ⟩
    D.IsFredholm ∧ (D.index : ℝ) = Module.finrank ℂ F + p.endSign *
      (μ + 2 * PeriodGroup.chern _ _ (p.orbitCapClass ω c hu hux -ᵥ κ)) := by
  have hω := hσ.isNondegenerate
  have hX := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hHam (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H t) :=
    (hHs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)
  have hHX (t : ℝ) := hω.isHamiltonianVectorField_hamiltonianVectorField (H t)
  have hΦσ := eval₂_orbitLinearizedFlow hσ.isClosed hHX hHam (hX.of_le (by simp)) x
  obtain ⟨ρ, hρ, hρΨ⟩ := hΘ.exists_isSymplecticFrame_orbitLoop hX₁ hΦσ
  intro D μ
  obtain ⟨hF, hind⟩ := p.isFredholm_and_index_eq_frameConleyZehnderIndex hω cov htor hH
    (hHs.of_le (by simp)) hKH hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hρ hX₁ hρΨ hΦσ
  -- The index in the frame along the orbit is the grading of the cap class of the plane.
  have hcap := (CappedOrbit.grading_eq_conleyZehnderIndex hX hσ hHX hHam hc
    ⟨x, p.orbitCapClass ω c hu hux⟩ hx).trans (CappedOrbit.conleyZehnderIndex_def _ _ _ _ _ _)
  rw [toSphericalCapClass_orbitCapClass, p.conleyZehnderIndex_capClass hω (hc _) hu _
    (exists_isSmoothBasedCap_orbitLoop hX x) hχ hρ (tendsto_endLoopMap_frame hX₁ p hΘ hux hχe hρΨ)
    (continuous_orbitLinearizedFlow hX₁ x) hΦσ] at hcap
  have hrecap := congrArg (Int.cast (R := ℝ))
    (CappedOrbit.grading_sub_grading hX hσ hHX hHam hc x (p.orbitCapClass ω c hu hux) κ)
  rw [PeriodGroup.degree_apply] at hrecap
  push_cast at hrecap
  refine ⟨hF, hind.trans ?_⟩
  rw [← hcap, eq_add_of_sub_eq' hrecap]
  rfl -- up to unfolding the local definition `μ`

/-- **The index of the linearized Floer operator along a PSS plane, without a choice of frame.** Let
`(M, σ)` be a closed symplectic manifold of dimension `2n`, let `p` be the PSS plane with end sign
`ε = ±1` and end lift `φ`, and let `H` be a smooth one-periodic Hamiltonian with a contractible
nondegenerate one-periodic orbit `x`. Let `u : ℂ → M` be a `C⁴` solution of the Floer equation
`(du - X_K)^{0,1} = 0` for almost complex structures `J` compatible with `σ`, where beyond the
height `T₀` on the end `K = H(t) dt` and `J = J_e(t)`, with `J` and `J_e` of class `C⁴`. Suppose
that `u(φ(ε s, t))` converges to `x(t)` and `∂_s (u ∘ φ)` at `(ε s, t)` to `0` as `s → ∞`, locally
uniformly in `t`. Let `F` be a complex inner product space of complex dimension `n`.

Then there is a `C⁴` unitary frame `χ` of `u^* TM` over the whole plane in which the linearized
operator `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)`, for the cylindrical metric of the plane and the given
torsion-free connection, is Fredholm. In this one frame, for every cap class `κ` of `x` its index is
`n + ε (μ(x, κ) + 2 c₁(κ_u - κ))`, where `μ` is the Conley–Zehnder grading and `κ_u` the cap class
of `x` swept by the plane. -/
theorem exists_unitary_frame_isFredholm_and_index_eq (p : PSSPlane)
    (hσ : σ.IsSymplectic) (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
    (hKH : ∀ w y, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w y = H (p.endCoord w).im y • p.endAngularForm w)
    (hJσ : ∀ z y, (hσ.isNondegenerate.symplecticFormAt y).Compatible (J z y))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hJₑ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 4
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 4
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hx : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 4 u)
    (hux : ∀ t : 𝕀, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.val t)))
    (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (realChart p.cylindricalEndLift (p.endSign * z.1, z.2)), curveVelocity I
          (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) (p.endSign * z.1)⟩ :
            TangentBundle I M)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x.val t, 0⟩)) :
    ∃ χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      (∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 4 fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) ∧
      IsSymplecticFrame σ (imInnerSymplecticForm F) u χ ∧
      (∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v)) ∧
      let D := (jetOperator 2 (volume.restrict univ)
          (σ.floerFrameConformalJetCoeff cov cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
            fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
        (H1 F univ cylindricalWeight).subtypeL
      D.IsFredholm ∧ ∀ κ : OrbitCapClass ω c x,
        let μ : ℤ := CappedOrbit.grading
          (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) hσ
          (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
          (fun t ↦ (hHs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
          hc ⟨x, κ⟩
        (D.index : ℝ) = Module.finrank ℂ F + p.endSign *
          (μ + 2 * PeriodGroup.chern _ _ (p.orbitCapClass ω c hu.continuous hux -ᵥ κ)) := by
  obtain ⟨T, hT, χ, Θ, Ψ, hχ, hχσ, hχJ, hΘ, hχe⟩ :=
    p.exists_contMDiff_unitary_frame_isUnitaryOrbitFrame (n := 4) hσ le_rfl hF hH
      (hHs.of_le (WithTop.coe_le_coe.2 (le_top : (4 + 2 : ℕ∞) ≤ ⊤))) hJσ hJe hJₑ hJ hu hux
  have hχv (v : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 4 fun z ↦
      (⟨u z, χ z v⟩ : TangentBundle I M) :=
    hχ.comp (contMDiff_id.prodMk contMDiff_const)
  have hD := p.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq (ω := ω)
    hσ hc cov htor hH hHs
    (fun w y hw hwT ↦ hKH w y hw (hT.trans hwT)) (fun ζ hζ ↦ hJe ζ (hT.trans hζ))
    (hJₑ.of_le (by norm_num)) (fun z ↦ (hJ z).of_le (by norm_num)) hK hfl hx hu.continuous hux
    hus hχσ (fun v ↦ (hχv v).of_le (by norm_num)) hχJ hΘ hχe
  exact ⟨χ, hχv, hχσ, hχJ, (hD (p.orbitCapClass ω c hu.continuous hux)).1, fun κ ↦ (hD κ).2⟩

end TauCeti.Floer.PSSPlane
