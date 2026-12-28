/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.FrameIndex
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.Linearization.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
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

The moduli spaces are cut out by the Floer equation in `W^{1,q}` with `q > 2`. There, for the norms
of the cylindrical metric, `D_u : W^{1,q} → L^q` is Fredholm of the same index for every
`2 ≤ q < ∞`, and it is onto if and only if it is onto on `W^{1,2}`.

**Proof.** Without reference to caps, `D_u` is Fredholm of index `n + ε CZ(P)`, for the propagator
`P` of `ζ' = S(t) ζ`, where `S` is the coefficient of the linearized flow along `x` in the unitary
frame (`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul`,
in the same namespace). This propagator is the linearized flow along `x` read in the limit `ρ` of
the frame along the end. As the frame is defined over the whole plane, the Conley–Zehnder index
read in `ρ` is the one at the cap `κ_u` (`TauCeti.Floer.PSSPlane.conleyZehnderIndex_capClass`),
that is, the grading of `(x, κ_u)`. The recapping formula `μ(x, κ_u) = μ(x, κ) + 2 c₁(κ_u - κ)`
passes to an arbitrary cap class.

## Main results

* `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
  `TauCeti.Floer.PSSPlane`: the linearized Floer operator along a PSS plane in a closed symplectic
  manifold, read in a frame as the operator on conformal jets of the coefficient field
  `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`, is Fredholm, with the index above.
* `isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq`: the same statement for the
  operator on `W^{1,q}`, for `2 ≤ q < ∞`.
* `exists_unitary_frame_isFredholm_and_index_eq`: the same statement with no frame among the
  hypotheses. Every `C⁴` solution has a unitary frame over the whole plane in which its linearized
  operator is Fredholm with this index, on `W^{1,2}` and on `W^{1,q}` for every `2 ≤ q < ∞`, and
  onto on `W^{1,q}` if and only if it is onto on `W^{1,2}`.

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
open scoped Topology Manifold ENNReal

namespace TauCeti.Floer.PSSPlane

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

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
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hω := hσ.isNondegenerate
  have hX := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hHam (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H t) :=
    (hHs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)
  have hHX (t : ℝ) := hω.isHamiltonianVectorField_hamiltonianVectorField (H t)
  have hΦσ := eval₂_orbitLinearizedFlow hσ.isClosed hHX hHam (hX.of_le (by simp)) x
  obtain ⟨ρ, hρ, hρΨ⟩ := hΘ.exists_isSymplecticFrame_orbitLoop hX₁ hΦσ
  intro D μ
  obtain ⟨hF, hind⟩ :=
    p.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_finrank_add_endSign_mul
      hω cov htor hH (hHs.of_le (by simp)) hKH hJe hJₑ hJ hK hfl
      (contractiblePeriodicSolutions_subset x.property) hus hχs hχJ hΘ hχe hx (framePath _ _)
      (apply_framePath_apply hρ (continuous_orbitLinearizedFlow hX₁ x) hΦσ)
      (hΘ.framePath_orbitLoop_eq_dysonSeriesLeft hX₁ hρ.continuous hρΨ)
  rw [← frameConleyZehnderIndex_def hρ (continuous_orbitLinearizedFlow hX₁ x) hΦσ] at hind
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

/-- **The index of the linearized Floer operator along a PSS plane on `W^{1,q}`.** Let the closed
symplectic manifold `(M, σ)`, the data `H`, `K` and `J`, the solution `u` of the Floer equation, its
nondegenerate asymptotic orbit `x` and the unitary frame `χ` along `u` be as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`. Then for every `2 ≤ q < ∞` the
linearized operator `D_u : W^{1,q}(ℂ, F) → L^q(ℂ, F)` in the frame `χ`, for the norms of the
cylindrical metric of the plane, is Fredholm. For every cap class `κ` of `x` its index is
`n + ε (μ(x, κ) + 2 c₁(κ_u - κ))`, independently of `q`. -/
theorem isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq (p : PSSPlane)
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
    (κ : OrbitCapClass ω c x)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) :
    let D := (jetOperator q (areaMeasure univ cylindricalWeight)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (W1p F univ cylindricalWeight q).subtypeL
    let μ : ℤ := CappedOrbit.grading
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) hσ
      (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
      (fun t ↦ (hHs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
      hc ⟨x, κ⟩
    D.IsFredholm ∧ (D.index : ℝ) = Module.finrank ℂ F + p.endSign *
      (μ + 2 * PeriodGroup.chern _ _ (p.orbitCapClass ω c hu hux -ᵥ κ)) := by
  obtain ⟨hF, hind⟩ := p.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq hσ hc cov
    htor hH hHs hKH hJe hJₑ hJ hK hfl hx hu hux hus hχ hχs hχJ hΘ hχe κ
  obtain ⟨hF', hind'⟩ := (p.isCauchyRiemannField_floerFrameConformalJetCoeff hσ.isNondegenerate cov
    htor hH (hHs.of_le (by simp)) hKH hJe hJₑ hJ hK hfl
    (contractiblePeriodicSolutions_subset x.property) hus hχs hχJ hΘ
    hχe).isFredholm_and_index_eq_of_H1 hasBoundedGeometry_cylindricalWeight
      isHeight_cylindricalHeight hq hqt hF
  exact ⟨hF', (congrArg (Int.cast (R := ℝ)) hind').trans hind⟩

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
of `x` swept by the plane. In the same frame, for every `2 ≤ q < ∞` the operator
`W^{1,q}(ℂ, F) → L^q(ℂ, F)` for the norms of the cylindrical metric is Fredholm of the same index,
and it is onto if and only if `D_u` is onto on `W^{1,2}`. -/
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
      D.IsFredholm ∧ (∀ κ : OrbitCapClass ω c x,
        let μ : ℤ := CappedOrbit.grading
          (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) hσ
          (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
          (fun t ↦ (hHs.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
          hc ⟨x, κ⟩
        (D.index : ℝ) = Module.finrank ℂ F + p.endSign *
          (μ + 2 * PeriodGroup.chern _ _ (p.orbitCapClass ω c hu.continuous hux -ᵥ κ))) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 2 ≤ q → q ≠ ∞ →
        let Dq := (jetOperator q (areaMeasure univ cylindricalWeight)
            (σ.floerFrameConformalJetCoeff cov cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
              fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
          (W1p F univ cylindricalWeight q).subtypeL
        Dq.IsFredholm ∧ Dq.index = D.index ∧ (Surjective Dq ↔ Surjective D) := by
  obtain ⟨T, hT, χ, Θ, Ψ, hχ, hχσ, hχJ, hΘ, hχe⟩ :=
    p.exists_contMDiff_unitary_frame_isUnitaryOrbitFrame (n := 4) hσ le_rfl hF hH
      (hHs.of_le (WithTop.coe_le_coe.2 (le_top : (4 + 2 : ℕ∞) ≤ ⊤))) hJσ hJe hJₑ hJ hu hux
  have hχv (v : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 4 fun z ↦
      (⟨u z, χ z v⟩ : TangentBundle I M) :=
    hχ.comp (contMDiff_id.prodMk contMDiff_const)
  have hKH' (w : ℂ) (y : M) (hw : w ≠ 0) (hwT : T ≤ p.endSign * (p.endCoord w).re) :=
    hKH w y hw (hT.trans hwT)
  have hJe' (ζ : ℝ × ℝ) (hζ : T ≤ p.endSign * ζ.1) := hJe ζ (hT.trans hζ)
  have hJₑ₁ := hJₑ.of_le (show (1 : WithTop ℕ∞) ≤ 4 by norm_num)
  have hJ₁ (z : ℝ × ℝ) := (hJ z).of_le (show (1 : WithTop ℕ∞) ≤ 4 by norm_num)
  have hχ₁ (v : F) := (hχv v).of_le (show (1 : WithTop ℕ∞) ≤ 4 by norm_num)
  have hD := p.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq (ω := ω)
    hσ hc cov htor hH hHs hKH' hJe' hJₑ₁ hJ₁ hK hfl hx hu.continuous hux hus hχσ hχ₁ hχJ hΘ hχe
  have hF := (hD (p.orbitCapClass ω c hu.continuous hux)).1
  have hCR := p.isCauchyRiemannField_floerFrameConformalJetCoeff hσ.isNondegenerate cov htor hH
    (hHs.of_le (by simp)) hKH' hJe' hJₑ₁ hJ₁ hK hfl
    (contractiblePeriodicSolutions_subset x.property) hus hχ₁ hχJ hΘ hχe
  refine ⟨χ, hχv, hχσ, hχJ, hF, fun κ ↦ (hD κ).2, fun q _ hq hqt ↦ ?_⟩
  obtain ⟨hFq, hind⟩ := hCR.isFredholm_and_index_eq_of_H1 hasBoundedGeometry_cylindricalWeight
    isHeight_cylindricalHeight hq hqt hF
  exact ⟨hFq, hind, hCR.surjective_iff_of_H1 hasBoundedGeometry_cylindricalWeight
    isHeight_cylindricalHeight hq hqt hF⟩

end TauCeti.Floer.PSSPlane
