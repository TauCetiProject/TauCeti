/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Cap
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Frame
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Topology.FiberBundle.Separation

/-!
# The index of the linearized Floer operator along a pair of pants in a symplectic manifold

Let `(M, σ)` be a closed symplectic manifold of dimension `2n` and let `u` be a solution of the
Floer equation `(du - X_K)^{0,1} = 0` on the pair of pants `S = ℂ ∖ {0, 1}`, for a perturbation `K`
equal to `H_q(t) dt` far out on every end `q` and almost complex structures `J` which there depend
only on the angle, converging along the ends to contractible nondegenerate one-periodic orbits
`x_0`, `x_1` (the inputs) and `x_∞` (the output) of the `H_q`. This file proves that the linearized
Floer operator `D_u` (`TauCeti.SmoothTwoForm.floerLinearization`), read in a unitary frame along `u`
which far out on every end is a unitary frame near the limit orbit, is a Fredholm operator
`W^{1,2} → L²` for the cylindrical metric of `S`, of index

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`

for all cap classes `κ_q` of the `x_q`, where `μ` is the grading by the Conley–Zehnder index
(`TauCeti.Floer.CappedOrbit.grading`) and `A` is the class by which the cap of `x_∞` glued from `u`,
`κ_0` and `κ_1` differs from `κ_∞`
(`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
`TauCeti.Floer.IsPairOfPantsFrame`). This is the virtual dimension of the moduli space of pairs of
pants with these capped asymptotics.

**Proof.** The index theorem of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Cap`
is about Cauchy–Riemann operators which on the ends approach stationary cylinder operators
`∂_s + i (∂_t - S_q(t))`, whose propagators are carried by the asymptotic frames to the linearized
flows along the orbits. The convergence of `D_u` is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Frame`. There all ends are read as
positive ends, for the end Hamiltonians `H'_q(t) = ±H_q(±t)`, whose flows are those of the `H_q`
with the time `±t` (`TauCeti.Floer.timeDependentFlowOf_positiveEndHamiltonian`), and the frame
converges in the positive end charts to its asymptotic frames
(`TauCeti.Floer.IsPairOfPantsFrame.tendsto_positiveEndChart`). So at the inputs the propagator of
`S_q` is the linearized flow along `x_q` in the asymptotic frame, and at the output it is the
linearized flow run backwards from the time `1`.

The first Chern class enters only in the index. That the coefficient field of `D_u` is bounded and
that `D_u` is Fredholm are stated separately, for a closed manifold with a nondegenerate two-form.

## Main results

* `TauCeti.Floer.IsComplexPairOfPantsFrame.memLp_top_floerFrameConformalJetCoeff`: the coefficient
  field on conformal jets of the linearized Floer operator is essentially bounded.
* `TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff`: the
  linearized Floer operator is Fredholm.
* `isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the namespace
  `TauCeti.Floer.IsPairOfPantsFrame`: the linearized Floer operator along a pair of pants in a
  closed symplectic manifold, read in a frame as the operator on conformal jets of the coefficient
  field `TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff`, is Fredholm, with the index above.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm index of surfaces with cylindrical ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1, Appendix C and Section 12.1.
* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Spectral invariants with bulk, quasi-morphisms and
  Lagrangian Floer theory*, Mem. Amer. Math. Soc. 260 (2019), on the dimension of the moduli spaces
  of pairs of pants with capped ends.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Function Set Filter MeasureTheory CategoryTheory
  AlgebraicTopology TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold HomotopyGroup
open scoped Topology Manifold ENNReal InnerProductSpace Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The propagators at the ends -/

section Propagator

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {q : Puncture}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)))
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
    (⟨p.2, σ.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ : TangentBundle I M)))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

omit [T2Space M] [BoundarylessManifold I M] [CompactSpace M] in
/-- The Hamiltonian fields of a smooth Hamiltonian `H_q` and of its end Hamiltonian at the positive
end are jointly `C¹`. -/
private theorem contMDiff_one_hamiltonianVectorField_and_positiveEndHamiltonian
    (hσ : σ.IsNondegenerate)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, σ.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ :
        TangentBundle I M)) :=
  ⟨(hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs).of_le (by simp),
    (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl
      (contMDiff_uncurry_positiveEndHamiltonian hHs)).of_le (by simp)⟩

include hX' in
/-- The flow of the end Hamiltonian of a positive end is defined at all times. -/
private theorem mem_timeDependentFlowDomain_positiveEndHamiltonian (p : (ℝ × ℝ) × M) :
    p ∈ timeDependentFlowDomain
      fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t) :=
  mem_timeDependentFlowDomain.2 <| IsCompleteVectorField.mem_flowDomain
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX') _ _

include hX hX'

/-- The trajectory of the end Hamiltonian of a positive end through the starting point of a
one-periodic orbit `x` of `H_q` is `t ↦ x(±t)`. -/
private theorem timeDependentFlowOf_positiveEndHamiltonian_apply (t : ℝ) :
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 t
      (x.val 0) = x.val (q.endSign * t) := by
  rw [timeDependentFlowOf_positiveEndHamiltonian hX hX'
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX)]
  exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX
    (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1 0 _

/-- The starting point of a one-periodic orbit of `H_q` is fixed by the time-one map of the end
Hamiltonian of the positive end. -/
private theorem isFixedPt_timeDependentFlowOf_positiveEndHamiltonian :
    IsFixedPt (timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 (0 + 1)) (x.val 0) := by
  have h := periodic_comp_endSign_mul (q := q)
    (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2 0
  dsimp only at h
  rw [IsFixedPt, timeDependentFlowOf_positiveEndHamiltonian_apply hX hX', h, mul_zero]

omit [FiniteDimensional ℂ F] in
/-- In a unitary frame near a one-periodic orbit of `H_q`, the coefficient of the orbit is
one-periodic. -/
private theorem periodic_trivializedCoeff_of_isUnitaryOrbitFrame (hH : Periodic (H q) 1)
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ) :
    Periodic (trivializedCoeff Ψ fun _ ↦ 0) 1 :=
  hΘ.periodic_trivializedCoeff hX' (periodic_positiveEndHamiltonian hH)
    (mem_timeDependentFlowDomain_positiveEndHamiltonian hX' _)
    (isFixedPt_timeDependentFlowOf_positiveEndHamiltonian hX hX')

omit [FiniteDimensional ℂ F] in
/-- If a family of maps along the end `q`, equal to `Θ_t(u)` far out on the end for a unitary frame
`Θ` near the orbit `x`, converges at the angle `±t` to `ρ` at the point `x(t)`, then
`ρ = dφ_{0,t}(x(0)) ∘ Ψ_{±t}` for the flow `φ` of `H_q`. -/
private theorem apply_eq_mfderiv_of_tendsto
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ) {T₀ : ℝ}
    {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)} (t : 𝕀) {v : F}
    (hξ : ∀ z : ℝ × ℝ, T₀ ≤ z.1 → ξ z = Θ z.2 (u z) v) {w : TangentSpace I (orbitLoop x t)}
    (hlim : Tendsto (fun z ↦ (⟨u z, ξ z⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 (q.endSign * t))
      (𝓝 ⟨orbitLoop x t, w⟩)) :
    (w : E) = mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 t)
      (x.val 0) (Ψ (q.endSign * t) v) := by
  have hT : T2Space (TangentBundle I M) :=
    inferInstanceAs (T2Space (TotalSpace E (TangentSpace I : M → Type _)))
  have hx : orbitLoop x t = timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 (q.endSign * t)
        (x.val 0) := by
    rw [timeDependentFlowOf_positiveEndHamiltonian_apply hX hX', endSign_mul_endSign_mul,
      orbitLoop_apply]
  have hu : Tendsto u (atTop ×ˢ 𝓝 (q.endSign * (t : ℝ))) (𝓝 (orbitLoop x t)) :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hlim
  rw [hx] at hu
  -- By continuity of the frame, the limit is the value of the frame on the orbit.
  have hlim' := (hΘ.contMDiffAt v (q.endSign * t)).continuousAt.tendsto.comp
    ((tendsto_snd (f := (atTop : Filter ℝ))).prodMk_nhds hu)
  have h := tendsto_nhds_unique (hlim.congr' ?_) hlim'
  · dsimp only at h
    rw [hΘ.apply_flow, TotalSpace.mk.injEq] at h
    have h₂ := eq_of_heq h.2
    rwa [timeDependentFlowOf_positiveEndHamiltonian hX hX'
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX),
      endSign_mul_endSign_mul] at h₂
  · filter_upwards [(eventually_ge_atTop T₀).prod_inl _] with z hz
    exact congrArg (TotalSpace.mk' E (u z)) (hξ z hz)

omit [CompactSpace M] hX' in
/-- At an input the asymptotic frame carries the propagator of the coefficient of the orbit to the
linearized flow. -/
private theorem apply_dysonSeriesLeft_of_input {G : ℝ → M → ℝ}
    (hΘ : σ.IsUnitaryOrbitFrame J G (x.val 0) Θ Ψ)
    {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x t)} (hρ : ∀ (t : 𝕀) v, (ρ t v : E) =
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 t) (x.val 0)
        (Ψ t v)) (t : 𝕀) (v : F) :
    ρ t (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v) =
      orbitLinearizedFlow hX x t (ρ 0 v) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have h₀ : (ρ 0 v : E) = Ψ 0 v := by
    have h := hρ 0 v
    rwa [Set.Icc.coe_zero, mfderiv_timeDependentFlowOf_self] at h
  have h := hρ t (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v)
  rw [hΘ.apply_dysonSeriesLeft, ← h₀] at h
  exact h.trans (orbitLinearizedFlow_apply hX x t (ρ 0 v)).symm

/-- At the output the asymptotic frame carries the propagator of the coefficient of the orbit to the
linearized flow, run backwards from the time `1`. -/
private theorem apply_dysonSeriesLeft_of_output (hH : Periodic (H q) 1)
    (hΘ : σ.IsUnitaryOrbitFrame J (positiveEndHamiltonian H q) (x.val 0) Θ Ψ)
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

end Propagator

/-! ### The coefficient field and the Fredholm property -/

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
  {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
  (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
    (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
  (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
    Θ q t (u (positiveEndChart q (s, t))) v)

include hΘ hχe

/-- The asymptotic frames of a frame which far out on every end is a unitary frame near the orbit
carry the propagators of the coefficients of the orbits to the linearized flows, run backwards from
the time `1` at the output. -/
private theorem IsPairOfPantsFrame.apply_dysonSeriesLeft_trivializedCoeff
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hH : Periodic (H .inf) 1)
    (hX : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, σ.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ :
        TangentBundle I M))) :
    (∀ q, q ≠ .inf → ∀ (t : 𝕀) v,
      ρ q t (dysonSeriesLeft (trivializedCoeff (Ψ q) fun _ ↦ 0) t v) =
        orbitLinearizedFlow (hX q) (x q) t (ρ q 0 v)) ∧
    ∀ (t : 𝕀) v w, ρ .inf 1 v = orbitLinearizedFlow (hX .inf) (x .inf) 1 w →
      ρ .inf (unitInterval.symm t) (dysonSeriesLeft (trivializedCoeff (Ψ .inf) fun _ ↦ 0) t v) =
        orbitLinearizedFlow (hX .inf) (x .inf) (unitInterval.symm t) w := by
  -- The asymptotic frames are the unitary frames of the orbits.
  have hρ (q : Puncture) (t : 𝕀) (v : F) := apply_eq_mfderiv_of_tendsto (hX q) (hX' q) (hΘ q)
    (u := u ∘ positiveEndChart q) (ξ := fun z ↦ χ (positiveEndChart q z) v) t
    (fun z hz ↦ hχe q z.1 z.2 hz v) (hχ.tendsto_positiveEndChart q t v)
  refine ⟨fun q hq t v ↦ ?_, fun t v w hw ↦ ?_⟩
  · refine apply_dysonSeriesLeft_of_input (hX q) (hΘ q) (fun t v ↦ (hρ q t v).trans ?_) t v
    rw [Puncture.endSign_eq_one hq, one_mul]
  · refine apply_dysonSeriesLeft_of_output (hX .inf) (hX' .inf) hH (hΘ .inf)
      (fun t v ↦ (hρ .inf t v).trans ?_) t hw
    rw [endSign_inf, neg_one_mul]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w y = H q (q.endCoord w).im y • q.endAngularForm w)
  (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
  (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
        (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJ : ∀ z ∈ thricePuncturedSphereReal,
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
  (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
  (hfl : ∀ z ∈ thricePuncturedSphereReal,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
  (hus : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
      curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ : TangentBundle I M))
    (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x q).val (q.endSign * t), 0⟩))
  (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))

include hσ htor hH hHs hKH hJe hJq hJ hK hfl hus hχJ

/-- The coefficient field of the linearized operator on conformal jets approaches in every positive
end chart the end model of the coefficient of the orbit. -/
private theorem IsComplexPairOfPantsFrame.eventually_norm_comp_transferCoeff_sub_lt (q : Puncture)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (trivializedCoeff (Ψ q) fun _ ↦ 0) (s, t)‖ < ε := by
  obtain ⟨hX, hX'⟩ := contMDiff_one_hamiltonianVectorField_and_positiveEndHamiltonian hσ (hHs q)
  exact hχJ.eventually_forall_norm_floerFrameConformalJetCoeff_comp_transferCoeff_sub_lt hσ cov htor
    hJ hK hfl (hKH q) (hH q) ((hHs q).of_le (by simp)) (hJe q) (hJq q) (hχe q) (hΘ q)
    (fun t ↦ mem_timeDependentFlowDomain_positiveEndHamiltonian hX' _)
    (fun t ht ↦ (hus q t ht).trans_eq (congrArg (fun y ↦ 𝓝 (⟨y, 0⟩ : TangentBundle I M))
      (timeDependentFlowOf_positiveEndHamiltonian_apply hX hX' t).symm)) hε

/-- **The coefficient field of the linearized Floer operator along a pair of pants is bounded.** Let
`u` be a pair of pants in a closed manifold with a nondegenerate two-form, as in
`isFredholm_jetOperator_floerFrameConformalJetCoeff`: a solution of the Floer equation, for data
which are cylindrical far out on the ends, whose ends converge to contractible one-periodic orbits
`x_q`. Let `χ` be a `C¹` complex frame along `u` which far out on each end is a unitary frame near
the orbit. Then the coefficient field on conformal jets of the linearized Floer operator along `u`
for a torsion-free connection, read in the frame `χ`, is essentially bounded on the pair of pants
for its cylindrical weight. The orbits need not be nondegenerate. -/
theorem IsComplexPairOfPantsFrame.memLp_top_floerFrameConformalJetCoeff :
    MemLp (σ.floerFrameConformalJetCoeff cov cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
      fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) ∞
        (volume.restrict thricePuncturedSphereReal) :=
  memLp_top_of_continuousOn_of_forall_norm_comp_transferCoeff_sub_lt
    (hχJ.continuousOn_floerFrameConformalJetCoeff hσ cov hJ hK) (fun _ ↦ continuous_const)
    (fun q ↦ (hΘ q).contDiff_trivializedCoeff.continuous) fun q _ ↦
      hχJ.eventually_norm_comp_transferCoeff_sub_lt hσ hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK hfl
        hus q

/-- **The linearized Floer operator along a pair of pants is Fredholm.** Let `M` be a closed
manifold with a nondegenerate two-form `σ`. Let `K` be a perturbation on the pair of pants `S`,
equal to `H_q(t) dt` beyond the height `T₀` on every end `q` for smooth one-periodic Hamiltonians
`H_q`, let `J` be almost complex structures which there are `J_q(t)` in the positive end chart, and
suppose that near the graph of `u` the `J` are `C¹` and `K` is `C²`. Let `u` solve the Floer
equation `(du - X_K)^{0,1} = 0` on `S`, and let its derivative `∂_s (u ∘ φ'_q)` in every positive
end chart tend to `0` over a contractible one-periodic orbit `x_q` of `H_q`, nondegenerate as a
fixed point of the time-one map.

Let `χ` be a frame along `u` modelled on a complex inner product space `F`, which is `C¹` on `S`,
carries `i` to `J` and `Im ⟪·, ·⟫` to `σ`, and converges along the ends to frames along the loops of
the `x_q`. Suppose that beyond `T₀` on the end `q` it is `Θ_q(t)(u)` for a unitary frame `Θ_q` near
the orbit `x_q` (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).

Then the linearized Floer operator along `u` for a torsion-free connection, read in the frame `χ` on
conformal jets for the cylindrical weight of `S`, is a Fredholm operator
`W^{1,2}_0(S, F) → L²(S, F)`. Its index is computed in
`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, for a closed form `σ` and a
homomorphism on `H₂(M; ℤ)` representing its first Chern class. -/
theorem IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ) :
    ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm := by
  choose hX hX' using fun q ↦
    contMDiff_one_hamiltonianVectorField_and_positiveEndHamiltonian hσ (hHs q)
  obtain ⟨hSi, hSo⟩ := hχ.apply_dysonSeriesLeft_trivializedCoeff hΘ hχe (hH .inf) hX hX'
  exact hχ.isFredholm_jetOperator (fun q ↦ orbitLinearizedFlow_zero (hX q) (x q))
    (fun q ↦ (isNondegenerateFixedPt_iff_orbitLinearizedFlow (hX q) (x q)).1 (hx q))
    (fun q ↦ (hΘ q).contDiff_trivializedCoeff)
    (fun q ↦ periodic_trivializedCoeff_of_isUnitaryOrbitFrame (hX q) (hX' q) (hH q) (hΘ q))
    (fun q ↦ (hΘ q).im_inner_trivializedCoeff_add_eq_zero hσ) hSi hSo
    (hχJ.memLp_top_floerFrameConformalJetCoeff hσ hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK hfl hus)
    (.of_forall fun z b d ↦ by simp [floerFrameConformalJetCoeff_apply])
    fun q _ ↦ hχJ.eventually_norm_comp_transferCoeff_sub_lt hσ hΘ hχe cov htor hH hHs hKH hJe hJq hJ
      hK hfl hus q

end Fredholm

/-! ### The index formula -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **The index of the linearized Floer operator along a pair of pants.** Let `(M, σ)` be a closed
symplectic manifold. Let `K` be a perturbation on the pair of pants `S`, equal to `H_q(t) dt` beyond
the height `T₀` on every end `q` for smooth one-periodic Hamiltonians `H_q`, let `J` be almost
complex structures which there are `J_q(t)` in the positive end chart, and suppose that near the
graph of `u` the `J` are `C¹` and `K` is `C²`. Let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on `S`, and let its derivative `∂_s (u ∘ φ'_q)` in every positive end chart
tend to `0` over a contractible one-periodic orbit `x_q` of `H_q`, nondegenerate as a fixed point of
the time-one map.

Let `χ` be a frame along `u` modelled on a complex inner product space `F` of dimension `n`, which
is `C¹` on `S`, carries `i` to `J` and `Im ⟪·, ·⟫` to `σ`, and converges along the ends to frames
`ρ_q` along the loops of the `x_q`. Suppose that beyond `T₀` on the end `q` it is `Θ_q(t)(u)` for a
unitary frame `Θ_q` near the orbit `x_q`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).

Then the linearized Floer operator along `u` for a torsion-free connection, read in the frame `χ` on
conformal jets for the cylindrical weight of `S`, is a Fredholm operator
`W^{1,2}_0(S, F) → L²(S, F)`, and for all cap classes `κ_q` of the orbits its index is

`2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`,

where `A` is the class of the period group by which the cap class glued from `κ_0` and `κ_1` along
`u` (`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`, `c₁(A)` is the value on
`A` of a homomorphism `c` on `H₂(M; ℤ)` which is the first Chern number of `σ` on spherical classes
(the hypothesis `hc`), and `μ` is the grading of capped orbits
(`TauCeti.Floer.CappedOrbit.grading`). -/
theorem IsPairOfPantsFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq
    (hσ : σ.IsSymplectic)
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hJe : ∀ q s t y, T₀ ≤ s → J (positiveEndChart q (s, t)) y = Jq q t y)
    (hJq : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
            (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z ∈ thricePuncturedSphereReal,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
        (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (hus : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦ (⟨u (positiveEndChart q z),
        curveVelocity I (fun s ↦ u (positiveEndChart q (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x q).val (q.endSign * t), 0⟩))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (orbitLoop (x q) t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u (fun q ↦ orbitLoop (x q)) χ ρ)
    (hχJ : IsComplexPairOfPantsFrame J u fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))
    {Θ : Puncture → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Puncture → ℝ → F →L[ℝ] E}
    (hΘ : ∀ q, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jq q t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian H q) ((x q).val 0) (Θ q) (Ψ q))
    (hχe : ∀ q s t, T₀ ≤ s → ∀ v, χ (positiveEndChart q (s, t)) v =
      Θ q t (u (positiveEndChart q (s, t))) v)
    (κ : ∀ q, OrbitCapClass ω c (x q)) :
    let D := (jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL
    let μ (q : Puncture) : ℤ := CappedOrbit.grading
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
      (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
      (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
      hc ⟨x q, κ q⟩
    D.IsFredholm ∧
      D.index = 2 * PeriodGroup.chern _ _ (SphericalCapClass.pairOfPantsGlue hχ.continuousOn_map
          (hχ.tendsto_map_input (by decide)) (hχ.tendsto_map_input (by decide))
          hχ.tendsto_map_output (OrbitCapClass.toSphericalCapClass (κ .zero))
          (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
            OrbitCapClass.toSphericalCapClass (κ .inf)) +
        μ .zero + μ .one - μ .inf - Module.finrank ℂ F := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hω := hσ.isNondegenerate
  have hX (q : Puncture) := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)
  choose hX₁ hX' using fun q ↦
    contMDiff_one_hamiltonianVectorField_and_positiveEndHamiltonian hω (hHs q)
  have hHam (q : Puncture) (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H q t) :=
    ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)
  -- The coefficient field approaches the end models of the orbits, and it is bounded.
  have hC := hχJ.memLp_top_floerFrameConformalJetCoeff hω hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK
    hfl hus
  have hend (q : Puncture) (ε : ℝ) (hε : 0 < ε) := hχJ.eventually_norm_comp_transferCoeff_sub_lt hω
    hΘ hχe cov htor hH hHs hKH hJe hJq hJ hK hfl hus q hε
  obtain ⟨hSi, hSo⟩ := hχ.apply_dysonSeriesLeft_trivializedCoeff hΘ hχe (hH .inf) hX₁ hX'
  intro D μ
  have hμ (q : Puncture) : μ q = _ := CappedOrbit.grading_def _ _ _ _ _ _
  rw [hμ, hμ, hμ]
  refine hχ.isFredholm_and_index_eq_two_mul_chern_add_grading hω (fun q ↦ hc _)
    (fun q ↦ exists_isSmoothBasedCap_orbitLoop (hX q) (x q))
    (fun q ↦ continuous_orbitLinearizedFlow (hX₁ q) (x q))
    (fun q ↦ eval₂_orbitLinearizedFlow hσ.isClosed
      (fun _ ↦ hω.isHamiltonianVectorField_hamiltonianVectorField _) (hHam q)
      ((hX q).of_le (by simp)) (x q))
    (fun q ↦ orbitLinearizedFlow_zero (hX₁ q) (x q))
    (fun q ↦ (isNondegenerateFixedPt_iff_orbitLinearizedFlow (hX₁ q) (x q)).1 (hx q))
    (fun q ↦ (hΘ q).contDiff_trivializedCoeff)
    (fun q ↦ periodic_trivializedCoeff_of_isUnitaryOrbitFrame (hX₁ q) (hX' q) (hH q) (hΘ q))
    (fun q ↦ (hΘ q).im_inner_trivializedCoeff_add_eq_zero hω) hSi hSo hC
    (.of_forall fun z b d ↦ ?_) hend
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
    (OrbitCapClass.toSphericalCapClass (κ .inf))
  simp [floerFrameConformalJetCoeff_apply]

end TauCeti.Floer
