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
(`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_floerLinearization_and_index_eq`). This is the
virtual dimension of the moduli space of pairs of pants with these capped asymptotics.

**Proof.** The index theorem of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Cap`
is about Cauchy–Riemann operators which on the ends approach stationary cylinder operators
`∂_s + i (∂_t - S_q(t))`, whose propagators are carried by the asymptotic frames to the linearized
flows along the orbits. The convergence of `D_u` is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Frame`. There all ends are read as
positive ends, for the end Hamiltonians `H'_q(t) = ±H_q(±t)`, whose flows are those of the `H_q`
with the time `±t` (`TauCeti.Floer.timeDependentFlowOf_positiveEndHamiltonian`). So at the inputs
the propagator of `S_q` is the linearized flow along `x_q` in the asymptotic frame, and at the
output it is the linearized flow run backwards from the time `1`.

## Main results

* `TauCeti.Floer.timeDependentFlowOf_positiveEndHamiltonian`: the flow of the end Hamiltonian of a
  positive end.
* `TauCeti.Floer.IsPairOfPantsFrame.tendsto_positiveEndChart`: the convergence of a frame along a
  pair of pants to its asymptotic frames, in the positive end charts.
* `TauCeti.Floer.IsPairOfPantsFrame.isFredholm_floerLinearization_and_index_eq`: the linearized
  Floer operator along a pair of pants in a closed symplectic manifold is Fredholm, with the index
  above.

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

/-! ### The flow of the end Hamiltonian of a positive end -/

section Flow

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {q : Puncture}

/-- **The flow of the end Hamiltonian of a positive end.** The Hamiltonian flow of
`H'_q(t) = ±H_q(±t)` from the time `0` to the time `t` is the flow of `H_q` from `0` to `±t`, for
the sign `±` of the end. -/
theorem timeDependentFlowOf_positiveEndHamiltonian
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, σ.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H q t))) (t : ℝ) :
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 t =
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 (q.endSign * t) := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rw [h, one_mul, positiveEndHamiltonian_of_endSign_eq_one H h]
  · have hrev (r : ℝ) (y : M) : σ.hamiltonianVectorField (positiveEndHamiltonian H q r) y =
        -σ.hamiltonianVectorField (H q (0 - r)) y := by
      have h' := hamiltonianVectorField_positiveEndHamiltonian_endSign_mul (ω := σ) (H := H) q
        (-r) y
      rwa [h, neg_mul_neg, one_mul, neg_one_smul, neg_eq_zero_sub r] at h'
    rw [timeDependentFlowOf_eq_timeDependentFlowOf_sub hc hX hX' hrev, h, neg_one_mul, sub_zero,
      zero_sub]

end Flow

/-! ### The asymptotic frames in the positive end charts -/

section Frame

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}
  {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}

/-- **The asymptotic frames in the positive end charts.** In the positive end chart `φ'_q` of any
end, input or output, a frame along a pair of pants converges to the asymptotic frame `ρ_q(t)` as
`s → ∞` and the angle tends to `±t`. -/
theorem IsPairOfPantsFrame.tendsto_positiveEndChart (hχ : IsPairOfPantsFrame σ ω₀ u γ χ ρ)
    (q : Puncture) (t : 𝕀) (v : W) :
    Tendsto (fun z ↦ (⟨u (positiveEndChart q z), χ (positiveEndChart q z) v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (q.endSign * t)) (𝓝 ⟨γ q t, ρ q t v⟩) := by
  rcases eq_or_ne q .inf with rfl | hq
  · -- The positive end chart of the output is the end chart at the reflected point.
    have h : Tendsto (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) (atTop ×ˢ 𝓝 (Puncture.inf.endSign * (t : ℝ)))
        (atBot ×ˢ 𝓝 (t : ℝ)) :=
      tendsto_neg_atTop_atBot.prodMap ((continuous_neg.tendsto' _ _ (by simp)))
    refine ((hχ.tendsto_output t v).comp h).congr fun z ↦ ?_
    exact congrArg (fun w ↦ (⟨u w, χ w v⟩ : TangentBundle I M))
      (positiveEndChart_inf z.1 z.2).symm
  · have h : q.endSign = 1 := by cases q <;> simp_all
    rw [positiveEndChart_of_endSign_eq_one h, h, one_mul]
    exact hχ.tendsto_input q hq t v

end Frame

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
  have hcX' : IsCompleteVectorField (timeDependentSuspensionField
      fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) :=
    isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX'
  -- The linearized flow is injective, so `w = Ψ_{-1} v`.
  have hv : Ψ (-1) v = w := by
    have h := (hρ 1 v).symm.trans (hw.trans (orbitLinearizedFlow_apply hX x 1 w))
    rw [Set.Icc.coe_one] at h
    exact injective_mfderiv_timeDependentFlowOf hX (s := 0) (t := 1) (x := x.val 0)
      (mem_timeDependentFlowDomain.2 (hcX.mem_flowDomain _ _)) h
  have h := hρ (unitInterval.symm t) (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v)
  rw [unitInterval.coe_symm_eq, neg_sub, hΘ.apply_sub_one_dysonSeriesLeft hX'
    (periodic_positiveEndHamiltonian hH)
    (mem_timeDependentFlowDomain.2 (hcX'.mem_flowDomain _ _))
    (isFixedPt_timeDependentFlowOf_positiveEndHamiltonian hX hX'), hv] at h
  exact h.trans (orbitLinearizedFlow_apply hX x (unitInterval.symm t) w).symm

end Propagator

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
theorem IsPairOfPantsFrame.isFredholm_floerLinearization_and_index_eq (hσ : σ.IsSymplectic)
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
  have hX₁ (q : Puncture) := (hX q).of_le (m := 1) (by simp)
  have hX' (q : Puncture) := (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl
    (contMDiff_uncurry_positiveEndHamiltonian (q := q) (hHs q))).of_le (m := 1) (by simp)
  have hHam (q : Puncture) (t : ℝ) : ContMDiff I 𝓘(ℝ) 2 (H q t) :=
    ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)
  have hdom (q : Puncture) (t : ℝ) : ((0, t), (x q).val 0) ∈ timeDependentFlowDomain
      fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t) :=
    mem_timeDependentFlowDomain.2 <| IsCompleteVectorField.mem_flowDomain
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hX' q)) _ _
  -- The coefficient field approaches the end models of the orbits, and it is bounded.
  have hend (q : Puncture) (ε : ℝ) (hε : 0 < ε) :=
    hχJ.eventually_forall_norm_floerFrameConformalJetCoeff_comp_transferCoeff_sub_lt hω cov htor
      hJ hK hfl (hKH q) (hH q) ((hHs q).of_le (by simp)) (hJe q) (hJq q) (hχe q) (hΘ q) (hdom q)
      (fun t ht ↦ (hus q t ht).trans_eq (congrArg (fun y ↦ 𝓝 (⟨y, 0⟩ : TangentBundle I M))
        (timeDependentFlowOf_positiveEndHamiltonian_apply (hX₁ q) (hX' q) t).symm)) hε
  have hC := memLp_top_of_continuousOn_of_forall_norm_comp_transferCoeff_sub_lt
    (hχJ.continuousOn_floerFrameConformalJetCoeff hω cov hJ hK) (fun _ ↦ continuous_const)
    (fun q ↦ (hΘ q).contDiff_trivializedCoeff.continuous) hend
  -- The asymptotic frames are the unitary frames of the orbits.
  have hρ (q : Puncture) (t : 𝕀) (v : F) := apply_eq_mfderiv_of_tendsto (hX₁ q) (hX' q) (hΘ q)
    (u := u ∘ positiveEndChart q) (ξ := fun z ↦ χ (positiveEndChart q z) v) t
    (fun z hz ↦ hχe q z.1 z.2 hz v) (hχ.tendsto_positiveEndChart q t v)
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
    (fun q ↦ (hΘ q).contDiff_trivializedCoeff) (fun q ↦ ?_)
    (fun q ↦ (hΘ q).im_inner_trivializedCoeff_add_eq_zero hω) (fun q hq t v ↦ ?_)
    (fun t v w hw ↦ ?_) hC (.of_forall fun z b d ↦ ?_) hend
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
    (OrbitCapClass.toSphericalCapClass (κ .inf))
  · exact (hΘ q).periodic_trivializedCoeff (hX' q) (periodic_positiveEndHamiltonian (hH q))
      (hdom q _) (isFixedPt_timeDependentFlowOf_positiveEndHamiltonian (hX₁ q) (hX' q))
  · refine apply_dysonSeriesLeft_of_input (hX₁ q) (hΘ q) (fun t v ↦ (hρ q t v).trans ?_) t v
    rw [show q.endSign = 1 by cases q <;> simp_all, one_mul]
  · refine apply_dysonSeriesLeft_of_output (hX₁ .inf) (hX' .inf) (hH .inf) (hΘ .inf)
      (fun t v ↦ (hρ .inf t v).trans ?_) t hw
    rw [endSign_inf, neg_one_mul]
  · simp [floerFrameConformalJetCoeff_apply]

end TauCeti.Floer
