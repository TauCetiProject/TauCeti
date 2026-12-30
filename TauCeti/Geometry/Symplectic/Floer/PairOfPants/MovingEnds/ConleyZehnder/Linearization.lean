/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Linearization.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.End.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Geometry.Symplectic.Complex.ImInner.Propagator
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.PropagatorIndex
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OrbitFrame

/-!
# The index of the linearized Floer operator along a sphere with moving input ends

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`. A sphere with moving input ends is
the plane minus the centers `c i`, `i ∈ ι`, of its input ends, with an output end at `∞`. Let `u`
solve the Floer equation `(du - X_K)^{0,1} = 0` on it, for a perturbation `K` equal far out to
`H_i(t) dt` on the input end `i` and to `H_∞(t) dt` on the output end, and almost complex structures
which there depend only on the angle, and suppose that `u` converges along the ends to contractible
nondegenerate one-periodic orbits `x_i` of the `H_i` and `x_∞` of `H_∞`. This file proves that the
linearized Floer operator `D_u` (`TauCeti.SmoothTwoForm.floerLinearization`), read in a complex
frame along `u` which far out on every end is a unitary frame near the limit orbit, is a Fredholm
operator `W^{1,2}_0 → L²` for the cylindrical weight of the sphere, of index

`∑ i, CZ(x_i) - CZ(x_∞) - (|ι| - 1) n`
(`IsSymplectic.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_of_movingEnds` in
the namespace `TauCeti.SmoothTwoForm`).

Here `CZ(x_i)` and `CZ(x_∞)` are the Conley–Zehnder indices of the linearized flows along the orbits
read in the frames of `x_i^* TM` and `x_∞^* TM` which `u` induces on its ends
(`TauCeti.frameConleyZehnderIndex`). For three inputs this is the linearized operator, at a fixed
domain, along the members of the associativity family of the pair-of-pants product, of index
`CZ(x₁) + CZ(x₂) + CZ(x₃) - CZ(x_∞) - 2 n`.

**Proof.** By
`TauCeti.Floer.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds`
the operator is Fredholm, and its index is a sum of Conley–Zehnder indices of propagators over the
ends, all read in positive end charts. At an input end the propagator is the linearized flow along
the orbit, read in the frame. At the output end the positive end chart runs backwards along the
orbit, so the propagator is the reversed linearized flow, whose index is minus that of the orbit
(`TauCeti.Floer.conleyZehnderIndex_propagatorPath_eq_neg_frameConleyZehnderIndex`).

## Main results

* `IsSymplectic.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_of_movingEnds`,
  in the namespace `TauCeti.SmoothTwoForm`: the index of the linearized Floer operator along a
  sphere with moving input ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm index of surfaces with cylindrical ends and the associativity
  of the pair-of-pants product through families of four-punctured spheres.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology Manifold InnerProductSpace Real

namespace TauCeti.SmoothTwoForm

open Floer

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [CompactSpace M]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Jₑ : Option ι → ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {u : ℝ × ℝ → M}
  {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
  {xout : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
  {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
  {Θ : Option ι → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Option ι → ℝ → F →L[ℝ] E}

omit [Fintype ι] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The orbits of the end Hamiltonians in the positive end charts: `x_i` on the input end `i` and
the reversed orbit `t ↦ x_∞(-t)` on the output end. -/
private theorem elim_mem_periodicSolutions : ∀ e : Option ι,
    (e.elim (fun t ↦ xout.val (-t)) fun i ↦ (x i).val) ∈ periodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (e.elim (fun t y ↦ -Hout (-t) y) H t)) 1
  | none => by
      have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hout) inf = fun t y ↦ -Hout (-t) y :=
        positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf
      refine (hHe ▸ mem_periodicSolutions_positiveEndHamiltonian_iff
        (x := fun t ↦ xout.val (-t))).2 ?_
      simp only [endSign_inf, neg_one_mul, neg_neg]
      exact contractiblePeriodicSolutions_subset xout.property
  | some i => contractiblePeriodicSolutions_subset (x i).property

omit [Fintype ι] [FiniteDimensional ℂ F] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Unitary frames near the orbits on the ends, as frames for the end Hamiltonians in the positive
end charts. -/
private theorem isUnitaryOrbitFrame_elim
    (hΘ : ∀ i, σ.IsUnitaryOrbitFrame
      (fun t y ↦ (Jₑ (some i) t y).toLinearMap.toContinuousLinearMap) (H i) ((x i).val 0)
      (Θ (some i)) (Ψ (some i)))
    (hΘ' : σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ none t y).toLinearMap.toContinuousLinearMap)
      (fun t y ↦ -Hout (-t) y) (xout.val 0) (Θ none) (Ψ none)) :
    ∀ e : Option ι, σ.IsUnitaryOrbitFrame
      (fun t y ↦ (Jₑ e t y).toLinearMap.toContinuousLinearMap)
      (e.elim (fun t y ↦ -Hout (-t) y) H)
      ((e.elim (fun t ↦ xout.val (-t)) fun i ↦ (x i).val) 0) (Θ e) (Ψ e)
  | none => by simpa using hΘ'
  | some i => hΘ i

/-- **The index of the linearized Floer operator along a sphere with moving input ends.** Let
`(M, σ)` be a closed symplectic manifold, and let the input ends of the sphere `U = ℂ ∖ {c i}`,
`i ∈ ι`, have nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the
disc `‖w‖ ≤ 2 exp (2π)`. Let `x_i` and `x_∞` be contractible nondegenerate one-periodic orbits of
one-periodic `C³` Hamiltonians `H_i` and `H_∞`. Let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on `U`, where beyond the height `T₀` the perturbation `K` is `H_i(t) dt` in
the end lift `z ↦ c i + a i φ₀(z)` of the input end `i` and `H_∞(t) dt` in the end lift `φ_∞` of the
output end, and the almost complex structure is `J_e(t)` in the positive end chart `φ_e` of every
end `e`. Suppose that near the graph of `u` the `J` are `C¹` and `K` is `C²`, and that
`∂_s (u ∘ φ_e)` tends to `0` as `s → ∞`, over `x_i(t)` on the input ends and over `x_∞(-t)` on the
output end, in the tangent bundle and locally uniformly in `t`.

Let `χ` be a `C¹` complex frame along `u` over `U`, modelled on a complex inner product space `F`,
which beyond `T₀` on the end `e` is `Θ_e(t)(u)` for a unitary frame `Θ_e` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). Let `ρ_i(t) = Θ_i(t)(x_i(t))` and
`ρ_∞(t) = Θ_∞(-t)(x_∞(t))` be the frames which it induces along the loops of the orbits.

Then the linearized operator `D_u : W^{1,2}_0(U, F) → L²(U, F)` in the frame `χ`, for the
cylindrical weight of the sphere and any torsion-free connection, is Fredholm of index
`∑ i, CZ(x_i, ρ_i) - CZ(x_∞, ρ_∞) - (|ι| - 1) n`. Here `n` is the complex dimension of `F`, and
`CZ(x, ρ)` is the Conley–Zehnder index of the linearized flow along `x` read in the frame `ρ`
(`TauCeti.frameConleyZehnderIndex`). -/
theorem IsSymplectic.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_of_movingEnds
    (hσ : σ.IsSymplectic)
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : ∀ i, Periodic (H i) 1) (hHout : Periodic Hout 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H i)))
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout))
    (hKH : ∀ i z y v, T₀ ≤ z.re →
      K (c i + a i * zero.cylindricalEndLift z) y (a i * (deriv zero.cylindricalEndLift z * v)) =
        v.im * H i z.im y)
    (hKH' : ∀ z y v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) y (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im y)
    (hJe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ y, J (movingEndChart c a e ζ) y = Jₑ e ζ.2 y)
    (hJₑ : ∀ e, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ e q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z ∈ movingEndsDomain c, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z ∈ movingEndsDomain c, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
    (hfl : ∀ z ∈ movingEndsDomain c,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hx : ∀ i, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H i t)) 0 1) ((x i).val 0))
    (hxout : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (Hout t)) 0 1) (xout.val 0))
    (hus : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (movingEndChart c a (some i) z), curveVelocity I
          (fun s ↦ u (movingEndChart c a (some i) (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨(x i).val t, 0⟩))
    (hus' : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (movingEndChart c a none z), curveVelocity I
          (fun s ↦ u (movingEndChart c a none (s, z.2))) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨xout.val (-t), 0⟩))
    (hχs : ∀ v, ∀ z ∈ movingEndsDomain c,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) z)
    (hχJ : ∀ z ∈ movingEndsDomain c, ∀ v, J z (u z) (χ z v) = χ z (Complex.I • v))
    (hΘ : ∀ i, σ.IsUnitaryOrbitFrame
      (fun t y ↦ (Jₑ (some i) t y).toLinearMap.toContinuousLinearMap) (H i) ((x i).val 0)
      (Θ (some i)) (Ψ (some i)))
    (hΘ' : σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ none t y).toLinearMap.toContinuousLinearMap)
      (fun t y ↦ -Hout (-t) y) (xout.val 0) (Θ none) (Ψ none))
    (hχe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v,
      χ (movingEndChart c a e ζ) v = Θ e ζ.2 (u (movingEndChart c a e ζ)) v)
    {ρ : ∀ i t, F ≃L[ℝ] TangentSpace I (orbitLoop (x i) t)}
    (hρ : ∀ i, IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop (x i)) (ρ i))
    (hρΘ : ∀ i (t : 𝕀) v, ρ i t v = Θ (some i) t (orbitLoop (x i) t) v)
    {ρout : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop xout t)}
    (hρout : IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop xout) ρout)
    (hρoutΘ : ∀ (t : 𝕀) v, ρout t v = Θ none (-t) (orbitLoop xout t) v) :
    let D := (jetOperator 2 (volume.restrict (movingEndsDomain c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
      (H1 F (movingEndsDomain c) (movingEndsWeight c)).subtypeL
    let hX {G : ℝ → M → ℝ} (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G)) :=
      hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 2) (by norm_num) hG
    let hΦσ {G : ℝ → M → ℝ} (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G)) :=
      eval₂_orbitLinearizedFlow hσ.isClosed
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ (hG.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by norm_num))
        (hX hG)
    D.IsFredholm ∧ (D.index : ℝ) =
      ∑ i, frameConleyZehnderIndex (imInnerSymplecticForm F) (hρ i)
          (continuous_orbitLinearizedFlow ((hX (hHs i)).of_le one_le_two) (x i))
          (hΦσ (hHs i) (x i)) -
        frameConleyZehnderIndex (imInnerSymplecticForm F) hρout
          (continuous_orbitLinearizedFlow ((hX hHouts).of_le one_le_two) xout)
          (hΦσ hHouts xout) -
        ((Fintype.card ι : ℝ) - 1) * Module.finrank ℂ F := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hω := hσ.isNondegenerate
  intro D hX hΦσ
  have hX₁ (i : ι) := (hX (hHs i)).of_le (m := 1) one_le_two
  have hXo := (hX hHouts).of_le (m := 1) one_le_two
  have hXo' := (hX (contMDiff_uncurry_positiveEndHamiltonian (H := fun _ ↦ Hout) (q := inf)
    hHouts)).of_le (m := 1) one_le_two
  -- The output-end lemmas of the pair of pants read the end Hamiltonian at the puncture `inf`.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hout) inf = fun t y ↦ -Hout (-t) y :=
    positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf
  have hΘo : σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ none t y).toLinearMap.toContinuousLinearMap)
      (positiveEndHamiltonian (fun _ ↦ Hout) inf) (xout.val 0) (Θ none) (Ψ none) := hHe ▸ hΘ'
  have hΘe := isUnitaryOrbitFrame_elim hΘ hΘ'
  have hSc (e : Option ι) := (hΘe e).contDiff_trivializedCoeff.continuous
  have hSω (e : Option ι) := (hΘe e).im_inner_trivializedCoeff_add_eq_zero hω
  obtain ⟨hF, hind⟩ :=
    isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq_sum_of_movingEnds ha hsep hout
      hω cov htor
      (fun | none => hHe ▸ contMDiff_uncurry_positiveEndHamiltonian hHouts | some i => hHs i)
      (fun e _ hζ v ↦ perturbationPullback_movingEndChart hKH hKH' e hζ v) hJe hJₑ hJ hK hfl
      (elim_mem_periodicSolutions (x := x) (xout := xout))
      (fun | none => hus' | some i => hus i) hχs hχJ hΘe hχe
      (periodic_elim_neg_comp_neg hH hHout)
      (fun
        | none => hΘo.not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff_of_positiveEnd hXo hXo'
            hHout hxout
        | some i => (hΘ i).not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff (hx i))
      (fun e ↦ propagatorPath (hSc e))
      (fun e ↦ imInnerSymplecticForm_propagatorPath_apply (hSc e) (hSω e))
      fun e ↦ propagatorPath_apply (hSc e)
  refine ⟨hF, hind.trans ?_⟩
  -- At the inputs the propagator is the linearized flow, at the output it is the reversed one.
  have hi (i : ι) := conleyZehnderIndex_propagatorPath_eq_frameConleyZehnderIndex (hρ i)
    (continuous_orbitLinearizedFlow (hX₁ i) (x i)) (hΦσ (hHs i) (x i)) (hSc (some i))
    (hSω (some i)) ((hΘ i).apply_dysonSeriesLeft_eq_orbitLinearizedFlow (hX := hX₁ i) fun t v ↦ by
      have h := (hΘ i).apply_flow t v
      rw [timeDependentFlowOf_contractiblePeriodicSolutions_apply (hX₁ i), ← orbitLoop_apply] at h
      exact (hρΘ i t v).trans (h.trans (orbitLinearizedFlow_apply (hX₁ i) (x i) t _).symm))
  have ho := conleyZehnderIndex_propagatorPath_eq_neg_frameConleyZehnderIndex hρout
    (continuous_orbitLinearizedFlow hXo xout) (hΦσ hHouts xout) (hSc none) (hSω none)
    (fun t v w hw ↦ hΘo.apply_symm_dysonSeriesLeft_eq_orbitLinearizedFlow hXo hXo' hHout
      (fun t v ↦ by
        have h := hΘo.apply_orbitLoop_of_positiveEnd hXo hXo' t v
        rw [endSign_inf, neg_one_mul] at h
        exact (hρoutΘ t v).trans h) t hw) (orbitLinearizedFlow_zero hXo xout)
  rw [Fintype.sum_option, ho, Finset.sum_congr rfl fun i _ ↦ hi i]
  ring

end TauCeti.SmoothTwoForm
