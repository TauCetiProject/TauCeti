/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Topology.Separation.Basic

/-!
# Convergence along the whole ends of spheres with moving input ends

A sphere with moving input ends has input ends with centres `c` and nonzero scales `a`, read
through their end lifts `z ↦ c + a φ₀(z)`, and an output end at `∞`, read through `φ_∞`. In a
closed manifold `M`, a finite-energy Floer solution defined along one of these ends breaks off a
`1`-periodic orbit there along some sequence of heights `σ_n → ∞`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds`). This file proves that when the
`1`-periodic orbits of the end Hamiltonian are nondegenerate, the end loops converge to a single
orbit along the whole end, as the height tends to `∞`, for a `C¹` solution, a `C⁴` end Hamiltonian
and end structures `C³` in the charts of `M`. Such solutions are the limits of sequences of Floer
solutions along a family of spheres with moving input ends, such as the associativity family, off
their bubbling points and the centres; the theorem gives these limit configurations well-defined
asymptotic orbits.

Each end is the end of `0`, respectively `∞`, of the pair of pants read through an affine map
`A(w) = c + a w` (`A = id` on the output end), so the whole-end theorem for an end read through an
affine map (`exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds`) applies. On a sphere with moving
input ends minus a finite set, the end structures are those of one circle of the end, so they are
`C³` in the charts of `M` when the structures are
(`TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_atTop` and
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_atTop`: a finite-energy solution
  defined along an input end, respectively the output end, of a sphere with moving input ends, in
  a closed manifold, converges along the whole end to a nondegenerate orbit.
* `exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_movingEnds`: a finite-energy
  solution on a sphere with moving input ends minus a finite set, such as the bubbling points of a
  limit, converges along each of its ends to a nondegenerate orbit.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving input ends and the associativity of the pair-of-pants
  product.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply realChart_zero_add_one_mul)

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M]

/-- **Structures cylindrical on an end read through an affine map are as regular as the
structures.** Let `A(w) = c + a w` send the part `s > T` of the positive end chart of `q` into a set
`U`, and let `J(z, x)` be structures which are `C^n` in the charts of `M` over `U`. If beyond `T` on
the end read through `A` they are end structures `J_q(t, x)`, then the end structures are `C^n` in
the charts of `M`. -/
theorem contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart {n : WithTop ℕ∞}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {q : Puncture} {c a : ℂ} {T : ℝ}
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) x = Jq t x) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  -- The end structures are the structures on the circle `s = T + 1` of the end, along `g`.
  set g : ℝ × ℝ → ℝ × ℝ := fun z ↦ realChart (fun w ↦ c + a * w)
    (endChart q (q.endSign * (T + 1), z.2))
  have hgJ : (fun z ↦ J (g z)) = fun z : ℝ × ℝ ↦ Jq z.2 :=
    funext fun z ↦ funext fun x ↦ hJq _ z.2 x (by linarith)
  rw [← hgJ]
  refine ((hJ α).comp (((TauCeti.Complex.contDiff_realChart (by fun_prop)).comp
    ((contDiff_endChart q n).comp (contDiff_const.prodMk contDiff_snd))).comp contDiff_fst
    |>.prodMk contDiff_snd).contDiffOn (s := univ ×ˢ (extChartAt I α).target)
    fun w hw ↦ ⟨?_, hw.2⟩).congr fun w _ ↦ almostComplexInChartAt_comp g w
  simp only [comp_apply, endChart_eq_positiveEndChart]
  exact hUq _ (by simp)

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

/-- **A finite-energy Floer solution converges along an input end of a sphere with moving input
ends to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and
let the datum `K` be `H(t) dt` beyond `T₀` on the input end with centre `c` and scale `a ≠ 0`, read
through its end lift `z ↦ c + a φ₀(z)`, for a period-one `C⁴` Hamiltonian `H` all of whose
`1`-periodic orbits are nondegenerate. Let `v` be a `C¹` solution of the Floer equation for `K` and
the structures `J` on an open set `U` containing the part `s > T` of that end, of finite energy on
`U`. Let `e : M → F` be an injective `C¹` immersion into a finite-dimensional normed space, let `J`
be uniformly tame with respect to `e` on every compact subset of `U`, and let `J` be a structure
`J_in(t, x)` beyond `T₀` on the end, `C³` in the charts of `M`. Then there is a `1`-periodic orbit
`y` of `H` such that the loops `t ↦ v(c + a φ₀(s + i t))` converge to `y` as `s → ∞`, pointwise in
`M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_atTop
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a : ℂ} (ha : a ≠ 0) {T₀ : ℝ}
    {Hin : ℝ → M → ℝ}
    (hKH : ∀ z x v, T₀ ≤ z.re →
      K (c + a * Puncture.zero.cylindricalEndLift z) x
          (a * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * Hin z.im x)
    (hH : Periodic Hin 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hin))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hin t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hin t)) 0 1) (y 0))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ ∈ U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin t x)
    (hJin : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jin z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hin t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart
        (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z)
        (s, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  obtain ⟨y, hy, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop hω
      (H := fun _ ↦ Hin) (q := .zero) ha (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm (fun z x v hz ↦ hKH z x v (by simpa using hz))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs hnd he he_inj hde hU
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hUT ζ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hv
      (fun s t x hs ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hJe s t x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJin hJc hfl hE
  simp only [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

/-- **A finite-energy Floer solution converges along the output end of a sphere with moving input
ends to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and
let the datum `K` be `H(t) dt` beyond `T₀` on the output end, read through its end lift `φ_∞`, for
a period-one `C⁴` Hamiltonian `H` all of whose `1`-periodic orbits are nondegenerate. Let `v` be a
`C¹` solution of the Floer equation for `K` and the structures `J` on an open set `U` containing
the part `s > T` of the output end, of finite energy on `U`. Let `e : M → F` be an injective `C¹`
immersion into a finite-dimensional normed space, let `J` be uniformly tame with respect to `e` on
every compact subset of `U`, and let `J` be a structure `J_out(t, x)` beyond `T₀` on the output
end, `C³` in the charts of `M`. Then there is a `1`-periodic orbit `y` of `H` such that the loops
`t ↦ v(φ_∞(-s, t))` converge to `y` as `s → ∞`, pointwise in `M` and uniformly after applying
`e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_atTop
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : Periodic Hout 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ s t, T < s → endChart .inf (-s, t) ∈ U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  -- The output end is read through the identity `w ↦ 0 + 1 w`, and in the positive end chart its
  -- structures are read with the reversed time `-t`.
  have hpos (s t : ℝ) : positiveEndChart .inf (s, t) = endChart .inf (-s, -t) := by
    rw [positiveEndChart_mk, Puncture.endSign_inf, neg_one_mul, neg_one_mul]
  have hJqs (α : M) : ContDiffOn ℝ 3
      (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout (-z.2)) (univ ×ˢ (extChartAt I α).target) :=
    by simpa only [Puncture.endSign_inf, neg_one_mul] using
      contDiffOn_almostComplexInChartAt_endSign_mul .inf (hJout α)
  obtain ⟨y, hy, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop hω
      (H := fun _ ↦ Hout) (q := .inf) (c := 0) (a := 1) one_ne_zero (T := T')
      (Jq := fun t ↦ Jout (-t))
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
        (fun z x v hz ↦ by
          simpa using hKH z x v (by simp only [Puncture.endSign_inf] at hz; linarith))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs hnd he he_inj hde hU
      (fun ⟨s, t⟩ hζ ↦ by
        rw [realChart_zero_add_one_mul, hpos]
        exact hUT _ _ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hv
      (fun s t x hs ↦ by
        rw [realChart_zero_add_one_mul, hpos]
        exact hJe s (-t) x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJqs hJc hfl hE
  simp only [Puncture.endSign_inf, neg_one_mul, realChart_zero_add_one_mul] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

/-- **A finite-energy Floer solution on a sphere with moving input ends converges along each whole
end to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and
let `K` and `J(z, x)` be a perturbation datum and structures on a sphere with input ends of centres
`c i` and nonzero scales `a i` and output end at `∞`, cylindrical on the ends: beyond `T₀` on the
input end `i`, read through its end lift `z ↦ c i + a i φ₀(z)`, `K` is `H_i(t) dt` and `J` is
`J_i(t, x)`, and beyond `T₀` on the output end, read through `φ_∞`, `K` is `H_∞(t) dt` and `J` is
`J_∞(t, x)`, for `1`-periodic `C⁴` Hamiltonians `H_i` and `H_∞` all of whose `1`-periodic orbits are
nondegenerate. Let `Z` be a finite set, and let `J` be `C³` in the charts of `M` over the plane
minus the centres and `Z`. Suppose that `J` is uniformly tame
with respect to `e` over every compact subset of the plane minus the centres and `Z`, for an
injective `C¹` map `e : M → F` into a finite-dimensional normed space with injective differential.
Let `u` be a `C¹` map on the plane minus the centres and `Z`, solving the Floer equation
`(du - X_K)^{0,1} = 0` there for the structures `J(z, u)`, with integrable energy density. Then at
each input end `i` there is a `1`-periodic orbit `y_i` of the Hamiltonian vector field of `H_i`
such that the loops `t ↦ u(c i + a i φ₀(s + i t))` converge to `y_i` as `s → ∞`, and at the output
end there is a `1`-periodic orbit `y_∞` of the Hamiltonian vector field of `H_∞` such that the loops
`t ↦ u(φ_∞(-s + i t))` converge to `y_∞` as `s → ∞`, in both cases pointwise in `M` and uniformly
after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_movingEnds
    {ι : Type*} [Finite ι] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) {T₀ : ℝ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * Puncture.zero.cylindricalEndLift z) x
          (a i * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry Hout))
    (hnd : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (y 0))
    (hndout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0))
    {Z : Finset (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z) ×ˢ (extChartAt I α).target))
    {Jin : ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ i s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin i t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ Q ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z, IsCompact Q →
      ∃ κ > 0, ∀ z ∈ Q, ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z)) :
    (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      TendstoUniformly (fun s t ↦ e (u (realChart (fun z ↦ c i + a i *
        Puncture.zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (realChart (fun z ↦ c i + a i *
        Puncture.zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (y t))) ∧
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart .inf (-s, t))) atTop (𝓝 (y t)) := by
  set S := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
  have hSZ : IsOpen (S \ ↑Z) :=
    (isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  -- Far out, every end avoids `Z` and the centres.
  have hfar (q : Puncture) {c' a' : ℂ} (ha' : a' ≠ 0) :
      ∃ b : ℝ, ∀ ζ : ℝ × ℝ, b < ζ.1 → realChart (fun w ↦ c' + a' * w) (positiveEndChart q ζ) ∈
        S \ ↑Z := by
    obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_notMem q (c := c') ha'
      (Z.finite_toSet.union (finite_range fun i ↦ equivRealProdCLM (c i)))
    refine ⟨b, fun ζ hζ ↦ ?_⟩
    have h := hb ζ hζ
    simp only [mem_union, mem_range, not_or, not_exists] at h
    exact ⟨fun i hi ↦ h.2 i (by rw [← hi, ContinuousLinearEquiv.apply_symm_apply]), h.1⟩
  have hE' := hE.lintegral_lt_top.ne
  refine ⟨fun i ↦ ?_, ?_⟩
  · -- The input end `i` is the end of `0` read through `w ↦ c i + a i w`. Its structures are those
    -- of `J` on the end, which lies in the plane minus the centres and `Z` far out.
    obtain ⟨b, hb⟩ := hfar .zero (ha i)
    exact exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_atTop
      hω (ha i) (hKH i) (hH i) (hHs i) (hnd i) he he_inj hde hSZ (T := b)
      (fun ζ hζ ↦ by simpa only [realChart_add_mul_positiveEndChart_zero] using hb ζ hζ) (hJe i)
      (contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart (T := max T₀ b) hJ
        (fun ζ hζ ↦ hb ζ ((le_max_right T₀ b).trans_lt hζ)) fun s t x hs ↦ by
          rw [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero]
          exact hJe i s t x ((le_max_left T₀ b).trans hs))
      hJc hu hfloer hE'
  · -- The output end is the end of `∞` read through the identity.
    obtain ⟨b, hb⟩ := hfar .inf (c' := 0) one_ne_zero
    exact exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_atTop hω hKH' hHout
      hHouts hndout he he_inj hde hSZ (T := b) (fun s t hs ↦ by
        simpa only [realChart_zero_add_one_mul, positiveEndChart_mk, Puncture.endSign_inf,
          neg_one_mul, neg_neg] using hb (s, -t) hs) hJe'
      (contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart (T := max T₀ b) hJ
        (fun ζ hζ ↦ hb ζ ((le_max_right T₀ b).trans_lt hζ)) fun s t x hs ↦ by
          rw [realChart_zero_add_one_mul, Puncture.endSign_inf, neg_one_mul]
          exact hJe' s t x ((le_max_left T₀ b).trans hs))
      hJc hu hfloer hE'

end TauCeti.SmoothTwoForm.IsNondegenerate
