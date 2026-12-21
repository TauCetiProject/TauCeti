/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Center
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Separation.Basic

/-!
# The limit of the associativity family breaks off a periodic orbit at each end

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
input ends at the moving punctures `c τ i = associativityCenter f τ i`, of scales
`a τ i = associativityScale f τ i`, for the plumbing factor `f = e^{-2πL} / 4`, and output end at
`∞`. In a closed manifold `M`, a sequence of smooth solutions for parameters in a compact window, of
bounded topological energy, has a subsequence whose parameters converge to some `τ₀` and which
converges in `C¹` off a finite set `Z` of bubbling points and the punctures of `τ₀`, to a solution
`v` of the limit datum `K_{τ₀}` of finite energy
(`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves that `v` breaks off a
`1`-periodic orbit at each of its four ends: an orbit of `H i` at the input end `i`, along the
loops `t ↦ v(c τ₀ i + a τ₀ i φ₀(s_n + i t))`, and an orbit of `Hout` at the output end, along the
loops `t ↦ v(φ_∞(-s_n + i t))`, for heights `s_n → ∞`. These are the orbits at which the broken
configurations at the ends of the limit start.

For every `τ` and `L > 2`, the family is the continuation datum `β(s - 1) H_i(t) dt` on the part
`s > 0` of the input end `i` and `β(-s - 1) Hout(t) dt` on the part `s ≤ -1` of the output end
(`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_of_pos`,
`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_inf_of_le`), which is `H_i(t) dt`,
respectively `Hout(t) dt`, beyond the height `2`. So a finite-energy Floer solution of `K_τ` on the
plane minus the punctures of `τ` and a finite set is a finite-energy Floer solution on a sphere
with moving input ends whose data are cylindrical on the ends, and it breaks off an orbit at each
end (`exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_movingEnds`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). The structures need only be uniformly tame over the
compact subsets of the plane minus the punctures and cylindrical on the ends.

**Convergence along the whole end.** When the `1`-periodic orbits of the end Hamiltonians `H i` and
`Hout` are nondegenerate, the end loops of `v` converge to a single orbit along the whole end, not
only along a sequence of heights: the loops `t ↦ v(c τ₀ i + a τ₀ i φ₀(s + i t))` converge as
`s → ∞` to an orbit of `H i`, and the loops `t ↦ v(φ_∞(-s + i t))` to an orbit of `Hout`. For
this the data are taken one degree smoother: the Hamiltonians `C⁴` and the structures `C³` in the
charts of `M`. Then the whole-end theorem for spheres with moving input ends
(`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_movingEnds`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds.Closed`) applies.

**The chains of levels start at the end orbits of the limit.** Along each end, the solutions also
break into a chain of Floer cylinders, whose first orbit is the end orbit of every limit of the
solutions along the end. The limit `v` is such a limit. On the output end this is because the
solutions converge to `v` pointwise off `Z` and the punctures, which the far part of the end
avoids. On an input end the end lift moves with the parameter, and the points
`c τₙ i + a τₙ i φ₀(s)` converge to `c τ₀ i + a τ₀ i φ₀(s)`, which for large `s` lies off `Z` and
the punctures, so the locally uniform convergence and the continuity of `v` there give the limit at
these points. So the chain starts at the orbit to which the end loops of `v` converge
(`tendstoUniformly_and_tendsto_realChart_of_forall_eq_associativity`,
`tendstoUniformly_and_tendsto_endChart_inf_of_forall_eq_associativity`).

The bubbles at the points of `Z` are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Bubble`, and the
convergence of the ends of the sequence to the Floer cylinders breaking off there in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Breaking`. The long-neck
ends `L → ∞` are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_of_floer_associativityPerturbation`: a
  finite-energy Floer solution of a member of the associativity family off finitely many points
  breaks off a periodic orbit at each end.
* `exists_pos_forall_mem_periodicSolutions_tendstoUniformly_subseq_associativityPerturbation`: the
  conclusions of the energy theorem for limits of the associativity family, together with the
  periodic orbits that the limit breaks off at its ends.
* `exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_associativityPerturbation`: a
  finite-energy Floer solution of a member of the associativity family off finitely many points,
  for `C⁴` end Hamiltonians with nondegenerate orbits and structures `C³` in the charts, converges
  along each whole end to a nondegenerate orbit.
* `exists_pos_forall_mem_periodicSolutions_tendstoUniformly_atTop_subseq_associativityPerturbation`:
  the conclusions of the energy theorem for limits of the associativity family, together with the
  convergence of the limit along each whole end to a nondegenerate orbit.
* `tendstoUniformly_and_tendsto_realChart_of_forall_eq_associativity`,
  `tendstoUniformly_and_tendsto_endChart_inf_of_forall_eq_associativity`: the chain of levels
  along an input end, respectively along the output end, of a sequence converging to such a limit
  starts at the end orbit of the limit.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits, and their convergence at nondegenerate orbits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ}
  {Hout G G' : ℝ → M → ℝ} {L : ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Structures uniformly tame over the compact sets of parameters in `C` and domain points off the
punctures are, at a parameter `τ₀ ∈ C`, uniformly tame over the compact subsets of the plane minus
the punctures of `τ₀`. -/
private theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_of_mem (hω : ω.IsNondegenerate)
    {C : Set ℝ} {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ C) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDS : D ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i}) :
    ∃ κ > 0, ∀ z ∈ D, ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤
      hω.symplecticFormAt x w (J τ₀ z x w) := by
  -- The slice `{τ₀} × D` is a compact set of parameters and domain points.
  obtain ⟨κ, hκ, hκQ⟩ := hJc ({τ₀} ×ˢ D) (isCompact_singleton.prod hD) (by
    rintro ⟨τ', z⟩ ⟨hτ', hz⟩
    rw [mem_singleton_iff] at hτ'
    subst hτ'
    exact ⟨hτ₀, hDS hz⟩)
  exact ⟨κ, hκ, fun z hz ↦ hκQ (τ₀, z) ⟨rfl, hz⟩⟩

omit [I.Boundaryless] in
/-- **A Floer solution of the associativity family breaks off an orbit at each end.** Let `ω` be
a nondegenerate two-form on a closed manifold `M`, let `L > 2` and `τ ∈ ℝ`, and let `J(z, x)` be
structures on the sphere with input ends at the punctures `c i = associativityCenter f τ i`, of
scales `a i = associativityScale f τ i` for `f = e^{-2πL} / 4`, which are uniformly tame with
respect to `e` over every compact subset of the plane minus the punctures and cylindrical on the
ends: `J_i(t, x)` beyond `T₀` on the input end `i`, read through its end lift
`z ↦ c i + a i φ₀(z)`, and `J_∞(t, x)` beyond `T₀` on the output end. Let `e : M → F` be an
injective `C¹` map into a finite-dimensional normed space with injective differential, `Z` a
finite set, and `v` a `C¹` map on the plane minus the punctures and `Z`, solving the Floer equation
for `K_τ = associativityPerturbation H Hout G G' L τ` and `J(z, v)` there, with integrable energy
density. Then `v` breaks off a `1`-periodic orbit of `H i` along the loops
`t ↦ v(c i + a i φ₀(s_n + i t))` at each input end `i`, and a `1`-periodic orbit of `Hout` along
the loops `t ↦ v(φ_∞(-s_n + i t))` at the output end, for heights `s_n → ∞`, pointwise in `M` and
uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_of_floer_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hL : 2 < L) (τ : ℝ)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ i s t x, T₀ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ D : Set (ℝ × ℝ), IsCompact D →
      D ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      ∃ κ > 0, ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z))
    (hfloer : ∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) v y).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
          Complex.I) v)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z)) :
    (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
              zero.cylindricalEndLift z) (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
              zero.cylindricalEndLift z) (σ n, t))) atTop (𝓝 (y t))) ∧
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart .inf (-σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart .inf (-σ n, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `max T₀ 2`, the family is `H_i(t) dt` on the input end `i` and `Hout(t) dt`
  -- on the output end, and the structures are the end structures.
  refine hω.exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_movingEnds
    (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ).1 (T₀ := max T₀ 2)
    (fun i z x w hz ↦ associativityPerturbation_cylindricalEndLift_of_two_le hL τ (hH i)
      ((le_max_right _ _).trans hz) x w)
    (fun z x w hz ↦ associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two hL τ hHout
      (by linarith [le_max_right T₀ 2]) x w) hH hHs hHout
    hHouts (fun i s t x hs ↦ hJe i s t x ((le_max_left _ _).trans hs))
    (fun s t x hs ↦ hJe' s t x ((le_max_left _ _).trans hs)) hJc he he_inj hde hv hfloer hE

/-- **A Floer solution of the associativity family converges along each whole end to a
nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `L > 2`
and `τ ∈ ℝ`, and let the Hamiltonians `H i` and `Hout` be period-one and `C⁴`, with all
`1`-periodic orbits of `H i` and of `Hout` nondegenerate. Let `Z` be a finite set, and let `J(z, x)`
be structures `C³` in the charts of `M` over the plane minus `Z` and the punctures
`c i = associativityCenter f τ i`, `f = e^{-2πL} / 4`, uniformly tame with respect to `e` over every
compact subset of it, and cylindrical on the ends: `J_i(t, x)` beyond `T₀` on the input end `i`,
read through its end lift `z ↦ c i + a i φ₀(z)` with `a i = associativityScale f τ i`, and
`J_∞(t, x)` beyond `T₀` on the output end. Let `e : M → F` be an injective `C¹` map into a
finite-dimensional normed space with injective differential, and `v` a `C¹` map on the plane minus
the punctures and `Z`, solving the Floer equation for
`K_τ = associativityPerturbation H Hout G G' L τ` and `J(z, v)` there, with integrable energy
density. Then at each input end `i` the loops
`t ↦ v(c i + a i φ₀(s + i t))` converge as `s → ∞` to a `1`-periodic orbit of `H i`, and at the
output end the loops `t ↦ v(φ_∞(-s + i t))` converge as `s → ∞` to a `1`-periodic orbit of `Hout`,
pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hnd : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (y 0))
    (hndout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0))
    (hL : 2 < L) (τ : ℝ) {Z : Finset (ℝ × ℝ)}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z) ×ˢ (extChartAt I α).target))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ i s t x, T₀ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ Q ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z, IsCompact Q →
      ∃ κ > 0, ∀ z ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z))
    (hfloer : ∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) v y).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
          Complex.I) v)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} \ ↑Z)) :
    (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (y t))) ∧
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `max T₀ 2`, the family is `H_i(t) dt` on the input end `i` and `Hout(t) dt`
  -- on the output end, and the structures are the end structures.
  refine hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_movingEnds
    (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ).1 (T₀ := max T₀ 2)
    (fun i z x w hz ↦ associativityPerturbation_cylindricalEndLift_of_two_le hL τ (hH i)
      ((le_max_right _ _).trans hz) x w)
    (fun z x w hz ↦ associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two hL τ hHout
      (by linarith [le_max_right T₀ 2]) x w) hH
    hHs hHout hHouts hnd hndout hJ (fun i s t x hs ↦ hJe i s t x ((le_max_left _ _).trans hs))
    (fun s t x hs ↦ hJe' s t x ((le_max_left _ _).trans hs)) hJc he he_inj hde hv hfloer hE

/-- **The limit of the associativity family breaks off a periodic orbit at each end.** Under the
hypotheses of the energy theorem for the associativity family in a closed manifold
(`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`),
and for `e` with injective differential into a finite-dimensional normed space, there is a threshold
`δ > 0` such that every sequence of solutions as there has a subsequence with all the conclusions
of that theorem, whose limit `v` at the limit parameter `τ₀` also breaks off a `1`-periodic orbit
of `H i` at each input end `i` and of `Hout` at the output end: there are heights `s_n → ∞` such
that the loops `t ↦ v(c τ₀ i + a τ₀ i φ₀(s_n + i t))`, respectively `t ↦ v(φ_∞(-s_n + i t))`,
converge to the orbit, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_mem_periodicSolutions_tendstoUniformly_subseq_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) {B : Fin 3 → ℝ}
    {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
    (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
      ⦃xout : ℕ → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x k i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∩
            v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v)
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
            ω.floerEnergyDensity
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
              Complex.I) v y))) ∧
        (∫ y in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y) + ∑ z ∈ Z, m z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                  zero.cylindricalEndLift z) (σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                  zero.cylindricalEndLift z) (σ n, t))) atTop (𝓝 (y t))) ∧
        ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart .inf (-σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart .inf (-σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation
      hH hHs hHout hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc hJe hJe' he
      he_inj
  refine ⟨δ, hδ, fun τ u x xout A hτC hu hfl hx hxout hint' hA ↦ ?_⟩
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hder, hvfl, hvint, hm, hmass,
    hEv⟩ := h hτC hu hfl hx hxout hint' hA
  refine ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hder, hvfl, hvint, hm, hmass,
    hEv, ?_⟩
  -- The structures at `τ₀` are uniformly tame over the compact subsets of the plane minus the
  -- punctures of `τ₀`, read as compact subsets of the parameter and the domain.
  exact exists_mem_periodicSolutions_tendstoUniformly_of_floer_associativityPerturbation hω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) (by linarith) τ₀
    (hJe τ₀ hτ₀) (hJe' τ₀ hτ₀)
    (fun D hD hDS ↦ exists_pos_forall_mul_norm_mvfderiv_sq_le_of_mem hω hJc hτ₀ hD hDS) he he_inj
    hde hv hvfl hvint

/-- **The limit of the associativity family converges along each whole end to a nondegenerate
orbit.** Under the hypotheses of
`exists_pos_forall_mem_periodicSolutions_tendstoUniformly_subseq_associativityPerturbation`, with
the Hamiltonians `H i` and `Hout` of class `C⁴`, the structures `C³` in the charts of `M`
jointly in the parameter and the domain point, and every `1`-periodic orbit of every `H i` and of
`Hout` nondegenerate, there is a threshold `δ > 0` such that every sequence of solutions as there
has a subsequence with all the conclusions of the energy theorem for the family
(`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation`),
whose limit `v` at the limit parameter `τ₀` converges along each whole end to a single orbit: the
loops `t ↦ v(c τ₀ i + a τ₀ i φ₀(s + i t))` converge as `s → ∞` to a `1`-periodic orbit of `H i` at
each input end `i`, and the loops `t ↦ v(φ_∞(-s + i t))` to a `1`-periodic orbit of `Hout` at the
output end, pointwise in `M` and uniformly after applying `e`. So the limit configuration has
well-defined asymptotic orbits at its four ends, as the broken configurations of Gromov–Floer
compactness require. -/
theorem
    exists_pos_forall_mem_periodicSolutions_tendstoUniformly_atTop_subseq_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) {B : Fin 3 → ℝ}
    {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
    (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    (hJc : ∀ Q : Set (ℝ × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (y 0))
    (hndout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0)) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Fin 3 → ℝ → M⦄
      ⦃xout : ℕ → ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      (∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k i t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i}) →
      (∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x k i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∩
            v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v)
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i},
            ω.floerEnergyDensity
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L (τ (φ n))
                (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
              Complex.I) v y))) ∧
        (∫ y in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y) + ∑ z ∈ Z, m z ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) ∧
        (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i *
                zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (y t))) ∧
        ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_associativityPerturbation
      hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG hGs hG' hG's
      hB hBout hBG hBG' hL hC hW hCW
      (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun τ u x xout A hτC hu hfl hx hxout hint' hA ↦ ?_⟩
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hder, hvfl, hvint, hm, hmass,
    hEv⟩ := h hτC hu hfl hx hxout hint' hA
  refine ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hder, hvfl, hvint, hm, hmass,
    hEv, ?_⟩
  -- The structures at `τ₀` are `C³` in the charts over the plane minus the punctures of `τ₀`, and
  -- uniformly tame over its compact subsets, read as compact subsets of the parameter and the
  -- domain.
  have hJ₀ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J τ₀))
      (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z) ×ˢ
          (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun q hq ↦ ⟨hCW τ₀ hτ₀ _ hq.1.1, hq.2⟩
  exact exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_associativityPerturbation hω hH
    hHs hHout hHouts hnd hndout (by linarith) τ₀ hJ₀ (hJe τ₀ hτ₀) (hJe' τ₀ hτ₀)
    (fun Q hQS hQ ↦ exists_pos_forall_mul_norm_mvfderiv_sq_le_of_mem hω hJc hτ₀ hQ fun _ hz ↦
      (hQS hz).1) he he_inj hde hv hvfl hvint

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The ends of the solutions at moving end lifts converge to the limit.** Let parameters `τₙ`
converge to `τ₀`, and let maps `uₙ` converge to `v`, locally uniformly after applying `e`, on the
plane minus the punctures of `τ₀` and a finite set `Z` of points off those punctures, with `v`
continuous there. Then for every large `s` the points `uₙ(c τₙ i + a τₙ i φ₀(s))` of the input end
`i` at the parameters `τₙ` converge, after applying `e`, to the point `v(c τ₀ i + a τ₀ i φ₀(s))` of
the input end `i` at `τ₀`: those points of the end at `τ₀` lie off the punctures and off `Z`, and
the points at `τₙ` converge to them. -/
private theorem eventually_tendsto_realChart_associativity (hL : 0 ≤ L) (he : Continuous e)
    {τ : ℕ → ℝ} {τ₀ : ℝ} (hτ : Tendsto τ atTop (𝓝 τ₀)) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)}
    (hZ : ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i})
    (hv : ContinuousOn v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z)) (i : Fin 3) :
    ∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (realChart (fun z ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ n) i * zero.cylindricalEndLift z)
          (s, 0)))) atTop (𝓝 (e (v (realChart (fun z ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
          (s, 0))))) := by
  set f := Real.exp (-(2 * π * L)) / 4
  set S := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter f τ₀ i}
  have hSZ : IsOpen (S \ ↑Z) :=
    (isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) hL τ₀
  -- As `s → ∞`, the point of the end at `τ₀` tends to the center `c τ₀ i`, which is not in `Z`.
  have hc : Tendsto (fun s : ℝ ↦ realChart (fun w ↦ associativityCenter f τ₀ i +
      associativityScale f τ₀ i * w) (endChart .zero (s, 0))) atTop
      (𝓝 (equivRealProdCLM (associativityCenter f τ₀ i))) := by
    have h := ((TauCeti.Complex.contDiff_realChart (n := 0)
      (f := fun w ↦ associativityCenter f τ₀ i + associativityScale f τ₀ i * w)
      (by fun_prop)).continuous.tendsto _).comp
        ((tendsto_endChart_atTop_prod_top zero).comp
          (tendsto_id.prodMk (tendsto_top (f := fun _ : ℝ ↦ (0 : ℝ)))))
    rwa [endCenter_zero, TauCeti.Complex.realChart_apply, equivRealProdCLM.symm_apply_apply,
      mul_zero, add_zero] at h
  have hcZ : equivRealProdCLM (associativityCenter f τ₀ i) ∉ (Z : Set (ℝ × ℝ)) := fun h ↦
    hZ h i (equivRealProdCLM.symm_apply_apply _)
  have hcτ := ((continuous_apply i).comp
    (contDiff_associativityCenter (n := 0) f).continuous).tendsto τ₀
  have haτ := ((continuous_apply i).comp
    (contDiff_associativityScale (n := 0) f).continuous).tendsto τ₀
  filter_upwards [eventually_gt_atTop 0,
    hc.eventually (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hcZ)] with s hs hsZ
  rw [realChart_add_mul_endChart_zero] at hsZ
  have hp : realChart (fun z ↦ associativityCenter f τ₀ i +
      associativityScale f τ₀ i * zero.cylindricalEndLift z) (s, 0) ∈ S \ ↑Z :=
    ⟨equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i) hs, hsZ⟩
  -- The points of the ends at `τₙ` converge to the point at `τ₀`, since the centers and scales
  -- of the end lifts converge.
  have h := (TauCeti.Complex.tendsto_realChart_add_mul (hcτ.comp hτ) (haτ.comp hτ)
    (endChart .zero (s, 0))).comp (tendsto_id.prodMk tendsto_const_nhds)
  simp only [comp_def, id, realChart_add_mul_endChart_zero] at h
  refine hconv.tendsto_comp ((he.comp_continuousOn hv) _ hp) hp ?_
  rwa [hSZ.nhdsWithin_eq hp]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain along an input end starts at the end orbit of the limit.** Let parameters `τₙ`
converge to `τ₀`, and let maps `uₙ` converge to `v`, locally uniformly after applying `e`, off the
punctures of `τ₀` and a finite set `Z` of points off those punctures, with `v` continuous there.
Let the loops `t ↦ v(c τ₀ i + a τ₀ i φ₀(s + i t))` converge to some one-periodic orbit of `H_i`,
pointwise in `M` and uniformly after applying `e`. Let `γ₀` be equal to every one-periodic orbit of
`H_i` that is the end orbit of a limit `g` of the `uₙ` at the points `c τₙ i + a τₙ i φ₀(s)` of the
input end `i` at the parameters `τₙ`, measured through `e`, as the first orbit of the chain of
levels along the input end `i` is. Then the loops of `v` along the input end `i` at `τ₀` converge
to `γ₀`. -/
theorem tendstoUniformly_and_tendsto_realChart_of_forall_eq_associativity (hL : 0 ≤ L)
    (he : Continuous e) {τ : ℕ → ℝ} {τ₀ : ℝ} (hτ : Tendsto τ atTop (𝓝 τ₀))
    {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    (hZ : ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i})
    (hv : ContinuousOn v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z)) (i : Fin 3)
    (hend : ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
            (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
            (s, t))) atTop (𝓝 (y t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (realChart (fun w ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ n) i * zero.cylindricalEndLift w)
            (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
      ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (realChart (fun z ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
          (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift z)
            (s, t))) atTop (𝓝 (γ₀ t)) := by
  obtain ⟨y, hy, hyu, hyp⟩ := hend
  -- The limit `v`, read along the end at `τ₀`, is a limit of the `uₙ` along the ends at `τₙ`.
  obtain rfl : γ₀ = y := hbase (g := fun z ↦ v (realChart (fun w ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ₀ i * zero.cylindricalEndLift w) z))
    (eventually_tendsto_realChart_associativity hL he hτ hZ hv hconv i) hy
    ((he.tendsto _).comp (hyp 0))
  exact ⟨hyu, hyp⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain along the output end starts at the end orbit of the limit, run backwards.** Let
maps `uₙ` converge to `v` pointwise off the punctures of `τ₀` and a finite set `Z`, and let the
points `φ_∞(-s, t)` far out on the output end lie off the punctures of `τ₀`. Let the loops
`t ↦ v(φ_∞(-s, t))` converge to some one-periodic orbit `y` of `Hout`, pointwise in `M` and
uniformly after applying `e`. Let `γ₀` be equal to every one-periodic orbit of `-Hout(-t)` that
is the end orbit of a limit `g` of the `uₙ` at the points `φ_∞(-s, 0)`, measured through `e`, as
the first orbit of the chain of levels along the output end is. Then the loops
`t ↦ v(φ_∞(-s, -t))` converge to `γ₀`, which is `t ↦ y(-t)`. -/
theorem tendstoUniformly_and_tendsto_endChart_inf_of_forall_eq_associativity (he : Continuous e)
    {τ₀ : ℝ} {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} \ ↑Z,
      Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    {b : ℝ} (hS : ∀ s t, b < s → endChart .inf (-s, t) ∈ {z : ℝ × ℝ | ∀ i,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i})
    (hend : ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart .inf (-(s, 0))))) atTop
        (𝓝 (e (g (s, 0))))) →
      ∀ ⦃x : ℝ → M⦄,
      x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (endChart .inf (-(s, t))))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-(s, t)))) atTop (𝓝 (γ₀ t)) := by
  obtain ⟨y, hy, hyu, hyp⟩ := hend
  -- Run backwards, `y` is an orbit of `-Hout(-t)`.
  have hyr : (fun t ↦ y (-t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 :=
    (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω fun t y ↦ -Hout (-t) y).2
      (by simpa only [neg_neg] using hy)
  -- Far out along the output end, the points lie off the punctures of `τ₀` and off `Z`, where the
  -- `uₙ` converge to `v`.
  obtain ⟨a, ha, U, -, hUZ, -, hU⟩ := exists_isOpen_subset_sdiff_forall_lt inf Z b
  obtain rfl : γ₀ = fun t ↦ y (-t) := by
    refine hbase (g := fun ζ ↦ v (endChart .inf (-ζ))) ?_ hyr ?_
    · filter_upwards [eventually_gt_atTop a] with s hs
      have hsZ := (hUZ (hU (s, 0) hs)).2
      rw [positiveEndChart_inf] at hsZ
      rw [Prod.neg_mk]
      exact (he.tendsto _).comp (hpt _ ⟨hS s _ (by linarith), hsZ⟩)
    · simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using (he.tendsto _).comp (hyp 0)
  exact ⟨by simpa only [Prod.neg_mk, Function.comp_def] using hyu.comp fun t : ℝ ↦ -t,
    fun t ↦ by simpa only [Prod.neg_mk] using hyp (-t)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
