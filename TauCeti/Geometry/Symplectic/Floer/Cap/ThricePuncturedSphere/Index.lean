/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere.Class

/-!
# The index of a map of the pair of pants

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`, and `u` a map of the pair of pants
`S = ℂ ∖ {0, 1}` to `M`, continuous on `S`, whose loops along the ends converge to those of
contractible one-periodic orbits `x_q` of Hamiltonians `H_q`. Its **index** is

`ind(u) = 2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`,

read at cap classes `κ_q` of the orbits, where `A_u` is the class of `u` relative to the `κ_q`
(`TauCeti.Floer.pairOfPantsClass`) and `μ` is the grading of capped orbits
(`TauCeti.Floer.CappedOrbit.hamiltonianGrading`). It does not depend on the cap classes. The Floer
equation plays no role in this; for a Floer pair of pants with nondegenerate orbits the index is the
Fredholm index of the linearized operator.

## Main definitions

* `TauCeti.Floer.pairOfPantsIndex`: the index of a map of the pair of pants with contractible
  asymptotic orbits.

## Main results

In the namespace `TauCeti.Floer`:

* `pairOfPantsIndex_congr`: the index depends only on the values of the map on `S`.
* `pairOfPantsIndex_eq_pairOfPantsIndex`: the index does not depend on the cap classes.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of a pair of pants.
-/

public section

noncomputable section

open Filter Function Set Topology AlgebraicTopology HomotopyGroup TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.Floer

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {u u' : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

variable (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hu : ContinuousOn u thricePuncturedSphereReal)
  (hin : ∀ q ≠ .inf, ∀ t : unitInterval,
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
  (hout : ∀ t : unitInterval,
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))

/-- The **index** `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n` of a map `u` of the pair
of pants, continuous on `S`, whose loops along the ends converge to contractible orbits `x_q` of the
Hamiltonians `H_q`, read at cap classes `κ_q` of the orbits. Here `A_u` is the class of `u` relative
to the `κ_q` (`TauCeti.Floer.pairOfPantsClass`) and `2n` is the dimension of the manifold. -/
def pairOfPantsIndex (κ : ∀ q, OrbitCapClass a c (x q)) : ℤ :=
  2 * PeriodGroup.chern _ _ (pairOfPantsClass hu hin hout κ) +
    CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
    CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ -
    (Module.finrank ℝ E / 2 : ℕ)

/-- The defining equation of `TauCeti.Floer.pairOfPantsIndex`. -/
theorem pairOfPantsIndex_def (κ : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsIndex hσ hc hHs hu hin hout κ =
      2 * PeriodGroup.chern _ _ (pairOfPantsClass hu hin hout κ) +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
        CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ -
        (Module.finrank ℝ E / 2 : ℕ) :=
  (rfl)

/-- **The index of a map of the pair of pants depends only on its values on `S`.** -/
theorem pairOfPantsIndex_congr (hu' : ContinuousOn u' thricePuncturedSphereReal)
    (hin' : ∀ q ≠ .inf, ∀ t : unitInterval,
      Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
    (hout' : ∀ t : unitInterval,
      Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))
    (h : EqOn u u' thricePuncturedSphereReal) (κ : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsIndex hσ hc hHs hu hin hout κ = pairOfPantsIndex hσ hc hHs hu' hin' hout' κ := by
  rw [pairOfPantsIndex_def, pairOfPantsIndex_def,
    pairOfPantsClass_congr hu hin hout κ hu' hin' hout' h]

/-- **The index of a map of the pair of pants does not depend on the cap classes.** Changing the cap
class of an orbit changes its grading by twice the first Chern number of the class by which the two
differ, and the class of the map accordingly. -/
theorem pairOfPantsIndex_eq_pairOfPantsIndex (κ κ' : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsIndex hσ hc hHs hu hin hout κ = pairOfPantsIndex hσ hc hHs hu hin hout κ' := by
  have h := congrArg (PeriodGroup.chern _ _)
    (pairOfPantsClass_sub_pairOfPantsClass hu hin hout κ κ')
  have hμ (q : Puncture) : CappedOrbit.hamiltonianGrading hσ hc (hHs q) ⟨x q, κ' q⟩ -
      CappedOrbit.hamiltonianGrading hσ hc (hHs q) ⟨x q, κ q⟩ =
        2 * PeriodGroup.chern _ _ (κ' q -ᵥ κ q) :=
    (CappedOrbit.grading_sub_grading ..).trans (PeriodGroup.degree_apply ..)
  simp only [map_sub, map_add] at h
  rw [pairOfPantsIndex_def, pairOfPantsIndex_def]
  linarith [hμ .zero, hμ .one, hμ .inf]

end TauCeti.Floer
