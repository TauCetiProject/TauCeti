/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Order
import TauCeti.Analysis.Analytic.Order
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Geometry.Manifold.SymmetricPower.Quotient
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The intersection order of a tuple of moving points with the basepoint divisor

Near a parameter `w`, let a curve in the symmetric power of a complex curve `α` consist of the
points `g₁ t, …, gₙ t`, moving holomorphically with `t`. It meets the basepoint divisor
`V_z = {z} × Sym^{n-1}(α)` when one of the points passes through `z`. If none of the points passing
through `z` at `w` is constant near `w`, the intersection order at `w`
(`TauCeti.basepointIntersectionOrder`) is the sum of the local multiplicities at `w` of the points
`gₖ` passing through `z` there. In particular it is one if exactly one point passes through `z` at
`w`, and with nonzero velocity.

The intersection order is the order of vanishing of a product with one factor `φ z - φ (gₖ t)` for
each point near `z`, where `φ` is a chart of `α`
(`TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`). The factor of a point passing
through `z` and not constant near `w` vanishes to the local multiplicity of that point
(`TauCeti.localMultiplicity_basepointDivisorFactor_comp`), and the other factors do not vanish.

For a holomorphic curve in `Sym^g(Σ)` with finitely many intersections with `V_z`, this identifies
the multiplicity `n_z` with the number of these intersections if, at each of them, exactly one of
the moving points passes through `z`, and with nonzero velocity.

## Main results

* `TauCeti.basepointIntersectionOrder_eq_sum_localMultiplicity`: if none of the points passing
  through `z` is constant near `w`, the intersection order is the sum of their local multiplicities.
* `TauCeti.basepointIntersectionOrder_eq_localMultiplicity`: the case of a single such point, not
  constant near `w`.
* `TauCeti.basepointIntersectionOrder_eq_one_of_mfderiv_ne_zero`: if it also has nonzero velocity,
  the intersection order is one.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  Ann. of Math. 159 (2004), Section 2 (the multiplicities `n_z`).
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α] {n : ℕ}
  {w : ℂ} {z : α}

/-- The factor of a holomorphically moving point is analytic. If the point passes through `z` at `w`
and is not constant near `w`, then the factor vanishes there to the local multiplicity of the point;
if it does not pass through `z`, then the factor does not vanish. -/
private theorem analyticAt_and_analyticOrderAt_factor {V : Set α} {φ : OpenPartialHomeomorph α ℂ}
    {u : ℂ → α} (hVo : IsOpen V) (hzV : z ∈ V) (hVφ : V ⊆ φ.source) (hφ : φ ∈ atlas ℂ α)
    (hu : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u t)
    (hW : ∃ W, IsOpen W ∧ u w ∈ W ∧ (W = V ∨ Disjoint W V)) :
    AnalyticAt ℂ (fun t ↦ basepointDivisorFactor V φ z (u t)) w ∧
      (u w = z → ¬ EventuallyConst u (𝓝 w) →
        analyticOrderAt (fun t ↦ basepointDivisorFactor V φ z (u t)) w =
          RiemannSurface.localMultiplicity u w) ∧
      (u w ≠ z → analyticOrderAt (fun t ↦ basepointDivisorFactor V φ z (u t)) w = 0) := by
  have han : AnalyticAt ℂ (fun t ↦ basepointDivisorFactor V φ z (u t)) w :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 <|
      (eventually_mdifferentiableAt_basepointDivisorFactor_comp hVo hVφ hφ hu hW).mono
        fun _ ↦ mdifferentiableAt_iff_differentiableAt.1
  refine ⟨han, fun huz hne ↦ ?_, fun huz ↦
    han.analyticOrderAt_eq_zero.2 (mt (basepointDivisorFactor_eq_zero_iff hzV hVφ).1 huz)⟩
  have hmult := localMultiplicity_basepointDivisorFactor_comp hVo hzV hVφ hφ hu huz
  rw [RiemannSurface.localMultiplicity_eq_analyticOrderNatAt_sub] at hmult
  simp only [(basepointDivisorFactor_eq_zero_iff hzV hVφ).2 huz, sub_zero] at hmult
  -- `analyticOrderNatAt` is the `toNat` of `analyticOrderAt`, and the order is finite, as the local
  -- multiplicity of `u` is not zero.
  rw [analyticOrderNatAt] at hmult
  refine (ENat.toNat_eq_iff fun h0 ↦ hne ?_).1 hmult
  exact (RiemannSurface.localMultiplicity_eq_zero_iff hu).1 h0

variable [T2Space α] {f : ℂ → Sym α n} {g : Fin n → ℂ → α}

open Classical in
/-- **The intersection order of a tuple of moving points.** Suppose that near `w` the tuple `f t`
consists of the points `g k t`, moving holomorphically, and that none of the points passing through
`z` at `w` is constant near `w`. Then the curve `f` meets the basepoint divisor of `z` at `w` to the
sum of the local multiplicities at `w` of the points passing through `z`. -/
theorem basepointIntersectionOrder_eq_sum_localMultiplicity
    (hf : ∀ᶠ t in 𝓝 w, f t = Sym.ofFn fun k ↦ g k t)
    (hg : ∀ k, ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g k) t)
    (hne : ∀ k, g k w = z → ¬ EventuallyConst (g k) (𝓝 w)) :
    basepointIntersectionOrder z f w =
      ∑ k with g k w = z, (RiemannSurface.localMultiplicity (g k) w : ℕ∞) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  rw [basepointIntersectionOrder_congr hf]
  by_cases hz : z ∈ Sym.ofFn fun k ↦ g k w
  swap
  · -- Off the divisor no point passes through `z`.
    rw [basepointIntersectionOrder_eq_zero_of_notMem (mt Sym.mem_basepointDivisor.1 hz),
      Finset.sum_eq_zero fun k hk ↦
        absurd (Sym.mem_ofFn.2 ⟨k, (Finset.mem_filter.1 hk).2⟩) hz]
  -- The tuple of the points `g k t` depends holomorphically on `t` near `w`.
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1 (eventually_all.2 hg)
  have hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) (fun t ↦ Sym.ofFn fun k ↦ g k t) O :=
    fun t ht ↦ (((Sym.contMDiff_ofFn 1 _).mdifferentiableAt one_ne_zero).comp t
      (mdifferentiableAt_pi_iff.2 (hO t ht))).mdifferentiableWithinAt
  -- The order is that of a product with one factor for each point.
  obtain ⟨V, φ, hVo, hzV, hVφ, hφ, hW, h⟩ :=
    exists_basepointIntersectionOrder_eq_analyticOrderAt_prod
      ((hF w hwO).mdifferentiableAt (hOo.mem_nhds hwO)).continuousAt
      (analyticAt_symChartAt_of_mdifferentiableOn hOo hF hwO) hz
  have hprod : (fun t ↦ (((Sym.ofFn fun k ↦ g k t : Sym α n) : Multiset α).map
      (basepointDivisorFactor V φ z)).prod) =
        ∏ k, fun t ↦ basepointDivisorFactor V φ z (g k t) := by
    funext t
    rw [Sym.coe_ofFn, ← Fin.univ_val_map, Multiset.map_map, Finset.prod_apply,
      Finset.prod_eq_multiset_prod, Function.comp_def]
  have hfac (k : Fin n) := analyticAt_and_analyticOrderAt_factor hVo hzV hVφ hφ (hg k)
    (hW _ (Sym.mem_ofFn.2 ⟨k, rfl⟩))
  rw [h, hprod, analyticOrderAt_prod fun k _ ↦ (hfac k).1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · exact (hfac k).2.1 hk (hne k hk)
  · exact (hfac k).2.2 hk

variable {k₀ : Fin n}

/-- **The intersection order of a single point passing through `z`.** Suppose that near `w` the
tuple `f t` consists of the points `g k t`, moving holomorphically. If only one of them, `g k₀`,
passes through the point `z = g k₀ w` at `w`, and it is not constant near `w`, then the curve `f`
meets the basepoint divisor of `z` at `w` to the local multiplicity of `g k₀`. The other points of
`f w` may coincide. -/
theorem basepointIntersectionOrder_eq_localMultiplicity
    (hf : ∀ᶠ t in 𝓝 w, f t = Sym.ofFn fun k ↦ g k t)
    (hg : ∀ k, ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g k) t)
    (hk₀ : ∀ k, g k w = g k₀ w → k = k₀) (hne : ¬ EventuallyConst (g k₀) (𝓝 w)) :
    basepointIntersectionOrder (g k₀ w) f w = RiemannSurface.localMultiplicity (g k₀) w := by
  -- Only the term of `k₀` survives in the sum over the points passing through `g k₀ w`.
  rw [basepointIntersectionOrder_eq_sum_localMultiplicity hf hg fun k hk ↦ hk₀ k hk ▸ hne,
    Finset.sum_filter, Finset.sum_eq_single k₀ (fun k _ hk ↦ ite_eq_right (mt (hk₀ k) hk))
      (fun h ↦ absurd (Finset.mem_univ k₀) h), ite_eq_left rfl]

/-- **Transverse intersections have order one.** Suppose that near `w` the tuple `f t` consists of
the points `g k t`, moving holomorphically. If only one of them, `g k₀`, passes through the point
`z = g k₀ w` at `w`, and it does so with nonzero velocity, then the curve `f` meets the basepoint
divisor of `z` at `w` with intersection order one. The other points of `f w` may coincide. -/
theorem basepointIntersectionOrder_eq_one_of_mfderiv_ne_zero
    (hf : ∀ᶠ t in 𝓝 w, f t = Sym.ofFn fun k ↦ g k t)
    (hg : ∀ k, ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g k) t)
    (hk₀ : ∀ k, g k w = g k₀ w → k = k₀) (hd : mfderiv 𝓘(ℂ) 𝓘(ℂ) (g k₀) w ≠ 0) :
    basepointIntersectionOrder (g k₀ w) f w = 1 := by
  -- The tangent spaces of `ℂ` and `α` are `ℂ` by definition, so the differential is a linear
  -- functional, which is surjective as it is not zero.
  have hmult : RiemannSurface.localMultiplicity (g k₀) w = 1 :=
    (RiemannSurface.localMultiplicity_eq_one_iff_isRegularPoint (hg k₀)).2 <|
      isRegularPoint_iff.2 (ContinuousLinearMap.surjective_iff_ne_zero (R := ℂ) (M := ℂ) |>.2 hd)
  rw [basepointIntersectionOrder_eq_localMultiplicity hf hg hk₀ fun h ↦ ?_, hmult, Nat.cast_one]
  exact one_ne_zero
    (hmult.symm.trans (RiemannSurface.localMultiplicity_eq_zero_of_eventuallyConst h))

end TauCeti
