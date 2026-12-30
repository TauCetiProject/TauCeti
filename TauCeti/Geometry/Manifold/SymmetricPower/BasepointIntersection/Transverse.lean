/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Order
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Geometry.Manifold.SymmetricPower.Quotient
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Transverse intersections with the basepoint divisor

Near a parameter `w`, let a curve in the symmetric power of a complex curve `α` consist of the
points `g₁ t, …, gₙ t`, moving holomorphically with `t`. It meets the basepoint divisor
`V_z = {z} × Sym^{n-1}(α)` when one of the points passes through `z`. If exactly one point does so
at `w`, and with nonzero velocity, then the intersection order there
(`TauCeti.basepointIntersectionOrder`) is one.

The intersection order is the order of vanishing of a product with one factor `φ z - φ (gₖ t)` for
each point near `z`, where `φ` is a chart of `α`
(`TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`). The factor of the point
passing through `z` has a simple zero, and the other factors do not vanish.

For a holomorphic curve in `Sym^g(Σ)` this identifies the multiplicity `n_z` with the number of
intersections, for every `z` that is a regular value of the moving points.

## Main results

* `TauCeti.basepointIntersectionOrder_eq_one_of_mfderiv_ne_zero`: the intersection order is one.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  Ann. of Math. 159 (2004), Section 2 (the multiplicities `n_z`).
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α] {n : ℕ}
  {g : Fin n → ℂ → α} {w : ℂ} {k₀ : Fin n}

section Factor

variable {V : Set α} {φ : OpenPartialHomeomorph α ℂ} {z : α} {u : ℂ → α}

omit [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α] in
open scoped Classical in
/-- Near a parameter sent into the patch `V`, the factor of a moving point `u` in the local
equation of the divisor of `z` is `φ z - φ ∘ u`. -/
private theorem factor_eventuallyEq (hVo : IsOpen V) (hu : ContinuousAt u w) (huV : u w ∈ V) :
    (fun t ↦ if u t ∈ V then φ z - φ (u t) else 1) =ᶠ[𝓝 w] fun t ↦ φ z - φ (u t) := by
  filter_upwards [hu.preimage_mem_nhds (hVo.mem_nhds huV)] with t ht
  exact ite_eq_left ht

/-- The coordinate of a holomorphically moving point is analytic. -/
private theorem analyticAt_chart_comp (hVo : IsOpen V) (hVφ : V ⊆ φ.source) (hφ : φ ∈ atlas ℂ α)
    (hu : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u t) (huV : u w ∈ V) :
    AnalyticAt ℂ (fun t ↦ φ (u t)) w := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [hu, hu.self_of_nhds.continuousAt.preimage_mem_nhds (hVo.mem_nhds huV)]
    with t ht htV
  exact mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas hφ (hVφ htV)).comp t ht)

open scoped Classical in
/-- The factor of a point moving through `z` with nonzero velocity has a simple zero. -/
private theorem analyticAt_and_analyticOrderAt_factor (hVo : IsOpen V) (hVφ : V ⊆ φ.source)
    (hφ : φ ∈ atlas ℂ α) (hu : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u t) (huV : u w ∈ V)
    (hd : mfderiv 𝓘(ℂ) 𝓘(ℂ) u w ≠ 0) :
    AnalyticAt ℂ (fun t ↦ if u t ∈ V then φ (u w) - φ (u t) else 1) w ∧
      analyticOrderAt (fun t ↦ if u t ∈ V then φ (u w) - φ (u t) else 1) w = 1 := by
  have hev := factor_eventuallyEq (φ := φ) (z := u w) hVo hu.self_of_nhds.continuousAt huV
  have han := analyticAt_chart_comp hVo hVφ hφ hu huV
  refine ⟨(analyticAt_const.sub han).congr hev.symm, ?_⟩
  rw [analyticOrderAt_congr hev]
  refine analyticOrderAt_eq_one_iff.2 ⟨analyticAt_const.sub han, sub_self _, ?_⟩
  rw [deriv_const_sub, neg_ne_zero]
  refine fun h0 ↦ hd (ContinuousLinearMap.ext fun v ↦ ?_)
  -- The differential of the chart is injective, so that of `φ ∘ u` vanishes only with that of `u`.
  refine (mdifferentiable_of_mem_atlas hφ).mfderiv_injective (hVφ huV) ?_
  have hcomp := mfderiv_comp w (mdifferentiableAt_atlas hφ (hVφ huV)) hu.self_of_nhds
  have hzero : fderiv ℂ (φ ∘ u) w = 0 := by
    ext
    simpa [Function.comp_def] using h0
  have hmzero : mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ ∘ u) w = 0 := by
    rw [mfderiv_eq_fderiv, hzero]
    ext
    simp
  exact (DFunLike.congr_fun (hcomp.symm.trans hmzero) v).trans (map_zero _).symm

open scoped Classical in
/-- The factor of a point moving through a point other than `z` is analytic and does not vanish. -/
private theorem analyticAt_and_factor_ne_zero (hVo : IsOpen V) (hzV : z ∈ V) (hVφ : V ⊆ φ.source)
    (hφ : φ ∈ atlas ℂ α) (hu : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u t) (huz : u w ≠ z)
    (hW : ∃ W, IsOpen W ∧ u w ∈ W ∧ (W = V ∨ Disjoint W V)) :
    AnalyticAt ℂ (fun t ↦ if u t ∈ V then φ z - φ (u t) else 1) w ∧
      (if u w ∈ V then φ z - φ (u w) else 1) ≠ 0 := by
  have hcont := hu.self_of_nhds.continuousAt
  by_cases huV : u w ∈ V
  · refine ⟨(analyticAt_const.sub (analyticAt_chart_comp hVo hVφ hφ hu huV)).congr
      (factor_eventuallyEq hVo hcont huV).symm, ?_⟩
    rw [ite_eq_left huV, sub_ne_zero]
    exact fun h ↦ huz (φ.injOn (hVφ huV) (hVφ hzV) h.symm)
  · refine ⟨analyticAt_const.congr (f := fun _ ↦ (1 : ℂ)) ?_, by simp [huV]⟩
    obtain ⟨W, hWo, huW, hWV⟩ := hW
    filter_upwards [hcont.preimage_mem_nhds (hWo.mem_nhds huW)] with t ht
    exact (ite_eq_right
      (Set.disjoint_left.1 (hWV.resolve_left fun h ↦ huV (h ▸ huW)) ht)).symm

end Factor

variable [T2Space α] {f : ℂ → Sym α n}

/-- **Transverse intersections have order one.** Suppose that near `w` the tuple `f t` consists of
the points `g k t`, moving holomorphically. If only one of them, `g k₀`, passes through the point
`z = g k₀ w` at `w`, and it does so with nonzero velocity, then the curve `f` meets the basepoint
divisor of `z` at `w` with intersection order one. The other points of `f w` may coincide. -/
theorem basepointIntersectionOrder_eq_one_of_mfderiv_ne_zero
    (hf : ∀ᶠ t in 𝓝 w, f t = Sym.ofFn fun k ↦ g k t)
    (hg : ∀ k, ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g k) t)
    (hk₀ : ∀ k, g k w = g k₀ w → k = k₀) (hd : mfderiv 𝓘(ℂ) 𝓘(ℂ) (g k₀) w ≠ 0) :
    basepointIntersectionOrder (g k₀ w) f w = 1 := by
  classical
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  rw [basepointIntersectionOrder_congr hf]
  -- The tuple of the points `g k t` depends holomorphically on `t` near `w`.
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1 (eventually_all.2 hg)
  have hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) (fun t ↦ Sym.ofFn fun k ↦ g k t) O :=
    fun t ht ↦ (((Sym.contMDiff_ofFn 1 _).mdifferentiableAt one_ne_zero).comp t
      (mdifferentiableAt_pi_iff.2 (hO t ht))).mdifferentiableWithinAt
  -- The order is that of a product with one factor for each point.
  obtain ⟨V, φ, hVo, hzV, hVφ, hφ, hW, h⟩ :=
    exists_basepointIntersectionOrder_eq_analyticOrderAt_prod
      ((hF w hwO).mdifferentiableAt (hOo.mem_nhds hwO)).continuousAt
      (analyticAt_symChartAt_of_mdifferentiableOn hOo hF hwO) (Sym.mem_ofFn.2 ⟨k₀, rfl⟩)
  have hprod (t : ℂ) : (((Sym.ofFn fun k ↦ g k t : Sym α n) : Multiset α).map
      fun a ↦ if a ∈ V then φ (g k₀ w) - φ a else 1).prod =
        ∏ k, if g k t ∈ V then φ (g k₀ w) - φ (g k t) else 1 := by
    rw [Sym.coe_ofFn, ← Fin.univ_val_map, Multiset.map_map]
    rfl
  -- The factor of `g k₀` has a simple zero, and the others are analytic and do not vanish.
  have hfac₀ := analyticAt_and_analyticOrderAt_factor hVo hVφ hφ (hg k₀) hzV hd
  have hfac (k : Fin n) (hk : k ∈ Finset.univ.erase k₀) :=
    analyticAt_and_factor_ne_zero hVo hzV hVφ hφ (hg k)
      (fun h ↦ Finset.ne_of_mem_erase hk (hk₀ k h)) (hW _ (Sym.mem_ofFn.2 ⟨k, rfl⟩))
  have hrest := Finset.analyticAt_fun_prod (Finset.univ.erase k₀) fun k hk ↦ (hfac k hk).1
  rw [h]
  simp only [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  refine (analyticOrderAt_mul hfac₀.1 hrest).trans ?_
  rw [hfac₀.2, hrest.analyticOrderAt_eq_zero.2
    (Finset.prod_ne_zero_iff.2 fun k hk ↦ (hfac k hk).2), add_zero]

end TauCeti
