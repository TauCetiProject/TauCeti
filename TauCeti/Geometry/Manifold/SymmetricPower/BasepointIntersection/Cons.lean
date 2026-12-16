/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Geometry.Manifold.SymmetricPower.Quotient

/-!
# The basepoint multiplicity of a curve with one moving point

Let `α` be a Hausdorff complex curve, `s` an unordered `n`-tuple of points of `α` and
`g : ℂ → α` a holomorphic curve. The curve `t ↦ g t ::ₛ s` in `Sym α (n + 1)` moves one point
and keeps the others fixed at `s`. This is the shape of the holomorphic disc of an embedded bigon
in a Heegaard diagram (`TauCeti.exists_contMDiffOn_bijOn_cons_image_strip`), whose constant
coordinates are intersection points of the remaining attaching curves.

For a point `z` outside `s`, such as a basepoint off the attaching curves, the curve meets the
basepoint divisor `V_z` exactly when `g` passes through `z`, and, where `g` is not constant, it
does so to the local multiplicity of `g` (`TauCeti.basepointIntersectionOrder_cons_left`): the
order to which `g` meets `z`, read in any holomorphic chart of `α` at `z`. Summing, the
multiplicity `n_z` of `t ↦ g t ::ₛ s` on a parameter domain `U` counts the preimages of `z` under
`g` in `U` with their multiplicities (`TauCeti.basepointIntersectionNumber_cons_left`). For an
injective `g` it is `1` if `z ∈ g '' U` and `0` otherwise
(`TauCeti.basepointIntersectionNumber_cons_left_eq_one`,
`TauCeti.basepointIntersectionNumber_cons_left_eq_zero`). So the domain of such a disc, read
through its basepoint multiplicities, is the image of `g` with multiplicity one.

## Main declarations

* `TauCeti.basepointIntersectionOrder_cons_left`: the intersection order of `t ↦ g t ::ₛ s` with
  `V_z` at a parameter `w` with `g w = z ∉ s`, for `g` not constant near `w`, is the local
  multiplicity of `g` at `w`.
* `TauCeti.basepointIntersectionNumber_cons_left`: the intersection number on `U` is the sum of
  the local multiplicities of `g` over the preimages of `z` in `U`.
* `TauCeti.basepointIntersectionNumber_cons_left_eq_one` and
  `TauCeti.basepointIntersectionNumber_cons_left_eq_zero`: for `g` injective on `U`, it is the
  indicator of `g '' U` at `z`; the vanishing for `z ∉ g '' U` needs no injectivity.

## Implementation notes

The order is computed in the chosen elementary-symmetric chart at `g w ::ₛ s`. There the divisor is
the zero set of the monic polynomial of the block of coordinates of the patch containing `z`,
evaluated at `z`. On a tuple of the chart this value is the product of the differences between `z`
and the points of the tuple in that patch, read in its chart
(`TauCeti.pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_prod`), and the fixed points of `s` in
the patch contribute a nonzero constant factor.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (the multiplicity `n_z` and the
  domain of a Whitney disc).
* S. Sarkar and J. Wang, *An algorithmic way to compute Heegaard Floer homologies*,
  Ann. of Math. **171** (2010), 1213–1236, §3 (empty embedded bigons and rectangles).
-/

public section

open Filter IsManifold Set
open scoped Manifold Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] {n : ℕ}
  {z : α} {s : Sym α n} {g : ℂ → α} {w : ℂ}

variable [IsManifold 𝓘(ℂ) 1 α]

/-- A curve with one moving point, holomorphic near `w`, is continuous at `w` and has analytic
coordinates at `w` in the chosen elementary-symmetric chart at `g w ::ₛ s`. -/
private theorem continuousAt_cons_left_and_analyticAt_symChartAt
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) :
    ContinuousAt (fun t => g t ::ₛ s) w ∧
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (g w ::ₛ s) (g t ::ₛ s)) w := by
  obtain ⟨U, hUg, hUo, hwU⟩ := eventually_nhds_iff.1 hg
  have hvd : letI := symChartedSpace (K := ℂ) (α := α) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (fun t => (g t ::ₛ s : Sym α (n + 1))) U := by
    let := symChartedSpace (K := ℂ) (α := α) (n := n + 1)
    exact fun t ht => ((((Sym.contMDiff_cons_left 1 s).mdifferentiable one_ne_zero) (g t)).comp
      t (hUg t ht)).mdifferentiableWithinAt
  refine ⟨?_, analyticAt_symChartAt_of_mdifferentiableOn hUo hvd hwU⟩
  let := symChartedSpace (K := ℂ) (α := α) (n := n + 1)
  exact hvd.continuousOn.continuousAt (hUo.mem_nhds hwU)

/-- The intersection order of a curve `t ↦ g t ::ₛ s` with `V_{g w}` at `w`, for `g w ∉ s`, is
the order of vanishing of `φ ∘ g - φ (g w)` for the chart `φ` of the patch around `g w` in the
chosen elementary-symmetric chart at `g w ::ₛ s`. -/
private theorem exists_basepointIntersectionOrder_cons_left_eq (hzs : g w ∉ s)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) :
    ∃ φ ∈ maximalAtlas 𝓘(ℂ) 1 α, g w ∈ φ.source ∧
      basepointIntersectionOrder (g w) (fun t => g t ::ₛ s) w =
        analyticOrderAt (fun t => φ (g t) - φ (g w)) w := by
  classical
  have hgc : ContinuousAt g w := hg.self_of_nhds.continuousAt
  obtain ⟨hv, ha⟩ := continuousAt_cons_left_and_analyticAt_symChartAt (s := s) hg
  -- the chosen chart is an explicit elementary-symmetric chart, with `g w` in its patch `V j`
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, ε, hp, hC⟩ := symChartAt_spec (K := ℂ) (g w ::ₛ s)
  have hsrc : g w ::ₛ s ∈ (symChartAt (K := ℂ) (g w ::ₛ s)).source := mem_symChartAt_source _
  obtain ⟨j, hj⟩ : ∃ j, g w ∈ V j := by
    rw [hC, symOpenPartialHomeomorph_source] at hsrc
    obtain ⟨p, hp'⟩ := hsrc
    exact Sym.exists_mem_of_mem_sumSubtype (p := p) (by rw [hp']; exact Sym.mem_cons_self _ _)
  set φ := chartAt ℂ (j : α)
  have hzφ : g w ∈ φ.source := hVsub j hj
  refine ⟨φ, chart_mem_maximalAtlas _, hzφ, ?_⟩
  -- the divisor is `ℓ = b` in the chart, where `ℓ - b` evaluates the monic polynomial of the
  -- `j`-th block of coordinates at `φ (g w)`
  let ℓ : (Fin (n + 1) → ℂ) →L[ℂ] ℂ :=
    ∑ k : Fin (m j), φ (g w) ^ (k : ℕ) • ContinuousLinearMap.proj (ε ⟨j, k⟩)
  have hℓ (c : Fin (n + 1) → ℂ) : ℓ c = ∑ k : Fin (m j), c (ε ⟨j, k⟩) * φ (g w) ^ (k : ℕ) := by
    simp [ℓ, mul_comm]
  have hℓz : ∀ x ∈ (symChartAt (K := ℂ) (g w ::ₛ s)).source, x ∈ Sym.basepointDivisor (g w) ↔
      ℓ (symChartAt (K := ℂ) (g w ::ₛ s) x) = -φ (g w) ^ m j := fun x hx => by
    rw [hC] at hx ⊢
    rw [mem_iff_pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_zero _ V m hm hVo hVsub hVdisj ε
      hp hj hx, hℓ, add_comm, add_eq_zero_iff_eq_neg]
  rw [basepointIntersectionOrder_eq_analyticOrderAt_sub hv hsrc ha hℓz]
  -- the points of `s` in `V j` contribute the constant factor `P`, which is nonzero as `g w ∉ s`
  set P : ℂ := (((s : Multiset α).filter (· ∈ V j)).map fun y => φ (g w) - φ y).prod with hP
  have hP0 : P ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 h
    obtain ⟨hys, hyV⟩ := Multiset.mem_filter.1 hy
    exact hzs (φ.injOn hzφ (hVsub j hyV) (sub_eq_zero.1 hy0) ▸ Sym.mem_coe.1 hys)
  have heq : (fun t => ℓ (symChartAt (K := ℂ) (g w ::ₛ s) (g t ::ₛ s)) - -φ (g w) ^ m j) =ᶠ[𝓝 w]
      fun t => (φ (g t) - φ (g w)) * -P := by
    filter_upwards [hv.preimage_mem_nhds ((symChartAt (K := ℂ) (g w ::ₛ s)).open_source.mem_nhds
      (mem_symChartAt_source _)), hgc.preimage_mem_nhds ((hVo j).mem_nhds hj)] with t ht htV
    rw [mem_preimage, hC] at ht
    rw [hC, sub_neg_eq_add, hℓ, add_comm, pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_prod _ V
      m hm hVo hVsub hVdisj ε hp j _ ht, Sym.coe_cons,
      Multiset.filter_cons_of_pos _ (show g t ∈ V j from htV), Multiset.map_cons,
      Multiset.prod_cons, hP]
    ring
  have hFa : AnalyticAt ℂ (fun t => φ (g t)) w := by
    simpa [chartAt_self_eq] using analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas w)
      (chart_mem_maximalAtlas (j : α)) (mem_chart_source ℂ w) hzφ hg
  have hFs : AnalyticAt ℂ (fun t => φ (g t) - φ (g w)) w := hFa.sub analyticAt_const
  rw [analyticOrderAt_congr heq, analyticOrderAt_fun_mul_const hFs]
  simp only [neg_eq_zero, hP0, ↓reduceIte]

/-- **The intersection order of a curve with one moving point.** Let `g : ℂ → α` be holomorphic
near `w` and not constant near `w`, with `g w = z`, and let `s` be an unordered tuple not
containing `z`. Then the curve `t ↦ g t ::ₛ s` meets the basepoint divisor `V_z` at `w` to the
local multiplicity of `g` at `w`. -/
theorem basepointIntersectionOrder_cons_left (hzs : z ∉ s) (hgw : g w = z)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => g t ::ₛ s) w = RiemannSurface.localMultiplicity g w := by
  subst hgw
  have : Nonempty α := ⟨g w⟩
  obtain ⟨φ, hφ, hzφ, h⟩ := exists_basepointIntersectionOrder_cons_left_eq hzs hg
  -- the order is finite, as `g` is not constant near `w`
  have htop : analyticOrderAt (fun t => φ (g t) - φ (g w)) w ≠ ⊤ := fun htop => hne <|
    eventuallyConst_iff_exists_eventuallyEq.2 ⟨g w, by
      filter_upwards [analyticOrderAt_eq_top.1 htop, hg.self_of_nhds.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hzφ)] with t ht ht'
      exact φ.injOn ht' hzφ (sub_eq_zero.1 ht)⟩
  rw [h, ← Nat.cast_analyticOrderNatAt htop, RiemannSurface.localMultiplicity_eq_analyticOrderNatAt
    (chart_mem_maximalAtlas w) hφ (mem_chart_source ℂ w) hzφ hg]
  simp [chartAt_self_eq]

omit [T2Space α] [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve holomorphic on an open set `U` is holomorphic near every point of `U`. -/
private theorem eventually_mdifferentiableAt_of_mdifferentiableOn {U : Set ℂ} (hU : IsOpen U)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hw : w ∈ U) :
    ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t :=
  hU.eventually_mem hw |>.mono fun _ ht => hg.mdifferentiableAt (hU.mem_nhds ht)

/-- **The basepoint multiplicity of a curve with one moving point.** Let `g` be holomorphic on an
open set `U ⊆ ℂ` and constant near none of the preimages of `z` in `U`, and let `s` be an
unordered tuple not containing `z`. Then the basepoint intersection number of
`t ↦ g t ::ₛ s` on `U` is the sum of the local multiplicities of `g` over the preimages of `z` in
`U`. -/
theorem basepointIntersectionNumber_cons_left {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (RiemannSurface.localMultiplicity g t : ℕ∞) := by
  rw [basepointIntersectionNumber_eq_of_subset (W := U ∩ g ⁻¹' {z}) inter_subset_left
      fun t ht hmem =>
      ⟨ht, Sym.eq_of_cons_mem_basepointDivisor hzs hmem⟩,
    basepointIntersectionNumber_def]
  refine finsum_mem_congr rfl fun t ht => ?_
  exact basepointIntersectionOrder_cons_left hzs ht.2
    (eventually_mdifferentiableAt_of_mdifferentiableOn hU hg ht.1)
    (hne t ht.1 ht.2)

/-- **An injective curve with one moving point meets `V_z` once.** If `g` is holomorphic and
injective on an open set `U ⊆ ℂ` and passes through `z` there, and `s` is an unordered tuple not
containing `z`, then the basepoint intersection number of `t ↦ g t ::ₛ s` on `U` is `1`. -/
theorem basepointIntersectionNumber_cons_left_eq_one {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 1 := by
  obtain ⟨t₀, ht₀, rfl⟩ := hz
  have hg₀ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t :=
    eventually_mdifferentiableAt_of_mdifferentiableOn hU hg ht₀
  have hmult : RiemannSurface.localMultiplicity g t₀ = 1 :=
    (RiemannSurface.localMultiplicity_eq_one_iff hg₀).2 ⟨U, hU.mem_nhds ht₀, hinj⟩
  have hne : ¬EventuallyConst g (𝓝 t₀) := fun h => by
    rw [← RiemannSurface.localMultiplicity_eq_zero_iff hg₀, hmult] at h
    exact one_ne_zero h
  rw [basepointIntersectionNumber_eq_of_subset (singleton_subset_iff.2 ht₀) fun t ht hmem =>
      hinj ht ht₀ (Sym.eq_of_cons_mem_basepointDivisor hzs hmem),
    basepointIntersectionNumber_singleton,
    basepointIntersectionOrder_cons_left hzs rfl hg₀ hne, hmult, Nat.cast_one]

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve with one moving point that misses `z`, and a fixed tuple not containing `z`, give a
curve which misses the basepoint divisor `V_z`: its basepoint intersection number on `U` is `0`
when `z ∉ g '' U`. -/
theorem basepointIntersectionNumber_cons_left_eq_zero {U : Set ℂ} (hzs : z ∉ s)
    (hz : z ∉ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 0 :=
  basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
    hz ⟨t, ht, Sym.eq_of_cons_mem_basepointDivisor hzs hmem⟩

end TauCeti

end
