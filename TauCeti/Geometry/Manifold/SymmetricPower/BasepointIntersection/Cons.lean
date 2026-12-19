/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Geometry.Manifold.SymmetricPower.Quotient

/-!
# The basepoint multiplicity of a curve with one moving point

Let `α` be a Hausdorff complex curve, `s` an unordered `n`-tuple of points of `α` and
`g : ℂ → α` a holomorphic curve. The curve `t ↦ g t ::ₛ s` in `Sym α (n + 1)` moves one point
and keeps the others fixed at `s`. This is the shape of the holomorphic disc of an embedded bigon
in a Heegaard diagram (`TauCeti.exists_contMDiffOn_bijOn_cons_image_strip`), whose constant
coordinates are intersection points of the remaining attaching curves. More generally, the curve
`t ↦ (replicate k (g t)).append s` in `Sym α (k + n)` moves `k` coinciding points together. On the
symmetric powers of the Riemann sphere these curves, with `g` the inclusion of `ℂ`, are the spheres
whose classes generate `π₂` (`Sym.pi2MulEquivInt_symm_ofAdd_one`) and, in positive total degree
`k + n ≠ 0`, represent `k` times the generator
(`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`).

For a point `z` outside `s`, such as a basepoint off the attaching curves, the curve meets the
basepoint divisor `V_z` exactly when `g` passes through `z`, and, where `g` is not constant, it
does so to the local multiplicity of `g` (`TauCeti.basepointIntersectionOrder_cons_left`): the
order to which `g` meets `z`, read in any holomorphic chart of `α` at `z`. With `k` coinciding
points the order is `k` times as large (`TauCeti.basepointIntersectionOrder_replicate_append`).
Summing, the multiplicity `n_z` of `t ↦ g t ::ₛ s` on a parameter domain `U` counts the preimages
of `z` under `g` in `U` with their multiplicities (`TauCeti.basepointIntersectionNumber_cons_left`).
For an injective `g` it is `1` if `z ∈ g '' U` and `0` otherwise
(`TauCeti.basepointIntersectionNumber_cons_left_eq_one`,
`TauCeti.basepointIntersectionNumber_cons_left_eq_zero`), and `k` and `0` for `k` coinciding
points. So the domain of such a disc, read through its basepoint multiplicities, is the image of
`g` with multiplicity one, or `k`.

## Main declarations

* `TauCeti.basepointIntersectionOrder_cons_left`: the intersection order of `t ↦ g t ::ₛ s` with
  `V_z` at a parameter `w` with `g w = z ∉ s`, for `g` not constant near `w`, is the local
  multiplicity of `g` at `w`.
* `TauCeti.basepointIntersectionNumber_cons_left`: the intersection number on `U` is the sum of
  the local multiplicities of `g` over the preimages of `z` in `U`.
* `TauCeti.basepointIntersectionNumber_cons_left_eq_one` and
  `TauCeti.basepointIntersectionNumber_cons_left_eq_zero`: for `g` injective on `U`, it is the
  indicator of `g '' U` at `z`; the vanishing for `z ∉ g '' U` needs no injectivity.
* `TauCeti.basepointIntersectionOrder_replicate_append`,
  `TauCeti.basepointIntersectionNumber_replicate_append`,
  `TauCeti.basepointIntersectionNumber_replicate_append_eq` and
  `TauCeti.basepointIntersectionNumber_replicate_append_eq_zero`: the same for the curve
  `t ↦ (replicate k (g t)).append s`, with every intersection order multiplied by `k`.

## Implementation notes

The order is computed in the chosen elementary-symmetric chart at the tuple, where it is the order
of the product, over the points of the tuple in a coordinate patch of `z`, of their differences
from `z` read in the patch chart
(`TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`). The fixed points of `s`
contribute a nonzero constant factor, leaving the `k`-th power of the difference between `g` and
`z` in that chart. Both curves have the form `t ↦ F (g t)` for a holomorphic map
`F : α → Sym α N` with `F a = replicate k a + s` as multisets, and the computation is done once in
that form.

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

/-! ### Curves `t ↦ F (g t)` with `F a = replicate k a + s` -/

section Moving

variable {N k : ℕ} {F : α → Sym α N}

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- A tuple `F a` consisting of `k` copies of `a` and the points of a tuple `s` not containing `z`
contains `z` only if `a = z`. -/
private theorem eq_of_mem_basepointDivisor_of_coe_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s) (hzs : z ∉ s) {a : α}
    (h : F a ∈ Sym.basepointDivisor z) : a = z := by
  rw [Sym.mem_basepointDivisor, ← Sym.mem_coe, hF, Multiset.mem_add, Sym.mem_coe] at h
  exact (Multiset.eq_of_mem_replicate (h.resolve_right hzs)).symm

variable [IsManifold 𝓘(ℂ) 1 α]

/-- The composite of a holomorphic map `F : α → Sym α N` with a curve `g` holomorphic near `w`
is continuous at `w` and has analytic coordinates at `w` in the chosen elementary-symmetric chart
at `F (g w)`. -/
private theorem continuousAt_comp_and_analyticAt_symChartAt
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) :
    ContinuousAt (fun t => F (g t)) w ∧
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (F (g w)) (F (g t))) w := by
  obtain ⟨U, hUg, hUo, hwU⟩ := eventually_nhds_iff.1 hg
  have hvd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) (fun t => F (g t)) U := by
    let := symChartedSpace (K := ℂ) (α := α) (n := N)
    exact fun t ht => ((hFd.mdifferentiable one_ne_zero (g t)).comp t
      (hUg t ht)).mdifferentiableWithinAt
  refine ⟨?_, analyticAt_symChartAt_of_mdifferentiableOn hUo hvd hwU⟩
  let := symChartedSpace (K := ℂ) (α := α) (n := N)
  exact hvd.continuousOn.continuousAt (hUo.mem_nhds hwU)

/-- For `k ≠ 0` and `g w ∉ s`, the intersection order of `t ↦ F (g t)` with `V_{g w}` at `w` is `k`
times the order of vanishing of `φ ∘ g - φ (g w)` for the chart `φ` of a coordinate patch around
`g w` given by `TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`. -/
private theorem exists_basepointIntersectionOrder_comp_eq (hk : k ≠ 0)
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    (hzs : g w ∉ s) (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) :
    ∃ φ ∈ maximalAtlas 𝓘(ℂ) 1 α, g w ∈ φ.source ∧
      basepointIntersectionOrder (g w) (fun t => F (g t)) w =
        k * analyticOrderAt (fun t => φ (g t) - φ (g w)) w := by
  classical
  have hgc : ContinuousAt g w := hg.self_of_nhds.continuousAt
  obtain ⟨hv, ha⟩ := continuousAt_comp_and_analyticAt_symChartAt hFd hg
  have hmem : g w ∈ F (g w) := by
    rw [← Sym.mem_coe, hF]
    exact Multiset.mem_add.2 (.inl (Multiset.mem_replicate.2 ⟨hk, rfl⟩))
  obtain ⟨V, φ, hVo, hzV, hVφ, hφ, -, h⟩ :=
    exists_basepointIntersectionOrder_eq_analyticOrderAt_prod hv ha hmem
  refine ⟨φ, subset_maximalAtlas hφ, hVφ hzV, h.trans ?_⟩
  -- the points of `s` contribute the constant factor `P`, which is nonzero as `g w ∉ s`
  set P : ℂ := ((s : Multiset α).map fun a => if a ∈ V then φ (g w) - φ a else 1).prod with hP
  have hP0 : P ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    obtain ⟨y, hys, hy0⟩ := Multiset.mem_map.1 h0
    split_ifs at hy0 with hyV
    · exact hzs (φ.injOn (hVφ hzV) (hVφ hyV) (sub_eq_zero.1 hy0) ▸ Sym.mem_coe.1 hys)
    · exact one_ne_zero hy0
  set D : ℂ → ℂ := fun t => φ (g t) - φ (g w) with hD
  -- the `k` moving points contribute `(φ (g w) - φ (g t)) ^ k = (-1) ^ k * D t ^ k`
  have heq : (fun t => (((F (g t) : Sym α N) : Multiset α).map
      fun a => if a ∈ V then φ (g w) - φ a else 1).prod) =ᶠ[𝓝 w]
      D ^ k * fun _ => (-1) ^ k * P := by
    filter_upwards [hgc.preimage_mem_nhds (hVo.mem_nhds hzV)] with t htV
    rw [hF, Multiset.map_add, Multiset.prod_add, ← hP, Multiset.map_replicate,
      Multiset.prod_replicate]
    simp only [mem_preimage.1 htV, ↓reduceIte, Pi.mul_apply, Pi.pow_apply, hD]
    rw [← neg_sub, neg_pow]
    ring
  have hFa : AnalyticAt ℂ (fun t => φ (g t)) w := by
    simpa [chartAt_self_eq] using analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas w)
      (subset_maximalAtlas hφ) (mem_chart_source ℂ w) (hVφ hzV) hg
  have hDa : AnalyticAt ℂ D w := hFa.sub analyticAt_const
  have hc : (-1 : ℂ) ^ k * P ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hP0
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul_const (hDa.pow k), analyticOrderAt_pow hDa,
    nsmul_eq_mul]
  simp only [hc, ↓reduceIte]

/-- The intersection order of `t ↦ F (g t)` with `V_z` at a parameter `w` with `g w = z ∉ s`, for
`g` holomorphic and not constant near `w`, is `k` times the local multiplicity of `g` at `w`. -/
private theorem basepointIntersectionOrder_comp_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    (hzs : z ∉ s) (hgw : g w = z) (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t)
    (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => F (g t)) w =
      k * RiemannSurface.localMultiplicity g w := by
  subst hgw
  rcases eq_or_ne k 0 with rfl | hk
  · -- without moving points the curve stays at `s`, off the divisor
    rw [Nat.cast_zero, zero_mul]
    exact basepointIntersectionOrder_eq_zero_of_notMem fun h =>
      hzs (by simpa [Sym.mem_basepointDivisor, ← Sym.mem_coe, hF] using h)
  have : Nonempty α := ⟨g w⟩
  obtain ⟨φ, hφ, hzφ, h⟩ := exists_basepointIntersectionOrder_comp_eq hk hF hFd hzs hg
  -- the order is finite, as `g` is not constant near `w`
  have htop : analyticOrderAt (fun t => φ (g t) - φ (g w)) w ≠ ⊤ := fun htop => hne <|
    eventuallyConst_iff_exists_eventuallyEq.2 ⟨g w, by
      filter_upwards [analyticOrderAt_eq_top.1 htop, hg.self_of_nhds.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hzφ)] with t ht ht'
      exact φ.injOn ht' hzφ (sub_eq_zero.1 ht)⟩
  rw [h, ← Nat.cast_analyticOrderNatAt htop, RiemannSurface.localMultiplicity_eq_analyticOrderNatAt
    (chart_mem_maximalAtlas w) hφ (mem_chart_source ℂ w) hzφ hg]
  simp [chartAt_self_eq]

/-- The basepoint intersection number of `t ↦ F (g t)` on an open set `U`, for `g` holomorphic on
`U` and constant near none of the preimages of `z ∉ s` in `U`, is the sum of `k` times the local
multiplicities of `g` over the preimages of `z` in `U`. -/
private theorem basepointIntersectionNumber_comp_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => F (g t)) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (k * RiemannSurface.localMultiplicity g t : ℕ∞) := by
  rw [basepointIntersectionNumber_eq_of_subset (W := U ∩ g ⁻¹' {z}) inter_subset_left
      fun t ht hmem => ⟨ht, eq_of_mem_basepointDivisor_of_coe_eq hF hzs hmem⟩,
    basepointIntersectionNumber_def]
  exact finsum_mem_congr rfl fun t ht => basepointIntersectionOrder_comp_eq hF hFd hzs ht.2
    (hg.eventually_mdifferentiableAt (hU.mem_nhds ht.1)) (hne t ht.1 ht.2)

/-- If `g` is holomorphic and injective on an open set `U` and passes through `z ∉ s` there, the
basepoint intersection number of `t ↦ F (g t)` on `U` is `k`. -/
private theorem basepointIntersectionNumber_comp_eq_of_injOn
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => F (g t)) U = k := by
  obtain ⟨t₀, ht₀, rfl⟩ := hz
  have hg₀ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t :=
    hg.eventually_mdifferentiableAt (hU.mem_nhds ht₀)
  have hmult : RiemannSurface.localMultiplicity g t₀ = 1 :=
    (RiemannSurface.localMultiplicity_eq_one_iff hg₀).2 ⟨U, hU.mem_nhds ht₀, hinj⟩
  have hne : ¬EventuallyConst g (𝓝 t₀) := fun h => by
    rw [← RiemannSurface.localMultiplicity_eq_zero_iff hg₀, hmult] at h
    exact one_ne_zero h
  rw [basepointIntersectionNumber_eq_of_subset (singleton_subset_iff.2 ht₀) fun t ht hmem =>
      hinj ht ht₀ (eq_of_mem_basepointDivisor_of_coe_eq hF hzs hmem),
    basepointIntersectionNumber_singleton,
    basepointIntersectionOrder_comp_eq hF hFd hzs rfl hg₀ hne, hmult, Nat.cast_one, mul_one]

end Moving

/-! ### One moving point -/

section Cons

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- The tuple `a ::ₛ s` is one copy of `a` together with the points of `s`. -/
private theorem coe_cons_eq_replicate_one_add (a : α) :
    ((a ::ₛ s : Sym α (n + 1)) : Multiset α) = Multiset.replicate 1 a + s := by
  rw [Sym.coe_cons, Multiset.replicate_one, Multiset.singleton_add]

variable [IsManifold 𝓘(ℂ) 1 α]

/-- **The intersection order of a curve with one moving point.** Let `g : ℂ → α` be holomorphic
near `w` and not constant near `w`, with `g w = z`, and let `s` be an unordered tuple not
containing `z`. Then the curve `t ↦ g t ::ₛ s` meets the basepoint divisor `V_z` at `w` to the
local multiplicity of `g` at `w`. -/
theorem basepointIntersectionOrder_cons_left (hzs : z ∉ s) (hgw : g w = z)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => g t ::ₛ s) w = RiemannSurface.localMultiplicity g w := by
  simpa using basepointIntersectionOrder_comp_eq coe_cons_eq_replicate_one_add
    (Sym.contMDiff_cons_left 1 s) hzs hgw hg hne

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
  simpa using basepointIntersectionNumber_comp_eq coe_cons_eq_replicate_one_add
    (Sym.contMDiff_cons_left 1 s) hU hzs hg hne

/-- **An injective curve with one moving point meets `V_z` once.** If `g` is holomorphic and
injective on an open set `U ⊆ ℂ` and passes through `z` there, and `s` is an unordered tuple not
containing `z`, then the basepoint intersection number of `t ↦ g t ::ₛ s` on `U` is `1`. -/
theorem basepointIntersectionNumber_cons_left_eq_one {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 1 := by
  simpa using basepointIntersectionNumber_comp_eq_of_injOn coe_cons_eq_replicate_one_add
    (Sym.contMDiff_cons_left 1 s) hU hzs hg hinj hz

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve with one moving point that misses `z`, and a fixed tuple not containing `z`, give a
curve which misses the basepoint divisor `V_z`: its basepoint intersection number on `U` is `0`
when `z ∉ g '' U`. -/
theorem basepointIntersectionNumber_cons_left_eq_zero {U : Set ℂ} (hzs : z ∉ s)
    (hz : z ∉ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 0 :=
  basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
    hz ⟨t, ht, Sym.eq_of_cons_mem_basepointDivisor hzs hmem⟩

end Cons

/-! ### Several coinciding moving points -/

section ReplicateAppend

variable {k : ℕ}

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- The tuple `(replicate k a).append s` is `k` copies of `a` together with the points of `s`. -/
private theorem coe_replicate_append (a : α) :
    (((Sym.replicate k a).append s : Sym α (k + n)) : Multiset α) =
      Multiset.replicate k a + s := by
  rw [Sym.coe_append, Sym.coe_replicate]

variable [IsManifold 𝓘(ℂ) 1 α]

/-- **The intersection order of a curve with `k` coinciding moving points.** Let `g : ℂ → α` be
holomorphic near `w` and not constant near `w`, with `g w = z`, and let `s` be an unordered tuple
not containing `z`. Then the curve `t ↦ (replicate k (g t)).append s`, which moves the point `g t`
with multiplicity `k`, meets the basepoint divisor `V_z` at `w` to `k` times the local multiplicity
of `g` at `w`. -/
theorem basepointIntersectionOrder_replicate_append (hzs : z ∉ s) (hgw : g w = z)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => (Sym.replicate k (g t)).append s) w =
      k * RiemannSurface.localMultiplicity g w :=
  basepointIntersectionOrder_comp_eq coe_replicate_append
    (Sym.contMDiff_replicate_append 1 k s) hzs hgw hg hne

/-- **The basepoint multiplicity of a curve with `k` coinciding moving points.** Let `g` be
holomorphic on an open set `U ⊆ ℂ` and constant near none of the preimages of `z` in `U`, and let
`s` be an unordered tuple not containing `z`. Then the basepoint intersection number of
`t ↦ (replicate k (g t)).append s` on `U` is the sum of `k` times the local multiplicities of `g`
over the preimages of `z` in `U`. -/
theorem basepointIntersectionNumber_replicate_append {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (k * RiemannSurface.localMultiplicity g t : ℕ∞) :=
  basepointIntersectionNumber_comp_eq coe_replicate_append
    (Sym.contMDiff_replicate_append 1 k s) hU hzs hg hne

/-- **An injective curve with `k` coinciding moving points meets `V_z` with multiplicity `k`.** If
`g` is holomorphic and injective on an open set `U ⊆ ℂ` and passes through `z` there, and `s` is an
unordered tuple not containing `z`, then the basepoint intersection number of
`t ↦ (replicate k (g t)).append s` on `U` is `k`. -/
theorem basepointIntersectionNumber_replicate_append_eq {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U = k :=
  basepointIntersectionNumber_comp_eq_of_injOn coe_replicate_append
    (Sym.contMDiff_replicate_append 1 k s) hU hzs hg hinj hz

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve with `k` coinciding moving points that misses `z`, and a fixed tuple not containing
`z`, give a curve which misses the basepoint divisor `V_z`: its basepoint intersection number on
`U` is `0` when `z ∉ g '' U`. -/
theorem basepointIntersectionNumber_replicate_append_eq_zero {U : Set ℂ} (hzs : z ∉ s)
    (hz : z ∉ g '' U) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U = 0 :=
  basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
    hz ⟨t, ht, eq_of_mem_basepointDivisor_of_coe_eq coe_replicate_append hzs hmem⟩

end ReplicateAppend

end TauCeti

end
