/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
public import TauCeti.Geometry.Manifold.SymmetricPower.Fiber
import TauCeti.Analysis.Analytic.Order
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence

/-!
# The basepoint multiplicity of the unordered fibres of a branched cover

Let `f : X → Y` be a proper finite holomorphic map of degree `d` to a connected Riemann surface,
such as a branched cover of the strip, and `u : X → Z` a holomorphic map to a Riemann surface. The
unordered fibres `y ↦ u_* (f^* y)` form a holomorphic map to `Sym Z d`
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.fiberSym`); read in a chart `e'` of `Y`, it is the
curve `t ↦ u_* (f^* (e'.symm t))`. This file computes the intersections of this curve with the
basepoint divisor `V_z` of tuples containing a point `z` of `Z`: they are the intersections of `u`
with `z`, read through `f`.

* **The intersection order.** At the coordinate of a point `y`, the curve meets `V_z` to the order
  `∑ ord_x u`, the sum running over the points `x` of the fibre of `f` over `y` with `u x = z`,
  and `ord_x u` the local multiplicity of `u` at `x`
  (`TauCeti.RiemannSurface.FiniteHolomorphicMap.basepointIntersectionOrder_fiberSym_comp_symm`).
  The local multiplicity of `f` at `x` does not enter, although `x` occurs that many times in the
  tuple over `y`.
* **The intersection number.** On a set `U` of coordinates, the intersection number of the curve
  with `V_z`, the multiplicity `n_z` of Ozsváth--Szabó, is the number of points of `u⁻¹(z)` over
  `U`, each counted with the local multiplicity of `u`
  (`TauCeti.RiemannSurface.FiniteHolomorphicMap.basepointIntersectionNumber_fiberSym_comp_symm`).
  This is the multiplicity at `z` of the domain covered by `u` over `U`.
* **The fibre curve.** For `u` the identity, the curve `t ↦ f^* (e'.symm t)` meets `V_z` exactly
  once, transversally, at the coordinate of `f z`
  (`TauCeti.RiemannSurface.FiniteHolomorphicMap.basepointIntersectionNumber_fiberSym_id_comp_symm`).

In an elementary-symmetric chart at the tuple over `y`, the divisor `V_z` is the vanishing of the
monic polynomial of the points in the coordinate patch `V` of `z`, evaluated at the coordinate
`φ z`. Along the curve this equation is the product over the fibre of `f` of the function equal to
`φ z - φ (u x)` when `u x ∈ V` and to `1` otherwise, and the order of a product along the fibres
of `f` is the sum of the orders of its factor over the fibre
(`TauCeti.RiemannSurface.analyticOrderAt_prod_map_fiberMultiset_of_isProperMap`).

Lipshitz identifies holomorphic curves in `Σ × [0,1] × ℝ` with holomorphic disks in `Sym^g(Σ)` by
this construction, with `f` the projection of the curve to the strip and `u` its projection to
`Σ`; the results here identify the basepoint multiplicities on the two sides.

## Main declarations

* `TauCeti.RiemannSurface.FiniteHolomorphicMap.basepointIntersectionOrder_fiberSym_comp_symm`:
  the local intersection order with `V_z`.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.basepointIntersectionNumber_fiberSym_comp_symm`:
  the intersection number with `V_z`.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.basepointIntersectionNumber_fiberSym_id_comp_symm`:
  the case of the curve `t ↦ f^* (e'.symm t)`.

## References

* Robert Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geometry & Topology
  10 (2006), §13 (the correspondence of Proposition 13.2 and its basepoint multiplicities).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (the multiplicity `n_z`).
-/

public noncomputable section

open Filter Function IsManifold Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface.FiniteHolomorphicMap

/-! ### The equation of the divisor along the fibres

Along the curve `y ↦ u_* (f^* y)`, the equation of `V_z` in the patch `V` of `z`, with chart `φ`, is
the product over the fibre of `f` of the patch function `x ↦ φ z - φ (u x)` for `u x ∈ V`, and `1`
otherwise. -/

section Patch

variable {X Z : Type*} [TopologicalSpace Z] {V : Set Z} {φ : OpenPartialHomeomorph Z ℂ} {z : Z}

open Classical in
/-- The zeros of the patch function are the points sent to `z`. -/
private theorem patch_eq_zero_iff (hzV : z ∈ V) (hVφ : V ⊆ φ.source) (a : Z) :
    (if a ∈ V then φ z - φ a else 1) = 0 ↔ a = z := by
  by_cases hV : a ∈ V
  · simp only [hV, ↓reduceIte, sub_eq_zero]
    exact ⟨fun h ↦ φ.injOn (hVφ hV) (hVφ hzV) h.symm, fun h ↦ by rw [h]⟩
  · simp only [hV, ↓reduceIte, one_ne_zero, false_iff]
    exact fun h ↦ hV (h ▸ hzV)

open Classical in
/-- Near a point sent into `V`, the patch function is `φ z - φ ∘ u`. -/
private theorem patch_eventuallyEq [TopologicalSpace X] {u : X → Z} (hVo : IsOpen V)
    (hu : Continuous u) {x : X} (hx : u x ∈ V) :
    (fun x ↦ if u x ∈ V then φ z - φ (u x) else 1) =ᶠ[𝓝 x] fun x' ↦ φ z - φ (u x') := by
  filter_upwards [(hVo.preimage hu).mem_nhds hx] with x' hx'
  simp only [show u x' ∈ V from hx', ↓reduceIte]

variable [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z] [TopologicalSpace X] [ChartedSpace ℂ X]
  {u : X → Z}

/-- Near a point sent into `V`, `φ ∘ u` is holomorphic. -/
private theorem eventually_mdifferentiableAt_chart_comp (hVo : IsOpen V) (hVφ : V ⊆ φ.source)
    (hφ : φ ∈ atlas ℂ Z) (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) {x : X} (hx : u x ∈ V) :
    ∀ᶠ x' in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x' ↦ φ (u x')) x' := by
  filter_upwards [(hVo.preimage hu.continuous).mem_nhds hx] with x' hx'
  exact (mdifferentiableAt_atlas hφ (hVφ hx')).comp x' (hu x')

open Classical in
/-- The patch function is holomorphic near a point sent into an open set `W` that is `V` or
disjoint from `V`. -/
private theorem eventually_mdifferentiableAt_patch (hVo : IsOpen V) (hVφ : V ⊆ φ.source)
    (hφ : φ ∈ atlas ℂ Z) (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) {x : X} {W : Set Z} (hWo : IsOpen W)
    (hxW : u x ∈ W) (hW : W = V ∨ Disjoint W V) : ∀ᶠ x' in 𝓝 x,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ if u x ∈ V then φ z - φ (u x) else 1) x' := by
  have hO : IsOpen (u ⁻¹' W) := hWo.preimage hu.continuous
  filter_upwards [hO.mem_nhds hxW] with x' hx'
  rcases hW with rfl | hWV
  · exact (mdifferentiableAt_const.sub (eventually_mdifferentiableAt_chart_comp hWo hVφ hφ hu hx'
      ).self_of_nhds).congr_of_eventuallyEq (patch_eventuallyEq hWo hu.continuous hx')
  · refine (mdifferentiableAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx'] with x'' (hx'' : u x'' ∈ W)
    simp only [Set.disjoint_left.1 hWV hx'', ↓reduceIte]

open Classical in
/-- At a point sent to `z`, the patch function `φ z - φ ∘ u` has the local multiplicity of `u`. -/
private theorem localMultiplicity_patch [IsManifold 𝓘(ℂ) 1 X] (hVo : IsOpen V) (hzV : z ∈ V)
    (hVφ : V ⊆ φ.source) (hφ : φ ∈ atlas ℂ Z) (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) {x : X}
    (hux : u x = z) :
    localMultiplicity (fun x ↦ if u x ∈ V then φ z - φ (u x) else 1) x = localMultiplicity u x := by
  have hxV : u x ∈ V := hux ▸ hzV
  rw [localMultiplicity_congr (patch_eventuallyEq hVo hu.continuous hxV),
    localMultiplicity_const_sub _ (eventually_mdifferentiableAt_chart_comp hVo hVφ hφ hu hxV),
    ← Function.comp_def, localMultiplicity_comp_of_eventually_mdifferentiableAt
      ((φ.open_source.eventually_mem (hVφ hxV)).mono fun _ hy ↦ mdifferentiableAt_atlas hφ hy)
      (.of_forall fun x' ↦ hu x'),
    localMultiplicity_eq_one_of_mem_maximalAtlas (subset_maximalAtlas hφ) (hVφ hxV), one_mul]

end Patch

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [PreconnectedSpace Y]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  (f : FiniteHolomorphicMap X Y) (hp : IsProperMap f) {u : X → Z}
  {e' : OpenPartialHomeomorph Y ℂ} (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 Y)

open Classical in
/-- The order of a curve with the basepoint divisor `V_z`, read through the coordinate patch of `z`.
In the chosen elementary-symmetric chart at `F w`, the divisor is the vanishing of the monic
polynomial of the points of the tuple in the patch `V` of `z`, evaluated at `φ z`, where `φ` is the
chart of `Z` on `V`. So the intersection order is the order of the product, over the points `a` of
`F t`, of `φ z - φ a` for `a ∈ V` and of `1` otherwise. Every point of `F w` lies in an open patch
equal to `V` or disjoint from it. -/
private theorem exists_basepointIntersectionOrder_eq_analyticOrderAt_prod {n : ℕ}
    {F : ℂ → Sym Z n} {w : ℂ} {z : Z} (hFc : ContinuousAt F w)
    (ha : AnalyticAt ℂ (fun t ↦ symChartAt (K := ℂ) (F w) (F t)) w) (hz : z ∈ F w) :
    ∃ (V : Set Z) (φ : OpenPartialHomeomorph Z ℂ), IsOpen V ∧ z ∈ V ∧ V ⊆ φ.source ∧
      φ ∈ atlas ℂ Z ∧ (∀ a ∈ F w, ∃ W, IsOpen W ∧ a ∈ W ∧ (W = V ∨ Disjoint W V)) ∧
      basepointIntersectionOrder z F w = analyticOrderAt
        (fun t ↦ ((F t : Multiset Z).map fun a ↦ if a ∈ V then φ z - φ a else 1).prod) w := by
  -- The chosen chart `C` at `F w` is built from disjoint coordinate patches `V i`; the points of
  -- `F w` lie in them, and `z` lies in the patch `V j`, with coordinate `φ`.
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, e, hne, hC⟩ := symChartAt_spec (K := ℂ) (F w)
  set C := symChartAt (K := ℂ) (F w)
  have hsrc (s : Sym Z n) : s ∈ C.source ↔ s ∈ range (Sym.sumSubtype V m hm) := by
    rw [hC, symOpenPartialHomeomorph_source]
  obtain ⟨hpatch, -⟩ :=
    (Sym.mem_range_sumSubtype hVdisj hm).1 ((hsrc _).1 (mem_symChartAt_source (F w)))
  obtain ⟨j, hzj⟩ := hpatch z hz
  set φ := chartAt ℂ (j : Z)
  -- In `C`, the divisor `V_z` is the affine hyperplane `ℓ = -φ z ^ m j`.
  set ℓ : (Fin n → ℂ) →L[ℂ] ℂ :=
    ∑ k : Fin (m j), φ z ^ (k : ℕ) • ContinuousLinearMap.proj (e ⟨j, k⟩)
  have hℓ (c : Fin n → ℂ) : ℓ c = ∑ k : Fin (m j), c (e ⟨j, k⟩) * φ z ^ (k : ℕ) := by
    simp [ℓ, mul_comm]
  have hℓz : ∀ s ∈ C.source, s ∈ Sym.basepointDivisor z ↔ ℓ (C s) = -φ z ^ m j := by
    intro s hs
    rw [hC] at hs ⊢
    rw [mem_iff_pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_zero _ V m hm hVo hVsub hVdisj e
      hne hzj hs, hℓ, add_comm, add_eq_zero_iff_eq_neg]
  -- Its equation `ℓ + φ z ^ m j` is the product, over the points `a ∈ V j` of the tuple, of
  -- `φ z - φ a`.
  have hval : ∀ s ∈ C.source, ℓ (C s) + φ z ^ m j =
      ((s : Multiset Z).map fun a ↦ if a ∈ V j then φ z - φ a else 1).prod := by
    intro s hs
    obtain ⟨p, rfl⟩ := (hsrc s).1 hs
    have hfilter (t : Multiset Z) : (t.map fun a ↦ if a ∈ V j then φ z - φ a else 1).prod =
        ((t.filter (· ∈ V j)).map fun a ↦ φ z - φ a).prod := by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih => by_cases ha : a ∈ V j <;> simp [ha, ih]
    rw [hℓ, hfilter, Sym.filter_mem_sumSubtype hVdisj, hC]
    simp only [symOpenPartialHomeomorph_sumSubtype_apply_sigma]
    rw [add_comm, ← TauCeti.Polynomial.eval_monicOfCoeff, ← Sym.toMonic_eq_monicOfCoeff_coeffEquiv,
      Sym.eval_toMonic, Sym.coe_map, Multiset.map_map, Multiset.map_map]
    rfl
  refine ⟨V j, φ, hVo j, hzj, hVsub j, chart_mem_atlas ℂ _, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hpatch a ha
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨V i, hVo i, hi, .inl rfl⟩
    · exact ⟨V i, hVo i, hi, .inr (hVdisj hij)⟩
  rw [basepointIntersectionOrder_eq_analyticOrderAt_sub hFc (mem_symChartAt_source _) ha hℓz]
  refine analyticOrderAt_congr ?_
  filter_upwards [hFc.preimage_mem_nhds (C.open_source.mem_nhds (mem_symChartAt_source _))]
    with t ht
  rw [sub_neg_eq_add, hval _ ht]

include he' in
/-- **The intersection order of the unordered fibres with the basepoint divisor.** Let
`f : X → Y` be a proper finite holomorphic map to a connected Riemann surface, `e'` a chart of
`Y`, and `u : X → Z` a holomorphic map to a Hausdorff Riemann surface, constant near none of the
points over `y` that it sends to `z`. The curve `t ↦ u_* (f^* (e'.symm t))` in `Sym Z (degree f)`
meets the basepoint divisor `V_z` at the coordinate `e' y` to the order `∑ ord_x u`, the sum
running over the points `x` over `y` with `u x = z`, and `ord_x u` the local multiplicity of `u`
at `x`. -/
theorem basepointIntersectionOrder_fiberSym_comp_symm (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    {z : Z} {y : Y} (hy : y ∈ e'.source)
    (hu₀ : ∀ x, f x = y → u x = z → ¬ EventuallyConst u (𝓝 x)) :
    basepointIntersectionOrder z (f.fiberSym hp u ∘ e'.symm) (e' y) =
      ↑(∑ᶠ x ∈ f ⁻¹' {y} ∩ u ⁻¹' {z}, localMultiplicity u x) := by
  classical
  set F := f.fiberSym hp u ∘ e'.symm
  have hFy : F (e' y) = f.fiberSym hp u y := by simp only [F, comp_apply, e'.left_inv hy]
  have hmemF (x : X) (hx : f x = y) : u x ∈ F (e' y) := by
    rw [hFy]
    exact (f.mem_fiberSym hp u).2 ⟨x, hx, rfl⟩
  by_cases hz : F (e' y) ∉ Sym.basepointDivisor z
  · -- Off the divisor no point over `y` is sent to `z`.
    have hempty : f ⁻¹' {y} ∩ u ⁻¹' {z} = ∅ := eq_empty_of_forall_notMem fun x ⟨hx, hux⟩ ↦
      hz (Sym.mem_basepointDivisor.2 (hux ▸ hmemF x hx))
    rw [basepointIntersectionOrder_eq_zero_of_notMem hz, hempty, finsum_mem_empty, Nat.cast_zero]
  rw [not_not, Sym.mem_basepointDivisor] at hz
  have ha : AnalyticAt ℂ (fun t ↦ symChartAt (K := ℂ) (F (e' y)) (F t)) (e' y) := by
    let := symChartedSpace (K := ℂ) (α := Z) (n := degree f)
    exact analyticAt_symChartAt_of_mdifferentiableOn e'.open_target
      (((f.contMDiff_fiberSym hp hu).mdifferentiable (by simp)).comp_mdifferentiableOn
        ((contMDiffOn_symm_of_mem_maximalAtlas he').mdifferentiableOn one_ne_zero))
      (e'.map_source hy)
  obtain ⟨V, φ, hVo, hzV, hVφ, hφ, hpatch, horder⟩ :=
    exists_basepointIntersectionOrder_eq_analyticOrderAt_prod
      ((f.continuous_fiberSym hp hu.continuous).continuousAt.comp
        (e'.continuousAt_symm (e'.map_source hy))) ha hz
  -- Along the curve, the equation of the divisor is the product over the fibres of `f` of the
  -- patch function `g`, holomorphic near the fibre over `y` and constant near none of its zeros.
  set g : X → ℂ := fun x ↦ if u x ∈ V then φ z - φ (u x) else 1
  have hg : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ x' in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x' := fun x hx ↦ by
    obtain ⟨W, hWo, hxW, hW⟩ := hpatch (u x) (hmemF x hx)
    exact eventually_mdifferentiableAt_patch hVo hVφ hφ hu hWo hxW hW
  have hg₀ : ∀ x ∈ f ⁻¹' {y}, g x = 0 → ¬ EventuallyConst g (𝓝 x) := fun x hx hgx hconst ↦ by
    have hux := (patch_eq_zero_iff hzV hVφ (u x)).1 hgx
    have : Nonempty Z := ⟨z⟩
    refine hu₀ x hx hux (eventuallyConst_iff_exists_eventuallyEq.2 ⟨z, ?_⟩)
    obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.1 hconst
    filter_upwards [hc] with x' hx'
    exact (patch_eq_zero_iff hzV hVφ (u x')).1 (hx'.trans (hc.self_of_nhds.symm.trans hgx))
  rw [horder, analyticOrderAt_congr (g := fun t ↦ ((fiberMultiset f (e'.symm t)).map g).prod)
      (.of_forall fun t ↦ by rw [comp_apply, coe_fiberSym, Multiset.map_map]; rfl),
    analyticOrderAt_prod_map_fiberMultiset_of_isProperMap f.holomorphic f.not_eventuallyConst he'
      hy hg hp hg₀]
  congr 1
  refine finsum_mem_congr ?_ fun x ⟨_, hux⟩ ↦ localMultiplicity_patch hVo hzV hVφ hφ hu hux
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact and_congr_right fun _ ↦ patch_eq_zero_iff hzV hVφ (u x)

include he' in
/-- **The intersection number of the unordered fibres with the basepoint divisor.** Under the
hypotheses of
`TauCeti.RiemannSurface.FiniteHolomorphicMap.basepointIntersectionOrder_fiberSym_comp_symm`, let
`U` be a set of coordinates in the target of `e'`, over which only finitely many points are sent to
`z`. Then the curve `t ↦ u_* (f^* (e'.symm t))` meets the basepoint divisor `V_z` on `U` with
intersection number `∑ ord_x u`, the sum running over the points `x` over `e'.symm '' U` with
`u x = z`. -/
theorem basepointIntersectionNumber_fiberSym_comp_symm (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    {z : Z} {U : Set ℂ} (hU : U ⊆ e'.target) (hfin : (f ⁻¹' (e'.symm '' U) ∩ u ⁻¹' {z}).Finite)
    (hu₀ : ∀ x, f x ∈ e'.symm '' U → u x = z → ¬ EventuallyConst u (𝓝 x)) :
    basepointIntersectionNumber z (f.fiberSym hp u ∘ e'.symm) U =
      ↑(∑ᶠ x ∈ f ⁻¹' (e'.symm '' U) ∩ u ⁻¹' {z}, localMultiplicity u x) := by
  set S := f ⁻¹' (e'.symm '' U) ∩ u ⁻¹' {z}
  -- The curve meets the divisor in `U` exactly at the coordinates of the images of the points of
  -- `S`, and the chart is injective on `e'.target`.
  have hinj : InjOn e'.symm e'.target := e'.symm.injOn
  have hmem (t : ℂ) (ht : t ∈ U) :
      (f.fiberSym hp u ∘ e'.symm) t ∈ Sym.basepointDivisor z ↔ t ∈ (e' ∘ f) '' S := by
    rw [Sym.mem_basepointDivisor, comp_apply, mem_fiberSym]
    refine ⟨fun ⟨x, hx, hux⟩ ↦ ⟨x, ⟨⟨t, ht, hx.symm⟩, hux⟩, ?_⟩,
      fun ⟨x, ⟨⟨t', ht', hxt'⟩, hux⟩, hxt⟩ ↦ ⟨x, ?_, hux⟩⟩
    · rw [comp_apply, hx, e'.right_inv (hU ht)]
    · rw [← hxt, comp_apply, ← hxt', e'.right_inv (hU ht')]
  have hmaps : MapsTo (e' ∘ f) S U := fun x ⟨⟨t, ht, hxt⟩, _⟩ ↦ by
    rw [comp_apply, ← hxt, e'.right_inv (hU ht)]
    exact ht
  have horder (t : ℂ) (ht : t ∈ (e' ∘ f) '' S) :
      basepointIntersectionOrder z (f.fiberSym hp u ∘ e'.symm) t =
        ↑(∑ᶠ x ∈ f ⁻¹' {e'.symm t} ∩ u ⁻¹' {z}, localMultiplicity u x) := by
    have ht' : t ∈ e'.target := hU (hmaps.image_subset ht)
    have h := f.basepointIntersectionOrder_fiberSym_comp_symm hp he' hu (e'.map_target ht')
      fun x hx ↦ hu₀ x ⟨_, hmaps.image_subset ht, hx.symm⟩
    rwa [e'.right_inv ht'] at h
  rw [basepointIntersectionNumber_eq_of_subset hmaps.image_subset fun t ht h ↦ (hmem t ht).1 h,
    basepointIntersectionNumber_def, finsum_mem_congr rfl horder,
    ← Nat.cast_finsum_mem (hfin.image _)]
  congr 1
  -- `S` is the disjoint union of its parts over the points of `(e' ∘ f) '' S`.
  have hS : S = ⋃ t ∈ (e' ∘ f) '' S, f ⁻¹' {e'.symm t} ∩ u ⁻¹' {z} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_prop]
    refine ⟨fun hx ↦ ⟨_, mem_image_of_mem _ hx, ?_, hx.2⟩, fun ⟨t, ht, hx, hux⟩ ↦ ⟨?_, hux⟩⟩
    · obtain ⟨⟨t, ht, hxt⟩, _⟩ := hx
      rw [comp_apply, ← hxt, e'.right_inv (hU ht), hxt]
    · exact ⟨t, hmaps.image_subset ht, hx.symm⟩
  conv_rhs => rw [hS]
  refine (finsum_mem_biUnion (fun t ht t' ht' htt' ↦ Set.disjoint_left.2 fun x
      (hx : x ∈ f ⁻¹' {e'.symm t} ∩ u ⁻¹' {z}) (hx' : x ∈ f ⁻¹' {e'.symm t'} ∩ u ⁻¹' {z}) ↦
      htt' (hinj (hU (hmaps.image_subset ht)) (hU (hmaps.image_subset ht'))
        ((hx.1 : f x = _).symm.trans hx'.1))) (hfin.image _)
    fun t _ ↦ (f.finite_fiber _).inter_of_left _).symm

omit [T2Space X] in
/-- The identity of a Riemann surface is constant near no point. -/
private theorem not_eventuallyConst_id (x : X) : ¬ EventuallyConst (id : X → X) (𝓝 x) :=
  (localMultiplicity_pos_iff (.of_forall fun _ ↦ mdifferentiableAt_id)).1
    (by rw [localMultiplicity_id]; exact one_pos)

include he' in
open scoped Classical in
/-- **The fibre curve meets the basepoint divisor once, transversally.** The curve
`t ↦ f^* (e'.symm t)` in `Sym X (degree f)` meets the basepoint divisor `V_z` on a set `U` of
coordinates in the target of `e'` with intersection number `1` if `f z ∈ e'.symm '' U`, and does not
meet it otherwise. -/
theorem basepointIntersectionNumber_fiberSym_id_comp_symm (z : X) {U : Set ℂ} (hU : U ⊆ e'.target) :
    basepointIntersectionNumber z (f.fiberSym hp id ∘ e'.symm) U =
      if f z ∈ e'.symm '' U then 1 else 0 := by
  rw [f.basepointIntersectionNumber_fiberSym_comp_symm hp he' mdifferentiable_id hU
    ((finite_singleton z).subset inter_subset_right) fun x _ _ ↦ not_eventuallyConst_id x]
  split_ifs with h
  · have hz : f ⁻¹' (e'.symm '' U) ∩ id ⁻¹' {z} = {z} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, id, mem_singleton_iff, and_iff_right_iff_imp]
      rintro rfl
      exact h
    rw [hz, finsum_mem_singleton, localMultiplicity_id, Nat.cast_one]
  · have hz : f ⁻¹' (e'.symm '' U) ∩ id ⁻¹' {z} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, id, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro hx rfl
      exact h hx
    rw [hz, finsum_mem_empty, Nat.cast_zero]

end TauCeti.RiemannSurface.FiniteHolomorphicMap
