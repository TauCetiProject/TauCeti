/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
public import TauCeti.Geometry.Manifold.SymmetricPower.Fiber
import TauCeti.Analysis.Complex.RiemannSurface.Branch.TotallyRamified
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
* **Proper maps between open subsets of `ℂ`.** For a proper holomorphic map `u` from an open set
  `Ω` to a connected open set `S`, with one fibre a single point and the others of `n` points,
  a curve `v : ℂ → Sym ℂ n` whose points over each `z ∈ S` are those of `Ω ∩ u⁻¹(z)`, such as the
  one of `TauCeti.exists_contMDiffOn_sym_mem_iff`, meets `V_p` on a set `U ⊆ S` of parameters once
  if `p ∈ Ω ∩ u⁻¹(U)` and not at all otherwise
  (`TauCeti.basepointIntersectionNumber_eq_indicator_of_forall_mem_iff`): on `S` its domain is `Ω`.
  This is the domain of the holomorphic disc of a rectangle in `Sym² ℂ`.

In an elementary-symmetric chart at the tuple over `y`, the divisor `V_z` is the vanishing of the
monic polynomial of the points in the coordinate patch `V` of `z`, evaluated at the coordinate
`φ z` (`TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`). Along the curve
this equation is the product over the fibre of `f` of the function equal to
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
* `TauCeti.basepointIntersectionNumber_eq_indicator_of_forall_mem_iff`: the case of a proper
  holomorphic map between open subsets of `ℂ`.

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
  simp only [mem_preimage.1 hx', ↓reduceIte]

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
    filter_upwards [hO.mem_nhds hx'] with x'' hx''
    simp only [Set.disjoint_left.1 hWV (mem_preimage.1 hx''), ↓reduceIte]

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
      (.of_forall fun t ↦ by simp only [comp_apply, coe_fiberSym, Multiset.map_map, g]),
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
  refine (finsum_mem_biUnion (fun t ht t' ht' htt' ↦ Set.disjoint_left.2 fun x hx hx' ↦
      htt' (hinj (hU (hmaps.image_subset ht)) (hU (hmaps.image_subset ht')) ?_)) (hfin.image _)
    fun t _ ↦ (f.finite_fiber _).inter_of_left _).symm
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff] at hx hx'
  exact hx.1.symm.trans hx'.1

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

/-! ### Proper holomorphic maps between open subsets of `ℂ` -/

namespace TauCeti

open TopologicalSpace

/-- For a map `u` whose fibre in `Ω` over `u b` is `{b}` and whose fibre over `z ≠ u b` has `n`
points, an unordered `n`-tuple whose points are those of the fibre over `z` is determined by `z`:
it is `n` copies of `b` if `z = u b`, and the fibre itself otherwise. -/
private theorem sym_eq_of_forall_mem_iff_fiber {Ω : Set ℂ} {u : ℂ → ℂ} {b z : ℂ}
    (hb₁ : Ω ∩ u ⁻¹' {u b} = {b}) {n : ℕ} (hn₂ : z ≠ u b → (Ω ∩ u ⁻¹' {z}).ncard = n)
    {s₁ s₂ : Sym ℂ n} (h₁ : ∀ w, w ∈ s₁ ↔ w ∈ Ω ∧ u w = z)
    (h₂ : ∀ w, w ∈ s₂ ↔ w ∈ Ω ∧ u w = z) : s₁ = s₂ := by
  classical
  by_cases hzb : z = u b
  · subst hzb
    have hrep (s : Sym ℂ n) (hs : ∀ w, w ∈ s ↔ w ∈ Ω ∧ u w = u b) : s = Sym.replicate n b :=
      Sym.eq_replicate_iff.2 fun c hc => by
        have hc' : c ∈ Ω ∩ u ⁻¹' {u b} := (hs c).1 hc
        rwa [hb₁] at hc'
    rw [hrep s₁ h₁, hrep s₂ h₂]
  · -- the `n` points of the fibre are distinct
    have hnd (s : Sym ℂ n) (hs : ∀ w, w ∈ s ↔ w ∈ Ω ∧ u w = z) : (s : Multiset ℂ).Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup, Sym.card_coe, ← ncard_coe_finset]
      refine (congrArg ncard ?_).trans (hn₂ hzb)
      ext w
      simp [hs]
    exact Sym.coe_injective <| (Multiset.Nodup.ext (hnd s₁ h₁) (hnd s₂ h₂)).2 fun w => by
      rw [Sym.mem_coe, Sym.mem_coe, h₁, h₂]

/-- **The domain of the unordered fibres of a proper map between open subsets of `ℂ`.** Let `u`
be a holomorphic map from an open set `Ω` of `ℂ` to a connected open set `S`, proper as a map from
`Ω` to `S`, whose fibre over `u b` is `{b}` and whose other fibres have `n > 0` points. Let
`v : ℂ → Sym ℂ n` be a curve whose points over each `z ∈ S` are those of `Ω ∩ u⁻¹(z)`, such as the
one of `TauCeti.exists_contMDiffOn_sym_mem_iff`. Then on every set `U ⊆ S` of parameters, `v` meets
the basepoint divisor `V_p` with intersection number `1` if `p ∈ Ω` and `u p ∈ U`, and `0`
otherwise. -/
theorem basepointIntersectionNumber_eq_indicator_of_forall_mem_iff {Ω S : Set ℂ} (hΩo : IsOpen Ω)
    (hSo : IsOpen S) (hSc : IsConnected S) {u : ℂ → ℂ} (hud : DifferentiableOn ℂ u Ω)
    (huΩ : MapsTo u Ω S) (hp : IsProperMap (huΩ.restrict u Ω S)) {b : ℂ} (hb : b ∈ Ω)
    (hb₁ : Ω ∩ u ⁻¹' {u b} = {b}) {n : ℕ} (hn : 0 < n)
    (hn₂ : ∀ z ∈ S, z ≠ u b → (Ω ∩ u ⁻¹' {z}).ncard = n) {v : ℂ → Sym ℂ n}
    (hv : ∀ z ∈ S, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) {U : Set ℂ} (hUS : U ⊆ S) (p : ℂ) :
    basepointIntersectionNumber p v U = (Ω ∩ u ⁻¹' U).indicator 1 p := by
  by_cases hpΩ : p ∉ Ω ∩ u ⁻¹' U
  · rw [indicator_of_notMem hpΩ]
    exact basepointIntersectionNumber_eq_zero_of_forall_notMem fun z hz hpz => by
      obtain ⟨hp, hpz⟩ := (hv z (hUS hz) p).1 (Sym.mem_basepointDivisor.1 hpz)
      exact hpΩ ⟨hp, mem_preimage.2 (hpz ▸ hz)⟩
  rw [not_not] at hpΩ
  rw [indicator_of_mem hpΩ, Pi.one_apply]
  let Ω' : Opens ℂ := ⟨Ω, hΩo⟩
  let S' : Opens ℂ := ⟨S, hSo⟩
  have : ConnectedSpace S' := isConnected_iff_connectedSpace.1 hSc
  obtain ⟨f, hf, hdeg⟩ :=
    exists_finiteHolomorphicMap_degree_eq hΩo hSo hSc hud huΩ hp hb hb₁ hn hn₂
  rw [← hf] at hp
  subst hdeg
  -- a single chart of `S'`, the inclusion into `ℂ`, covers `S`
  let e' : OpenPartialHomeomorph S' ℂ := chartAt ℂ (⟨u b, huΩ hb⟩ : S')
  have he' (y : S') : e' y = y := by simp [e', Opens.chartAt_eq, chartAt_self_eq]
  have he's (y : S') : y ∈ e'.source := by simp [e', Opens.chartAt_eq, chartAt_self_eq]
  have hsymm (z : ℂ) (hz : z ∈ S) : e'.symm z = ⟨z, hz⟩ := by
    simpa only [he'] using e'.left_inv (he's ⟨z, hz⟩)
  have hS : S ⊆ e'.target := fun z hz => by
    simpa only [he'] using e'.map_source (he's ⟨z, hz⟩)
  -- on `S`, `v` is the curve of unordered fibres of `f` read in this chart
  have hvG : EqOn v (f.fiberSym hp ((↑) : Ω' → ℂ) ∘ e'.symm) S := fun z hz => by
    have hG (w : ℂ) : w ∈ (f.fiberSym hp ((↑) : Ω' → ℂ) ∘ e'.symm) z ↔ w ∈ Ω ∧ u w = z := by
      simp only [comp_apply, RiemannSurface.FiniteHolomorphicMap.mem_fiberSym, hsymm z hz, hf]
      exact ⟨fun ⟨x, hx, hxw⟩ => hxw ▸ ⟨x.property, congrArg Subtype.val hx⟩,
        fun ⟨hwΩ, hwz⟩ => ⟨⟨w, hwΩ⟩, Subtype.ext hwz, rfl⟩⟩
    exact sym_eq_of_forall_mem_iff_fiber hb₁ (hn₂ z hz) (hv z hz) hG
  -- the inclusion of `Ω'` into `ℂ` is injective, so it has local multiplicity `1`
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((↑) : Ω' → ℂ) :=
    contMDiff_subtypeVal.mdifferentiable one_ne_zero
  have hval (x : Ω') : RiemannSurface.localMultiplicity ((↑) : Ω' → ℂ) x = 1 :=
    (RiemannSurface.localMultiplicity_eq_one_iff (.of_forall hmd)).2
      ⟨univ, univ_mem, Subtype.val_injective.injOn⟩
  have hvalc (x : Ω') : ¬ EventuallyConst ((↑) : Ω' → ℂ) (𝓝 x) :=
    (RiemannSurface.localMultiplicity_pos_iff (.of_forall hmd)).1 (by rw [hval]; exact one_pos)
  -- the only point of `Ω'` over `U` sent to `p` is `p` itself
  have hpt : f ⁻¹' (e'.symm '' U) ∩ ((↑) : Ω' → ℂ) ⁻¹' {p} = {⟨p, hpΩ.1⟩} :=
    Subset.antisymm (fun x hx => Subtype.ext hx.2) <| singleton_subset_iff.2
      ⟨⟨u p, hpΩ.2, by
        rw [hsymm _ (huΩ hpΩ.1), hf]
        exact Subtype.ext (huΩ.val_restrict_apply ⟨p, hpΩ.1⟩).symm⟩, rfl⟩
  -- `v` agrees with the fibre curve near every parameter of `U`, as `S` is open
  rw [basepointIntersectionNumber_def, finsum_mem_congr rfl fun t ht =>
      basepointIntersectionOrder_congr (hvG.eventuallyEq_of_mem (hSo.mem_nhds (hUS ht))),
    ← basepointIntersectionNumber_def,
    f.basepointIntersectionNumber_fiberSym_comp_symm hp (chart_mem_maximalAtlas _) hmd
      (hUS.trans hS) (by rw [hpt]; exact finite_singleton _) fun x _ _ => hvalc x, hpt,
    finsum_mem_singleton, hval, Nat.cast_one]

end TauCeti
