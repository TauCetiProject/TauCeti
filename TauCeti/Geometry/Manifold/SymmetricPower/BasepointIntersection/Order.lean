/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.AffineHyperplane
public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric

/-!
# The intersection order of a curve with the basepoint divisor

For a complex curve `α` and a point `z` of `α`, the basepoint divisor `V_z ⊆ Sym α n` consists of
the unordered tuples containing `z`. In every elementary-symmetric chart that it meets, `V_z` is
an affine hyperplane `ℓ = b` with `ℓ ≠ 0`
(`TauCeti.exists_continuousLinearMap_ne_zero_mem_iff_symChartAt`). The *intersection order* of a
curve `f : ℂ → Sym α n` with `V_z` at a parameter `w`
(`TauCeti.basepointIntersectionOrder`) is the order of vanishing at `w` of `ℓ ∘ C ∘ f - b`, for
the chosen chart `C` at `f w`. It is `0` whenever `f w ∉ V_z`, and exactly then if `C ∘ f` is
analytic at `w`. For `f` continuous at `w`, it is `⊤` exactly when `f` stays in `V_z` near `w`.

For a curve that is holomorphic near `w`, the intersection order is independent of the
coordinates used to compute it: it is the order of vanishing of `H ∘ C ∘ f` for any chosen chart
`C` around `f w` and any analytic local equation `H` of `V_z` in `C` with nonzero differential
(`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt`), in particular for any affine equation
of `V_z` in `C` (`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_sub`). The order can
therefore be read off in whichever chart is convenient. The input is that two local equations of a
hyperplane meet an analytic curve to the same order
(`AnalyticAt.analyticOrderAt_comp_eq_analyticOrderAt_sub`), applied after the analytic change of
elementary-symmetric coordinates (`TauCeti.analyticAt_symChartAt_symm_trans`).

For a holomorphic disk `u` in `Sym^g(Σ)` and a basepoint `z` of a Heegaard diagram, the
multiplicity `n_z(u)` of Ozsváth--Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 2, is the sum of these local orders over the finitely many intersections
of `u` with `V_z` (`TauCeti.finite_basepointDivisor_intersections_of_isPreconnected`), each of
which is positive. That sum is `TauCeti.basepointIntersectionNumber`; identifying it with the
topological intersection number of the homotopy class of `u` with `V_z` is not formalized.

For a curve in `Sym^n ℂ` there is a global equation of `V_p`: a tuple contains `p` exactly when its
monic polynomial vanishes at `p`. So the intersection order at `w` is the order of vanishing of
`t ↦ ∏_{a ∈ f t} (p - a)` at `w`
(`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`), since the elementary
symmetric coordinates of `Sym ℂ n` are analytic in every chosen chart, with analytic inverse.

## Main declarations

* `TauCeti.basepointIntersectionOrder`: the intersection order of a curve with `V_z` at `w`.
* `TauCeti.basepointIntersectionOrder_eq_analyticOrderAt`: it may be computed with any analytic
  local equation of `V_z`, with nonzero differential, in any chosen elementary-symmetric chart.
* `TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_sub`: the special case of an affine
  equation of `V_z` in such a chart.
* `TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`: at a tuple containing `z`,
  the order is that of the product, over the points `a` of the tuple in a coordinate patch of `z`
  with chart `φ`, of `φ z - φ a`.
* `TauCeti.basepointIntersectionOrder_eq_zero_iff` and
  `TauCeti.basepointIntersectionOrder_eq_top_iff`: for a curve analytic in the chosen chart at
  `f w`, the order vanishes exactly off `V_z`; for a curve continuous at `w`, it is infinite
  exactly when the curve lies in `V_z` near `w`.
* `TauCeti.basepointIntersectionOrder_comp`: the order is unchanged by a holomorphic
  reparametrization with nonzero derivative.
* `TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`: in `Sym^n ℂ`, the order is
  that of `t ↦ ∏_{a ∈ f t} (p - a)`.
-/

public section

open Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] {n : ℕ}
  {z : α} {f : ℂ → Sym α n} {w : ℂ}

open Classical in
/-- The **intersection order** of a curve `f : ℂ → Sym α n` with the basepoint divisor `V_z` at a
parameter `w`: the order of vanishing at `w` of `t ↦ ℓ (C (f t)) - b`, where `C` is the chosen
elementary-symmetric chart at `f w` and `ℓ = b`, with `ℓ ≠ 0`, is an affine equation of `V_z` in
`C`. It is `0` when `f w ∉ V_z`. For a curve holomorphic near `w` it does not depend on the chart
or on the local equation (`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt`). -/
noncomputable def basepointIntersectionOrder (z : α) (f : ℂ → Sym α n) (w : ℂ) : ℕ∞ :=
  if h : ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (b : ℂ), ℓ ≠ 0 ∧
      ∀ s ∈ (symChartAt (K := ℂ) (f w)).source,
        s ∈ Sym.basepointDivisor z ↔ ℓ (symChartAt (K := ℂ) (f w) s) = b then
    analyticOrderAt (fun t => h.choose (symChartAt (K := ℂ) (f w) (f t)) - h.choose_spec.choose) w
  else 0

/-- At a point of the basepoint divisor, the intersection order is the order of an affine equation
of the divisor in the chosen chart at that point. -/
private theorem exists_basepointIntersectionOrder_eq (hz : f w ∈ Sym.basepointDivisor z) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (b : ℂ), ℓ ≠ 0 ∧
      (∀ s ∈ (symChartAt (K := ℂ) (f w)).source,
        s ∈ Sym.basepointDivisor z ↔ ℓ (symChartAt (K := ℂ) (f w) s) = b) ∧
      basepointIntersectionOrder z f w =
        analyticOrderAt (fun t => ℓ (symChartAt (K := ℂ) (f w) (f t)) - b) w := by
  have h := exists_continuousLinearMap_ne_zero_mem_iff_symChartAt (K := ℂ) z (f w)
    ⟨f w, mem_symChartAt_source _, hz⟩
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2, by rw [basepointIntersectionOrder, dite_eq_left h]⟩

/-- The intersection order of a curve with the basepoint divisor vanishes at a parameter where the
curve is off the divisor. -/
@[simp]
theorem basepointIntersectionOrder_eq_zero_of_notMem (hz : f w ∉ Sym.basepointDivisor z) :
    basepointIntersectionOrder z f w = 0 := by
  rw [basepointIntersectionOrder]
  split_ifs with h
  · exact analyticOrderAt_eq_zero.2 <| Or.inr fun h0 =>
      hz ((h.choose_spec.choose_spec.2 _ (mem_symChartAt_source _)).2 (sub_eq_zero.1 h0))
  · rfl

/-- **Positivity of the intersection order.** For a curve whose coordinates in the chosen chart
at `f w` are analytic at `w`, the intersection order with the basepoint divisor vanishes exactly
when `f w` is off the divisor. -/
theorem basepointIntersectionOrder_eq_zero_iff
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w) :
    basepointIntersectionOrder z f w = 0 ↔ f w ∉ Sym.basepointDivisor z := by
  refine ⟨fun h hz => ?_, basepointIntersectionOrder_eq_zero_of_notMem⟩
  obtain ⟨ℓ, b, -, hℓ, hord⟩ := exists_basepointIntersectionOrder_eq hz
  have hg : AnalyticAt ℂ (fun t => ℓ (symChartAt (K := ℂ) (f w) (f t)) - b) w :=
    ((ℓ.analyticAt _).comp ha).sub analyticAt_const
  rw [hord, hg.analyticOrderAt_eq_zero] at h
  exact h (sub_eq_zero.2 ((hℓ _ (mem_symChartAt_source _)).1 hz))

/-- The intersection order of a curve continuous at `w` with the basepoint divisor is infinite
exactly when the curve lies in the divisor near `w`. -/
theorem basepointIntersectionOrder_eq_top_iff (hf : ContinuousAt f w) :
    basepointIntersectionOrder z f w = ⊤ ↔ ∀ᶠ t in 𝓝 w, f t ∈ Sym.basepointDivisor z := by
  by_cases hz : f w ∈ Sym.basepointDivisor z
  · obtain ⟨ℓ, b, -, hℓ, hord⟩ := exists_basepointIntersectionOrder_eq hz
    rw [hord, analyticOrderAt_eq_top]
    refine eventually_congr ?_
    filter_upwards [hf.preimage_mem_nhds
      ((symChartAt (K := ℂ) (f w)).open_source.mem_nhds (mem_symChartAt_source _))] with t ht
    rw [hℓ _ ht, sub_eq_zero]
  · rw [basepointIntersectionOrder_eq_zero_of_notMem hz]
    exact iff_of_false ENat.top_ne_zero.symm fun h => hz h.self_of_nhds

/-- **The intersection order is invariant under holomorphic reparametrization.** If `g` is
analytic at `w` with nonzero derivative there, then `f ∘ g` meets the basepoint divisor at `w` to
the same order as `f` does at `g w`. -/
theorem basepointIntersectionOrder_comp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g w)
    (hg' : deriv g w ≠ 0) :
    basepointIntersectionOrder z (f ∘ g) w = basepointIntersectionOrder z f (g w) := by
  simp only [basepointIntersectionOrder, Function.comp_apply]
  split_ifs with h
  · exact analyticOrderAt_comp_of_deriv_ne_zero (f := fun t =>
      h.choose (symChartAt (K := ℂ) (f (g w)) (f t)) - h.choose_spec.choose) hg hg'
  · rfl

/-- The intersection order of a curve with the basepoint divisor at `w` only depends on the germ
of the curve at `w`. -/
theorem basepointIntersectionOrder_congr {g : ℂ → Sym α n} (h : f =ᶠ[𝓝 w] g) :
    basepointIntersectionOrder z f w = basepointIntersectionOrder z g w := by
  rw [basepointIntersectionOrder, basepointIntersectionOrder]
  -- The definition's auxiliary proof takes `f` and `w` separately; name it so that the rewrite of
  -- `f w` reaches its type.
  generalize_proofs hf
  revert hf
  rw [h.eq_of_nhds]
  intro
  split_ifs
  · exact analyticOrderAt_congr (h.mono fun t ht => by simp only [ht])
  · rfl

variable [IsManifold 𝓘(ℂ) 1 α]

/-- A function with nonzero differential keeps a nonzero differential after an
elementary-symmetric change of coordinates. -/
private theorem fderiv_comp_symChartAt_symm_trans_ne_zero {s s' x : Sym α n}
    (hs : x ∈ (symChartAt (K := ℂ) s).source) (hs' : x ∈ (symChartAt (K := ℂ) s').source)
    {H : (Fin n → ℂ) → ℂ} (hH : DifferentiableAt ℂ H (symChartAt (K := ℂ) s' x))
    (hH' : fderiv ℂ H (symChartAt (K := ℂ) s' x) ≠ 0) :
    fderiv ℂ (fun c => H (symChartAt (K := ℂ) s' ((symChartAt (K := ℂ) s).symm c)))
      (symChartAt (K := ℂ) s x) ≠ 0 := by
  set C := symChartAt (K := ℂ) s
  set C' := symChartAt (K := ℂ) s'
  have hT := (analyticAt_symChartAt_symm_trans hs hs').differentiableAt
  have hS := (analyticAt_symChartAt_symm_trans hs' hs).differentiableAt
  have hSx : C (C'.symm (C' x)) = C x := by rw [C'.left_inv hs']
  have hTx : C' (C.symm (C x)) = C' x := by rw [C.left_inv hs]
  -- the transition `T = C' ∘ C.symm` has the right inverse `S = C ∘ C'.symm` near `C' x`, so its
  -- differential at `C x` is surjective
  have hTS : (fun c => C' (C.symm (C (C'.symm c)))) =ᶠ[𝓝 (C' x)] id := by
    filter_upwards [C'.open_target.mem_nhds (C'.map_source hs'),
      (C'.tendsto_symm hs').eventually (C.open_source.mem_nhds hs)] with c hc hc'
    rw [id, C.left_inv hc', C'.right_inv hc]
  have hid : (fderiv ℂ (fun c => C' (C.symm c)) (C x)).comp
      (fderiv ℂ (fun c => C (C'.symm c)) (C' x)) = ContinuousLinearMap.id ℂ _ := by
    rw [← hSx, ← fderiv_fun_comp (C' x) (by rwa [hSx]) hS, hTS.fderiv_eq, fderiv_id]
  intro h0
  apply hH'
  rw [fderiv_fun_comp (C x) (by rwa [hTx]) hT, hTx] at h0
  rw [← ContinuousLinearMap.comp_id (fderiv ℂ H (C' x)), ← hid, ← ContinuousLinearMap.comp_assoc,
    h0, ContinuousLinearMap.zero_comp]

/-- **The intersection order is independent of the chart and of the local equation.** Let `f` be
continuous at `w` with `f w` in the basepoint divisor, and let `s` be a tuple whose chosen
elementary-symmetric chart `C` contains `f w` in its source, in which the coordinates of `f` are
analytic at `w`. If `H` is analytic at `C (f w)` with nonzero differential there, and `H ∘ C`
vanishes on the divisor near `f w`, then the intersection order of `f` with the divisor at `w` is
the order of vanishing of `H ∘ C ∘ f` at `w`. -/
theorem basepointIntersectionOrder_eq_analyticOrderAt {s : Sym α n} (hf : ContinuousAt f w)
    (hs : f w ∈ (symChartAt (K := ℂ) s).source)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) s (f t)) w)
    (hz : f w ∈ Sym.basepointDivisor z) {H : (Fin n → ℂ) → ℂ}
    (hH : AnalyticAt ℂ H (symChartAt (K := ℂ) s (f w)))
    (hH' : fderiv ℂ H (symChartAt (K := ℂ) s (f w)) ≠ 0)
    (hHz : ∀ᶠ x in 𝓝 (f w), x ∈ Sym.basepointDivisor z → H (symChartAt (K := ℂ) s x) = 0) :
    basepointIntersectionOrder z f w =
      analyticOrderAt (fun t => H (symChartAt (K := ℂ) s (f t))) w := by
  obtain ⟨ℓ, b, -, hℓ, hord⟩ := exists_basepointIntersectionOrder_eq hz
  set C₀ := symChartAt (K := ℂ) (f w)
  set C := symChartAt (K := ℂ) s
  have h₀ : f w ∈ C₀.source := mem_symChartAt_source _
  -- the equation `H` read in the chart `C₀`: analytic, with nonzero differential, and vanishing
  -- on the hyperplane `ℓ = b` near `C₀ (f w)`
  have hG : AnalyticAt ℂ (fun c => H (C (C₀.symm c))) (C₀ (f w)) :=
    hH.comp_of_eq (analyticAt_symChartAt_symm_trans h₀ hs) (by rw [C₀.left_inv h₀])
  have hG' : fderiv ℂ (fun c => H (C (C₀.symm c))) (C₀ (f w)) ≠ 0 :=
    fderiv_comp_symChartAt_symm_trans_ne_zero h₀ hs hH.differentiableAt hH'
  have hzero : ∀ᶠ c in 𝓝 (C₀ (f w)), ℓ c = b → H (C (C₀.symm c)) = 0 := by
    filter_upwards [C₀.open_target.mem_nhds (C₀.map_source h₀),
      (C₀.tendsto_symm h₀).eventually hHz] with c hc hcz hcb
    exact hcz ((hℓ _ (C₀.map_target hc)).2 (by rwa [C₀.right_inv hc]))
  rw [hord, ← hG.analyticOrderAt_comp_eq_analyticOrderAt_sub hG'
    (analyticAt_symChartAt_comp_of_analyticAt hf hs h₀ ha) ((hℓ _ h₀).1 hz) hzero]
  refine analyticOrderAt_congr ?_
  filter_upwards [hf.preimage_mem_nhds (C₀.open_source.mem_nhds h₀)] with t ht
  rw [C₀.left_inv ht]

/-- **The intersection order may be computed from any affine equation of the divisor.** If `f` is
continuous at `w` and its coordinates in the chosen chart `C` at a tuple `s` are analytic at `w`,
with `f w` in the source of `C`, then for any affine equation `ℓ = b` of the basepoint
divisor in `C`, the intersection order of `f` with the divisor at `w` is the order of vanishing of
`t ↦ ℓ (C (f t)) - b` at `w`. (When `f w` lies on the divisor, `ℓ` is automatically nonzero, as the
divisor is then a proper hyperplane in the chart; a chart disjoint from the divisor is also
allowed, for instance with `ℓ = 0` and `b = 1`, and both orders are then `0`.) -/
theorem basepointIntersectionOrder_eq_analyticOrderAt_sub {s : Sym α n} (hf : ContinuousAt f w)
    (hs : f w ∈ (symChartAt (K := ℂ) s).source)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) s (f t)) w)
    {ℓ : (Fin n → ℂ) →L[ℂ] ℂ} {b : ℂ}
    (hℓz : ∀ x ∈ (symChartAt (K := ℂ) s).source,
      x ∈ Sym.basepointDivisor z ↔ ℓ (symChartAt (K := ℂ) s x) = b) :
    basepointIntersectionOrder z f w =
      analyticOrderAt (fun t => ℓ (symChartAt (K := ℂ) s (f t)) - b) w := by
  by_cases hz : f w ∈ Sym.basepointDivisor z
  · -- Compare with a nonzero affine equation `ℓ' = b'` of the divisor in the chart.
    obtain ⟨ℓ', b', hℓ', hiff⟩ := exists_continuousLinearMap_ne_zero_mem_iff_symChartAt
      (K := ℂ) z s ⟨f w, hs, hz⟩
    have hH : AnalyticAt ℂ (fun c => ℓ' c - b') (symChartAt (K := ℂ) s (f w)) :=
      (ℓ'.analyticAt _).sub analyticAt_const
    have hH' : fderiv ℂ (fun c => ℓ' c - b') (symChartAt (K := ℂ) s (f w)) ≠ 0 := by
      rwa [fderiv_sub_const, ContinuousLinearMap.fderiv]
    refine (basepointIntersectionOrder_eq_analyticOrderAt hf hs ha hz hH hH' ?_).trans
      (hH.analyticOrderAt_comp_eq_analyticOrderAt_sub hH' ha ((hℓz _ hs).1 hz) ?_)
    · filter_upwards [(symChartAt (K := ℂ) s).open_source.mem_nhds hs] with x hx hxz
      exact sub_eq_zero.2 ((hiff x hx).1 hxz)
    · filter_upwards [(symChartAt (K := ℂ) s).open_target.mem_nhds
        ((symChartAt (K := ℂ) s).map_source hs)] with x hx hxb
      have hx' := (symChartAt (K := ℂ) s).map_target hx
      have h := (hiff _ hx').1 ((hℓz _ hx').2 (by rwa [(symChartAt (K := ℂ) s).right_inv hx]))
      rw [(symChartAt (K := ℂ) s).right_inv hx] at h
      exact sub_eq_zero.2 h
  · rw [basepointIntersectionOrder_eq_zero_of_notMem hz, eq_comm, analyticOrderAt_eq_zero]
    exact Or.inr fun h => hz ((hℓz _ hs).2 (sub_eq_zero.1 h))

open Classical in
/-- **The intersection order as a product over the tuple.** Let `z` be a point of the tuple `f w`.
In the chosen elementary-symmetric chart at `f w`, the basepoint divisor `V_z` is the vanishing of
the monic polynomial of the points of the tuple in an open coordinate patch `V` of `z`, with chart
`φ` of the atlas, evaluated at `φ z`. So the intersection order of `f` with `V_z` at `w` is the
order at `w` of the product, over the points `a` of `f t`, of `φ z - φ a` for `a ∈ V` and of `1`
otherwise. Every point of `f w` lies in an open set equal to `V` or disjoint from it. -/
theorem exists_basepointIntersectionOrder_eq_analyticOrderAt_prod (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t ↦ symChartAt (K := ℂ) (f w) (f t)) w) (hz : z ∈ f w) :
    ∃ (V : Set α) (φ : OpenPartialHomeomorph α ℂ), IsOpen V ∧ z ∈ V ∧ V ⊆ φ.source ∧
      φ ∈ atlas ℂ α ∧ (∀ a ∈ f w, ∃ W, IsOpen W ∧ a ∈ W ∧ (W = V ∨ Disjoint W V)) ∧
      basepointIntersectionOrder z f w = analyticOrderAt
        (fun t ↦ ((f t : Multiset α).map fun a ↦ if a ∈ V then φ z - φ a else 1).prod) w := by
  -- The chosen chart `C` at `f w` is built from disjoint coordinate patches `V i`; the points of
  -- `f w` lie in them, and `z` lies in the patch `V j`, with coordinate `φ`.
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, e, hne, hC⟩ := symChartAt_spec (K := ℂ) (f w)
  set C := symChartAt (K := ℂ) (f w)
  have hsrc (s : Sym α n) : s ∈ C.source ↔ s ∈ Set.range (Sym.sumSubtype V m hm) := by
    rw [hC, symOpenPartialHomeomorph_source]
  obtain ⟨hpatch, -⟩ :=
    (Sym.mem_range_sumSubtype hVdisj hm).1 ((hsrc _).1 (mem_symChartAt_source (f w)))
  obtain ⟨j, hzj⟩ := hpatch z hz
  set φ := chartAt ℂ (j : α)
  -- In `C`, the divisor `V_z` is the affine hyperplane `ℓ = -φ z ^ m j`.
  set ℓ : (Fin n → ℂ) →L[ℂ] ℂ :=
    ∑ k : Fin (m j), φ z ^ (k : ℕ) • ContinuousLinearMap.proj (e ⟨j, k⟩)
  have hℓ (c : Fin n → ℂ) : ℓ c = ∑ k : Fin (m j), c (e ⟨j, k⟩) * φ z ^ (k : ℕ) := by
    simp [ℓ, mul_comm]
  have hℓz : ∀ s ∈ C.source, s ∈ Sym.basepointDivisor z ↔ ℓ (C s) = -φ z ^ m j := by
    intro s hs
    rw [hC] at hs ⊢
    exact mem_iff_sum_smul_proj_symOpenPartialHomeomorph_eq_neg_pow _ V m hm hVo hVsub hVdisj e
      hne hzj hs
  -- Its equation `ℓ + φ z ^ m j` is the product, over the points `a ∈ V j` of the tuple, of
  -- `φ z - φ a`.
  have hval : ∀ s ∈ C.source, ℓ (C s) + φ z ^ m j =
      ((s : Multiset α).map fun a ↦ if a ∈ V j then φ z - φ a else 1).prod := by
    intro s hs
    obtain ⟨p, rfl⟩ := (hsrc s).1 hs
    have hfilter (t : Multiset α) : (t.map fun a ↦ if a ∈ V j then φ z - φ a else 1).prod =
        ((t.filter (· ∈ V j)).map fun a ↦ φ z - φ a).prod := by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih => by_cases ha : a ∈ V j <;> simp [ha, ih]
    rw [hℓ, hfilter, Sym.filter_mem_sumSubtype hVdisj, hC]
    simp only [symOpenPartialHomeomorph_sumSubtype_apply_sigma]
    rw [add_comm, ← TauCeti.Polynomial.eval_monicOfCoeff, ← Sym.toMonic_eq_monicOfCoeff_coeffEquiv,
      Sym.eval_toMonic, Sym.coe_map, Multiset.map_map, Multiset.map_map]
    -- The chart of the patch `V j` is `φ`.
    simp only [Function.comp_def, φ]
  refine ⟨V j, φ, hVo j, hzj, hVsub j, chart_mem_atlas ℂ _, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hpatch a ha
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨V i, hVo i, hi, .inl rfl⟩
    · exact ⟨V i, hVo i, hi, .inr (hVdisj hij)⟩
  rw [basepointIntersectionOrder_eq_analyticOrderAt_sub hf (mem_symChartAt_source _) ha hℓz]
  refine analyticOrderAt_congr ?_
  filter_upwards [hf.preimage_mem_nhds (C.open_source.mem_nhds (mem_symChartAt_source _))]
    with t ht
  rw [sub_neg_eq_add, hval _ ht]

/-! ### Curves in a symmetric power of the plane -/

/-- The elementary symmetric coordinates of `Sym ℂ n` are analytic in the chosen chart at `s`, near
the image of a tuple of its source. -/
private theorem analyticAt_coeffEquiv_comp_symChartAt_symm {s x : Sym ℂ n}
    (hx : x ∈ (symChartAt (K := ℂ) s).source) :
    AnalyticAt ℂ (fun c => Sym.coeffEquiv ℂ n ((symChartAt (K := ℂ) s).symm c))
      (symChartAt (K := ℂ) s x) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  have := isManifold_symChartedSpace (α := ℂ) (n := n)
  set C := symChartAt (K := ℂ) s
  have hC : C ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (Sym ℂ n) := by
    simpa [C] using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) s
  have h := ((contMDiffOn_of_mem_maximalAtlas (Sym.coeffHomeomorph_mem_maximalAtlas n)).comp
    (contMDiffOn_symm_of_mem_maximalAtlas hC) (fun _ _ => trivial)).contDiffOn
  refine ((h.contDiffAt (C.open_target.mem_nhds (C.map_source hx))).analyticAt).congr ?_
  exact .of_forall fun c => by simp [Sym.coeffHomeomorph_apply]

/-- The chosen chart at `s` is analytic in the elementary symmetric coordinates of `Sym ℂ n`, near
the coordinates of a tuple of its source. -/
private theorem analyticAt_symChartAt_comp_coeffEquiv_symm {s x : Sym ℂ n}
    (hx : x ∈ (symChartAt (K := ℂ) s).source) :
    AnalyticAt ℂ (fun d => symChartAt (K := ℂ) s ((Sym.coeffEquiv ℂ n).symm d))
      (Sym.coeffEquiv ℂ n x) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  have := isManifold_symChartedSpace (α := ℂ) (n := n)
  set C := symChartAt (K := ℂ) s
  have hC : C ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (Sym ℂ n) := by
    simpa [C] using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) s
  have hcont : Continuous fun d => (Sym.coeffEquiv ℂ n).symm d :=
    (Sym.coeffHomeomorph ℂ n).symm.continuous.congr (Sym.coeffHomeomorph_symm_apply ℂ n)
  set U := {d | (Sym.coeffEquiv ℂ n).symm d ∈ C.source}
  have h := ((contMDiffOn_of_mem_maximalAtlas hC).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (Sym.coeffHomeomorph_mem_maximalAtlas n)).mono
      (Set.subset_univ U)) (fun d (hd : d ∈ U) => by
        simpa [Sym.coeffHomeomorph_symm_apply, U] using hd)
    ).contDiffOn
  have hU : U ∈ 𝓝 (Sym.coeffEquiv ℂ n x) :=
    hcont.continuousAt.preimage_mem_nhds (C.open_source.mem_nhds (by simpa using hx))
  exact ((h.contDiffAt hU).analyticAt).congr
    (.of_forall fun d => by simp [Sym.coeffHomeomorph_symm_apply])

/-- A function `G` of the elementary symmetric coordinates with nonzero differential at the
coordinates of `x` still has nonzero differential when read in the chosen chart at `s`, since the
change of coordinates has an analytic inverse near `x`. -/
private theorem fderiv_comp_coeffEquiv_comp_symChartAt_symm_ne_zero {s x : Sym ℂ n}
    (hx : x ∈ (symChartAt (K := ℂ) s).source) {G : (Fin n → ℂ) → ℂ}
    (hG : DifferentiableAt ℂ G (Sym.coeffEquiv ℂ n x))
    (hG' : fderiv ℂ G (Sym.coeffEquiv ℂ n x) ≠ 0) :
    fderiv ℂ (fun c => G (Sym.coeffEquiv ℂ n ((symChartAt (K := ℂ) s).symm c)))
      (symChartAt (K := ℂ) s x) ≠ 0 := by
  set C := symChartAt (K := ℂ) s
  set T : (Fin n → ℂ) → Fin n → ℂ := fun c => Sym.coeffEquiv ℂ n (C.symm c)
  set S : (Fin n → ℂ) → Fin n → ℂ := fun d => C ((Sym.coeffEquiv ℂ n).symm d)
  have hTx : T (C x) = Sym.coeffEquiv ℂ n x := by simp only [T, C.left_inv hx]
  have hTa := analyticAt_coeffEquiv_comp_symChartAt_symm hx
  have hSa := analyticAt_symChartAt_comp_coeffEquiv_symm hx
  have hST : S (Sym.coeffEquiv ℂ n x) = C x := by simp [S]
  -- `T ∘ S` is the identity near the coordinates of `x`, so `T` has surjective differential
  have hcont : Continuous fun d => (Sym.coeffEquiv ℂ n).symm d :=
    (Sym.coeffHomeomorph ℂ n).symm.continuous.congr (Sym.coeffHomeomorph_symm_apply ℂ n)
  have hTS : (fun d => T (S d)) =ᶠ[𝓝 (Sym.coeffEquiv ℂ n x)] id := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (C.open_source.mem_nhds
      (by simpa using hx))] with d hd
    simp [T, S, C.left_inv hd]
  have hid : (fderiv ℂ T (C x)).comp (fderiv ℂ S (Sym.coeffEquiv ℂ n x)) =
      ContinuousLinearMap.id ℂ _ := by
    have hTa' : DifferentiableAt ℂ T (S (Sym.coeffEquiv ℂ n x)) := by
      rw [hST]
      exact hTa.differentiableAt
    have h := fderiv_comp (Sym.coeffEquiv ℂ n x) hTa' hSa.differentiableAt
    rw [hST] at h
    rw [← h]
    exact hTS.fderiv_eq.trans fderiv_id
  intro h0
  have hG₀ : DifferentiableAt ℂ G (T (C x)) := by
    rw [hTx]
    exact hG
  rw [show (fun c => G (Sym.coeffEquiv ℂ n (C.symm c))) = G ∘ T from rfl,
    fderiv_comp (C x) hG₀ hTa.differentiableAt] at h0
  rw [show T (C x) = Sym.coeffEquiv ℂ n x from hTx] at h0
  apply hG'
  rw [← ContinuousLinearMap.comp_id (fderiv ℂ G _), ← hid, ← ContinuousLinearMap.comp_assoc, h0,
    ContinuousLinearMap.zero_comp]

/-- For `n ≠ 0`, the value `p ^ n + ∑ i, d i * p ^ i` at `p` of the monic polynomial with lower
coefficients `d` has nonzero differential in `d`: its derivative along the constant coefficient
is `1`. -/
private theorem fderiv_eval_monicOfCoeff_ne_zero (hn : n ≠ 0) (p : ℂ) (d : Fin n → ℂ) :
    fderiv ℂ (fun d : Fin n → ℂ => (Polynomial.monicOfCoeff d).eval p) d ≠ 0 := by
  have h : (fun d : Fin n → ℂ => (Polynomial.monicOfCoeff d).eval p) =
      fun d => p ^ n + ∑ i : Fin n, d i * p ^ (i : ℕ) := funext fun d =>
    Polynomial.eval_monicOfCoeff d p
  have hsum : HasFDerivAt (fun d : Fin n → ℂ => ∑ i : Fin n, d i * p ^ (i : ℕ))
      (∑ i : Fin n, p ^ (i : ℕ) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) d :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i d).mul_const _
  rw [h, (hsum.const_add _).fderiv]
  intro h0
  have h1 := congrArg (fun L => L (Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1)) h0
  simp [Pi.single_apply] at h1

/-- **The intersection order in the plane is the order of `∏ (p - a)`.** Let `f` be a curve in
`Sym^n ℂ`, continuous at `w` and holomorphic there in the chosen elementary-symmetric chart. Its
intersection order with the basepoint divisor `V_p` at `w` is the order of vanishing at `w` of
`t ↦ ∏_{a ∈ f t} (p - a)`, the monic polynomial of the tuple `f t` evaluated at `p`. -/
theorem basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic {f : ℂ → Sym ℂ n} {w : ℂ}
    (hf : ContinuousAt f w) (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (p : ℂ) :
    basepointIntersectionOrder p f w =
      analyticOrderAt (fun t => (Sym.toMonic (f t) : Polynomial ℂ).eval p) w := by
  by_cases hz : f w ∈ Sym.basepointDivisor p
  swap
  · rw [basepointIntersectionOrder_eq_zero_of_notMem hz, eq_comm, analyticOrderAt_eq_zero]
    exact Or.inr fun h0 =>
      hz (Sym.mem_basepointDivisor.2 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0)))
  set C := symChartAt (K := ℂ) (f w)
  have h₀ : f w ∈ C.source := mem_symChartAt_source _
  have hn : n ≠ 0 := by
    rintro rfl
    have h := Sym.mem_basepointDivisor.1 hz
    rw [Sym.eq_nil_of_card_zero (f w)] at h
    exact Sym.notMem_nil p h
  -- In `C`, the divisor `V_p` is cut out by `G ∘ T`, with `T` the change of coordinates to the
  -- elementary symmetric ones and `G d = p ^ n + ∑ i, d i * p ^ i`.
  set G : (Fin n → ℂ) → ℂ := fun d => (Polynomial.monicOfCoeff d).eval p
  have hGa (d : Fin n → ℂ) : AnalyticAt ℂ G d :=
    TauCeti.Polynomial.analyticAt_linearMap_monicOfCoeff (Polynomial.leval p) d
  have hH (c : Fin n → ℂ) :
      (Sym.toMonic (C.symm c) : Polynomial ℂ).eval p = G (Sym.coeffEquiv ℂ n (C.symm c)) := by
    simp only [G, Sym.toMonic_eq_monicOfCoeff_coeffEquiv]
  have hHz : ∀ᶠ x in 𝓝 (f w), x ∈ Sym.basepointDivisor p →
      G (Sym.coeffEquiv ℂ n (C.symm (C x))) = 0 := by
    filter_upwards [C.open_source.mem_nhds h₀] with x hx hxz
    rw [← hH, C.left_inv hx, ← Polynomial.IsRoot.def, ← Sym.mem_iff_isRoot, Sym.mem_coe]
    exact Sym.mem_basepointDivisor.1 hxz
  rw [basepointIntersectionOrder_eq_analyticOrderAt hf h₀ ha hz
    ((hGa _).comp (analyticAt_coeffEquiv_comp_symChartAt_symm h₀))
    (fderiv_comp_coeffEquiv_comp_symChartAt_symm_ne_zero h₀ (hGa _).differentiableAt
      (fderiv_eval_monicOfCoeff_ne_zero hn p _)) hHz]
  refine analyticOrderAt_congr ?_
  filter_upwards [hf.preimage_mem_nhds (C.open_source.mem_nhds h₀)] with t ht
  rw [Function.comp_apply, ← hH, C.left_inv ht]

end TauCeti

end
