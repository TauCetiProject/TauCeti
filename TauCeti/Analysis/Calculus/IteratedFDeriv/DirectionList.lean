/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.List.FinRange
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Iterated directional derivatives along a list of directions

For a list of directions `[v₁, …, vₖ]` in a normed space `E` and a map `f : E → F`, the iterated
directional derivative `iteratedFDerivAlong 𝕜 [v₁, …, vₖ] f` differentiates `f` first in the
direction `vₖ` and last in the direction `v₁`:

`iteratedFDerivAlong 𝕜 (v :: vs) f x = Df'(x) v`, where `f' = iteratedFDerivAlong 𝕜 vs f`.

Mixed partial derivatives `∂_x^α ∂_ξ^β`, indexed by lists of coordinate directions, are the
main example: symbol estimates in microlocal analysis bound them one multi-index at a time.
Each step uses the Fréchet derivative `fderiv`, so for a map which has directional derivatives
but is not differentiable this can differ from iterating Mathlib's `lineDeriv`.

The operation is local. For maps which are `C^k` along a list of `k` directions, it is linear,
commutes with affine changes of variables, over `ℝ` or `ℂ` does not depend on the order of the
directions (by the symmetry of second derivatives), and agrees with Mathlib's `iteratedFDeriv`
evaluated on the directions.

## Main declarations

* `TauCeti.iteratedFDerivAlong`: the iterated directional derivative along a list of directions.
* `ContDiffAt.iteratedFDerivAlong`, `ContDiff.iteratedFDerivAlong`: differentiating a `C^n` map
  along `k` directions gives a map which is `C^m` whenever `m + k ≤ n`.
* `ContDiffOn.iteratedFDerivAlong`, `TauCeti.iteratedFDerivAlong_add_apply_of_isOpen`: the
  same smoothness, and additivity, for maps which are only `C^n` on an open set.
* `ContDiffAt.eventually_hasDerivAt_deriv_slice_right_left`: near a point where a map on
  `E × 𝕜 × F` is `C²`, its second partial derivative in the scalar middle variable is its
  iterated directional derivative along `[(0, 1, 0), (0, 1, 0)]`.
* `ContDiffAt.hasDerivAt_iteratedFDerivAlong_slice_left`,
  `ContDiffOn.iterate_deriv_slice_left_eq_iteratedFDerivAlong`: for a map on `𝕜 × F`, partial
  derivatives in the scalar first variable are iterated directional derivatives along `(1, 0)`.
* `ContDiffAt.hasDerivAt_iteratedFDerivAlong_slice_right`,
  `ContDiffAt.eventually_iteratedFDerivAlong_slice_right_eq`: for a map on `E × 𝕜`, partial
  derivatives in the scalar second variable are iterated directional derivatives along `(0, 1)`,
  and for a map on `E × F` the iterated directional derivatives of its slices are those of the map.
* `TauCeti.tsupport_iteratedFDerivAlong_subset`, `HasCompactSupport.iteratedFDerivAlong`:
  differentiating along a list of directions does not enlarge `tsupport` and preserves compact
  support.
* `TauCeti.iteratedFDerivAlong_const_mul`, `TauCeti.iteratedFDerivAlong_sum`,
  `TauCeti.iteratedFDerivAlong_fun_sum`: linearity over constant left multiples and finite sums.
* `TauCeti.iteratedFDerivAlong_const_smul_field`: scalars from a division semiring pull out of the
  iterated directional derivative of an arbitrary map.
* `TauCeti.iteratedFDerivAlong_map_smul`: scaling the directions `vᵢ` by scalars `cᵢ` multiplies the
  iterated directional derivative by the product of the `cᵢ`.
* `TauCeti.iteratedFDerivAlong_prod_clm_eq_zero`: differentiating a product of fewer than
  `vs.length` continuous linear maps along `vs` vanishes.
* `TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt`: the chain rule for an affine change of
  variables.
* `List.Perm.iteratedFDerivAlong_eq`, `List.Perm.iteratedFDerivAlong_eq_of_contDiffAt`,
  `ContDiffAt.iteratedFDerivAlong_append_comm`: reordering the directions does not change the
  iterated directional derivative (over `ℝ` or `ℂ` for `C^k` maps, and pointwise whenever
  `minSmoothness 𝕜 vs.length ≤ n`).
* `TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv`,
  `ContDiffAt.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv`,
  `ContDiffAt.norm_iteratedFDerivAlong_le`, `ContDiffAt.norm_iteratedFDerivAlong_prod_le`,
  `ContDiffAt.norm_fderiv_fderiv_iteratedFDerivAlong_le`: comparison with `iteratedFDeriv` and its
  norm bounds.
* `ContDiffAt.iteratedFDeriv_comp_perm_of_minSmoothness`,
  `ContDiffAt.domDomCongr_iteratedFDeriv_of_minSmoothness`: symmetry of `iteratedFDeriv` at a
  point when `minSmoothness 𝕜 k ≤ n`.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

variable (𝕜) in
/-- The iterated directional derivative of `f` along the list of directions `vs`, computed with
Fréchet derivatives: the derivative in the direction of the head of the list is taken last, so
`iteratedFDerivAlong 𝕜 (v :: vs) f x = fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f) x v`. -/
def iteratedFDerivAlong : List E → (E → F) → E → F
  | [], f => f
  | v :: vs, f => fun x => fderiv 𝕜 (iteratedFDerivAlong vs f) x v

@[simp]
theorem iteratedFDerivAlong_nil (f : E → F) : iteratedFDerivAlong 𝕜 [] f = f :=
  (rfl)

@[simp]
theorem iteratedFDerivAlong_cons_apply (v : E) (vs : List E) (f : E → F) (x : E) :
    iteratedFDerivAlong 𝕜 (v :: vs) f x = fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f) x v :=
  (rfl)

theorem iteratedFDerivAlong_cons (v : E) (vs : List E) (f : E → F) :
    iteratedFDerivAlong 𝕜 (v :: vs) f = fun x => fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f) x v :=
  (rfl)

/-- Differentiating along `vs ++ ws` differentiates along `ws` first, then along `vs`. -/
theorem iteratedFDerivAlong_append (vs ws : List E) (f : E → F) :
    iteratedFDerivAlong 𝕜 (vs ++ ws) f = iteratedFDerivAlong 𝕜 vs (iteratedFDerivAlong 𝕜 ws f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append, iteratedFDerivAlong_cons, ih, iteratedFDerivAlong_cons]

/-- Differentiating along `vs ++ [w]` differentiates in the direction `w` first, then along `vs`. -/
theorem iteratedFDerivAlong_append_singleton (vs : List E) (w : E) (f : E → F) :
    iteratedFDerivAlong 𝕜 (vs ++ [w]) f = iteratedFDerivAlong 𝕜 vs fun x => fderiv 𝕜 f x w := by
  rw [iteratedFDerivAlong_append, iteratedFDerivAlong_cons, iteratedFDerivAlong_nil]

/-- Every nonempty iterated directional derivative of a constant map vanishes. -/
@[simp]
theorem iteratedFDerivAlong_cons_const (v : E) (vs : List E) (c : F) :
    iteratedFDerivAlong 𝕜 (v :: vs) (fun _ : E => c) = 0 := by
  induction vs generalizing v with
  | nil => funext x; simp
  | cons w ws ih =>
    rw [iteratedFDerivAlong_cons, ih w]
    funext x
    simp

@[simp]
theorem iteratedFDerivAlong_zero (vs : List E) : iteratedFDerivAlong 𝕜 vs (0 : E → F) = 0 := by
  cases vs with
  | nil => rfl
  | cons v vs => exact iteratedFDerivAlong_cons_const v vs 0

/-- Iterated directional derivatives are local: maps which agree near `x` have iterated
directional derivatives which agree near `x`. -/
theorem _root_.Filter.EventuallyEq.iteratedFDerivAlong {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g)
    (vs : List E) : iteratedFDerivAlong 𝕜 vs f =ᶠ[𝓝 x] iteratedFDerivAlong 𝕜 vs g := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [iteratedFDerivAlong_cons_apply, iteratedFDerivAlong_cons_apply,
      (hy.fderiv (𝕜 := 𝕜)).eq_of_nhds]

/-- Every iterated directional derivative of a map vanishing near `x` vanishes at `x`. -/
theorem iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero {f : E → F} {x : E}
    (h : f =ᶠ[𝓝 x] 0) (vs : List E) : iteratedFDerivAlong 𝕜 vs f x = 0 := by
  simpa using (h.iteratedFDerivAlong (𝕜 := 𝕜) vs).eq_of_nhds

variable (𝕜) in
/-- Differentiating along a list of directions does not enlarge the topological support. -/
theorem tsupport_iteratedFDerivAlong_subset (vs : List E) (f : E → F) :
    tsupport (iteratedFDerivAlong 𝕜 vs f) ⊆ tsupport f := by
  induction vs with
  | nil => exact Set.Subset.rfl
  | cons v vs ih => exact (tsupport_fderiv_apply_subset 𝕜 v).trans ih

variable (𝕜) in
/-- Differentiating a compactly supported map along a list of directions preserves compact
support. -/
theorem _root_.HasCompactSupport.iteratedFDerivAlong {f : E → F} (hf : HasCompactSupport f)
    (vs : List E) : HasCompactSupport (iteratedFDerivAlong 𝕜 vs f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedFDerivAlong_subset 𝕜 vs f)

variable {n : ℕ∞ω}

/-- Differentiating a map which is `C^n` at `x` along `k` directions gives a map which is `C^m`
at `x` whenever `m + k ≤ n`. -/
theorem _root_.ContDiffAt.iteratedFDerivAlong {m : ℕ∞ω} {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (vs : List E) (hvs : m + vs.length ≤ n) :
    ContDiffAt 𝕜 m (iteratedFDerivAlong 𝕜 vs f) x := by
  induction vs generalizing m with
  | nil =>
    rw [iteratedFDerivAlong_nil]
    exact hf.of_le (by simpa using hvs)
  | cons v vs ih =>
    rw [iteratedFDerivAlong_cons]
    refine ((ih (m := m + 1) ?_).fderiv_right le_rfl).clm_apply contDiffAt_const
    rwa [List.length_cons, Nat.cast_succ, add_comm (vs.length : ℕ∞ω), ← add_assoc] at hvs

/-- Differentiating a map which is `C^n` on an open set `s` along `k` directions gives a map which
is `C^m` on `s` whenever `m + k ≤ n`. -/
theorem _root_.ContDiffOn.iteratedFDerivAlong {m : ℕ∞ω} {f : E → F} {s : Set E}
    (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s) (vs : List E) (hvs : m + vs.length ≤ n) :
    ContDiffOn 𝕜 m (iteratedFDerivAlong 𝕜 vs f) s :=
  fun _ hx => ((hf.contDiffAt (hs.mem_nhds hx)).iteratedFDerivAlong vs hvs).contDiffWithinAt

theorem _root_.ContDiffOn.differentiableOn_iteratedFDerivAlong {f : E → F} {s : Set E}
    (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s) (vs : List E) (hvs : vs.length < n) :
    DifferentiableOn 𝕜 (iteratedFDerivAlong 𝕜 vs f) s :=
  (hf.iteratedFDerivAlong (m := 1) hs vs (by
    rw [add_comm]
    exact_mod_cast ENat.add_one_natCast_le_withTop_of_lt hvs)).differentiableOn one_ne_zero

/-- Iterated directional derivatives are additive at the points of an open set on which both maps
are `C^k`, for a list of `k` directions. -/
theorem iteratedFDerivAlong_add_apply_of_isOpen {f g : E → F} {s : Set E}
    (hf : ContDiffOn 𝕜 n f s) (hg : ContDiffOn 𝕜 n g s) (hs : IsOpen s) (vs : List E)
    (hvs : vs.length ≤ n) {x : E} (hx : x ∈ s) :
    iteratedFDerivAlong 𝕜 vs (f + g) x =
      iteratedFDerivAlong 𝕜 vs f x + iteratedFDerivAlong 𝕜 vs g x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have hlt : (vs.length : ℕ∞ω) < n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hvs
    have hev : iteratedFDerivAlong 𝕜 vs (f + g) =ᶠ[𝓝 x]
        iteratedFDerivAlong 𝕜 vs f + iteratedFDerivAlong 𝕜 vs g := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact ih hlt.le hy
    rw [iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_add ((hf.differentiableOn_iteratedFDerivAlong hs vs hlt).differentiableAt
        (hs.mem_nhds hx)) ((hg.differentiableOn_iteratedFDerivAlong hs vs hlt).differentiableAt
        (hs.mem_nhds hx))]
    rfl

/-- Differentiating a `C^n` map along `k` directions gives a `C^m` map whenever `m + k ≤ n`. -/
theorem _root_.ContDiff.iteratedFDerivAlong {m : ℕ∞ω} {f : E → F} (hf : ContDiff 𝕜 n f)
    (vs : List E) (hvs : m + vs.length ≤ n) : ContDiff 𝕜 m (iteratedFDerivAlong 𝕜 vs f) :=
  contDiffOn_univ.1 (hf.contDiffOn.iteratedFDerivAlong isOpen_univ vs hvs)

theorem _root_.ContDiff.differentiable_iteratedFDerivAlong {f : E → F} (hf : ContDiff 𝕜 n f)
    (vs : List E) (hvs : vs.length < n) : Differentiable 𝕜 (iteratedFDerivAlong 𝕜 vs f) :=
  differentiableOn_univ.1 (hf.contDiffOn.differentiableOn_iteratedFDerivAlong isOpen_univ vs hvs)

/-- Near a point where `u` is `C²` on a triple product `E × 𝕜 × F`, the second partial derivative
of `u` in its scalar middle variable is its iterated directional derivative along
`[(0, 1, 0), (0, 1, 0)]`. -/
theorem _root_.ContDiffAt.eventually_hasDerivAt_deriv_slice_right_left {u : E × 𝕜 × F → G}
    {p : E × 𝕜 × F} (hu : ContDiffAt 𝕜 2 u p) :
    ∀ᶠ q in 𝓝 p, HasDerivAt (deriv fun t ↦ u (q.1, t, q.2.2))
      (iteratedFDerivAlong 𝕜 [(0, 1, 0), (0, 1, 0)] u q) q.2.1 := by
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt 𝕜 u q ∧
      DifferentiableAt 𝕜 (iteratedFDerivAlong 𝕜 [(0, 1, 0)] u) q := by
    filter_upwards [hu.eventually (by simp)] with q hq
    exact ⟨hq.differentiableAt (by simp),
      (hq.iteratedFDerivAlong (m := 1) _ (by norm_num)).differentiableAt one_ne_zero⟩
  filter_upwards [hd, hd.eventually_nhds] with ⟨a, t, c⟩ ⟨_, hq⟩ hnear
  rw [iteratedFDerivAlong_cons_apply]
  refine (hasDerivAt_slice_right_left hq).congr_of_eventuallyEq ?_
  filter_upwards [((by fun_prop : Continuous fun t' : 𝕜 ↦ (a, t', c)).tendsto t).eventually hnear]
    with t' ht'
  simpa using (hasDerivAt_slice_right_left ht'.1).deriv

/-- Where `u : 𝕜 × F → G` is `C^n`, the partial derivative in the scalar first variable of its
iterated directional derivative along `l`, `l.length < n`, is its iterated directional derivative
along `(1, 0) :: l`. -/
theorem _root_.ContDiffAt.hasDerivAt_iteratedFDerivAlong_slice_left {u : 𝕜 × F → G} {a : 𝕜}
    {b : F} (hu : ContDiffAt 𝕜 n u (a, b)) (l : List (𝕜 × F)) (hl : l.length < n) :
    HasDerivAt (fun s ↦ iteratedFDerivAlong 𝕜 l u (s, b))
      (iteratedFDerivAlong 𝕜 ((1, 0) :: l) u (a, b)) a := by
  rw [iteratedFDerivAlong_cons_apply]
  refine hasDerivAt_slice_left ((hu.iteratedFDerivAlong (m := 1) l ?_).differentiableAt
    one_ne_zero)
  rw [add_comm]
  exact_mod_cast ENat.add_one_natCast_le_withTop_of_lt hl

/-- On an open set `U` on which `u : 𝕜 × F → G` is `C^n`, the `k`-th partial derivative of `u` in
its scalar first variable, `k ≤ n`, is its iterated directional derivative along `k` copies of
`(1, 0)`. -/
theorem _root_.ContDiffOn.iterate_deriv_slice_left_eq_iteratedFDerivAlong {u : 𝕜 × F → G}
    {U : Set (𝕜 × F)} (hu : ContDiffOn 𝕜 n u U) (hU : IsOpen U) {k : ℕ} (hk : k ≤ n) {a : 𝕜}
    {b : F} (hab : (a, b) ∈ U) :
    deriv^[k] (fun s ↦ u (s, b)) a = iteratedFDerivAlong 𝕜 (List.replicate k (1, 0)) u (a, b) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hk' : (k : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast k.lt_succ_self) hk
    have hev : deriv^[k] (fun s ↦ u (s, b)) =ᶠ[𝓝 a]
        fun s ↦ iteratedFDerivAlong 𝕜 (List.replicate k (1, 0)) u (s, b) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hU.mem_nhds hab)] with s hs using ih hk'.le hs
    rw [Function.iterate_succ_apply', hev.deriv_eq, List.replicate_succ]
    exact ((hu.contDiffAt (hU.mem_nhds hab)).hasDerivAt_iteratedFDerivAlong_slice_left _
      (by simpa using hk')).deriv

/-- Where `u : E × 𝕜 → G` is `C^n`, the partial derivative in the scalar second variable of its
iterated directional derivative along `l`, `l.length < n`, is its iterated directional derivative
along `(0, 1) :: l`. -/
theorem _root_.ContDiffAt.hasDerivAt_iteratedFDerivAlong_slice_right {u : E × 𝕜 → G} {a : E}
    {b : 𝕜} (hu : ContDiffAt 𝕜 n u (a, b)) (l : List (E × 𝕜)) (hl : l.length < n) :
    HasDerivAt (fun t ↦ iteratedFDerivAlong 𝕜 l u (a, t))
      (iteratedFDerivAlong 𝕜 ((0, 1) :: l) u (a, b)) b := by
  rw [iteratedFDerivAlong_cons_apply]
  refine hasDerivAt_slice_right ((hu.iteratedFDerivAlong (m := 1) l ?_).differentiableAt
    one_ne_zero)
  rw [add_comm]
  exact_mod_cast ENat.add_one_natCast_le_withTop_of_lt hl

/-- Near a point where `u : E × F → G` is `C^n`, the iterated directional derivative along `l`,
`l.length ≤ n`, of a slice `y ↦ u (a, y)` is the iterated directional derivative of `u` along the
directions `(0, v)` for `v` in `l`. -/
theorem _root_.ContDiffAt.eventually_iteratedFDerivAlong_slice_right_eq {u : E × F → G}
    {p : E × F} (hu : ContDiffAt 𝕜 n u p) (l : List F) (hl : l.length ≤ n) :
    ∀ᶠ q in 𝓝 p, iteratedFDerivAlong 𝕜 l (fun y ↦ u (q.1, y)) q.2 =
      iteratedFDerivAlong 𝕜 (l.map fun v ↦ ((0 : E), v)) u q := by
  induction l with
  | nil => exact .of_forall fun _ ↦ rfl
  | cons v l ih =>
    have hlt : (l.length : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast l.length.lt_succ_self) hl
    filter_upwards [(ih hlt.le).eventually_nhds, (hu.of_le hl).eventually (by simp)]
      with ⟨a, b⟩ hq hu'
    have hd : DifferentiableAt 𝕜 (iteratedFDerivAlong 𝕜 (l.map fun v ↦ ((0 : E), v)) u) (a, b) :=
      (hu'.iteratedFDerivAlong (m := 1) _ (by simp [add_comm])).differentiableAt one_ne_zero
    have hev : iteratedFDerivAlong 𝕜 l (fun y ↦ u (a, y)) =ᶠ[𝓝 b]
        fun y ↦ iteratedFDerivAlong 𝕜 (l.map fun v ↦ ((0 : E), v)) u (a, y) :=
      ((continuous_const.prodMk continuous_id).tendsto' b (a, b) rfl).eventually hq
    rw [iteratedFDerivAlong_cons_apply, hev.fderiv_eq, fderiv_slice_right hd, List.map_cons,
      iteratedFDerivAlong_cons_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

theorem iteratedFDerivAlong_add {f g : E → F} (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g)
    (vs : List E) (hvs : vs.length ≤ n) :
    iteratedFDerivAlong 𝕜 vs (f + g) = iteratedFDerivAlong 𝕜 vs f + iteratedFDerivAlong 𝕜 vs g :=
  funext fun _ => iteratedFDerivAlong_add_apply_of_isOpen hf.contDiffOn hg.contDiffOn isOpen_univ
    vs hvs (Set.mem_univ _)

/-- Iterated directional derivatives are additive over finite sums of maps which are `C^k`, for a
list of `k` directions. -/
theorem iteratedFDerivAlong_sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiff 𝕜 n (f i)) (vs : List E) (hvs : vs.length ≤ n) :
    iteratedFDerivAlong 𝕜 vs (∑ i ∈ s, f i) = ∑ i ∈ s, iteratedFDerivAlong 𝕜 vs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ContDiff 𝕜 n (∑ j ∈ s, f j) := by
      simpa only [Finset.sum_fn] using
        ContDiff.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      iteratedFDerivAlong_add (hf i (Finset.mem_insert_self i s)) hs vs hvs,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem iteratedFDerivAlong_neg (f : E → F) (vs : List E) :
    iteratedFDerivAlong 𝕜 vs (-f) = -iteratedFDerivAlong 𝕜 vs f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    rw [iteratedFDerivAlong_cons_apply, ih]
    exact congrArg (· v) (fderiv_neg (𝕜 := 𝕜) (f := iteratedFDerivAlong 𝕜 vs f) (x := x))

theorem iteratedFDerivAlong_sub {f g : E → F} (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g)
    (vs : List E) (hvs : vs.length ≤ n) :
    iteratedFDerivAlong 𝕜 vs (f - g) = iteratedFDerivAlong 𝕜 vs f - iteratedFDerivAlong 𝕜 vs g := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hlt : (vs.length : ℕ∞ω) < n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hvs
    funext x
    rw [iteratedFDerivAlong_cons_apply, ih hlt.le,
      fderiv_sub (hf.differentiable_iteratedFDerivAlong vs hlt x)
        (hg.differentiable_iteratedFDerivAlong vs hlt x)]
    rfl

theorem iteratedFDerivAlong_const_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass 𝕜 R F]
    [ContinuousConstSMul R F] {f : E → F} (hf : ContDiff 𝕜 n f) (c : R) (vs : List E)
    (hvs : vs.length ≤ n) : iteratedFDerivAlong 𝕜 vs (c • f) = c • iteratedFDerivAlong 𝕜 vs f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hlt : (vs.length : ℕ∞ω) < n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hvs
    funext x
    rw [iteratedFDerivAlong_cons_apply, ih hlt.le,
      fderiv_const_smul (hf.differentiable_iteratedFDerivAlong vs hlt x)]
    rfl

/-- Scalars from a division semiring pull out of iterated directional derivatives, without any
differentiability of the map. -/
theorem iteratedFDerivAlong_const_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (f : E → F) (c : R) (vs : List E) :
    iteratedFDerivAlong 𝕜 vs (c • f) = c • iteratedFDerivAlong 𝕜 vs f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    rw [iteratedFDerivAlong_cons_apply, ih, fderiv_const_smul_field]
    rfl

/-- Scaling the directions `vᵢ` of an iterated directional derivative by scalars `cᵢ` multiplies it
by the product of the `cᵢ`. -/
theorem iteratedFDerivAlong_map_smul {ι : Type*} (f : E → F) (c : ι → 𝕜) (v : ι → E)
    (l : List ι) :
    iteratedFDerivAlong 𝕜 (l.map fun i ↦ c i • v i) f =
      (l.map c).prod • iteratedFDerivAlong 𝕜 (l.map v) f := by
  induction l with
  | nil => simp
  | cons i l ih =>
    funext x
    rw [List.map_cons, iteratedFDerivAlong_cons_apply, ih, fderiv_const_smul_field]
    simp [iteratedFDerivAlong_cons_apply, smul_smul]

/-- Iterated directional derivatives commute with constant left multiplication in a normed ring. -/
theorem iteratedFDerivAlong_const_mul {A : Type*} [NormedRing A] [NormedSpace 𝕜 A]
    [SMulCommClass 𝕜 A A] {f : E → A} (hf : ContDiff 𝕜 n f) (c : A) (vs : List E)
    (hvs : vs.length ≤ n) :
    iteratedFDerivAlong 𝕜 vs (fun z => c * f z) = fun z => c * iteratedFDerivAlong 𝕜 vs f z := by
  simpa only [Pi.smul_def, smul_eq_mul] using
    iteratedFDerivAlong_const_smul (R := A) hf c vs hvs

/-- Pointwise finite-sum form of `TauCeti.iteratedFDerivAlong_sum`. -/
theorem iteratedFDerivAlong_fun_sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiff 𝕜 n (f i)) (vs : List E) (hvs : vs.length ≤ n) (x : E) :
    iteratedFDerivAlong 𝕜 vs (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, iteratedFDerivAlong 𝕜 vs (f i) x := by
  rw [← Finset.sum_fn, iteratedFDerivAlong_sum s hf vs hvs, Finset.sum_apply]

/-- Iterated directional derivatives commute with postcomposition by a continuous linear map. -/
theorem _root_.ContinuousLinearMap.iteratedFDerivAlong_comp_left (L : F →L[𝕜] G) {f : E → F}
    (hf : ContDiff 𝕜 n f) (vs : List E) (hvs : vs.length ≤ n) :
    iteratedFDerivAlong 𝕜 vs (fun x => L (f x)) = fun x => L (iteratedFDerivAlong 𝕜 vs f x) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hlt : (vs.length : ℕ∞ω) < n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hvs
    funext x
    have h : HasFDerivAt (fun y => L (iteratedFDerivAlong 𝕜 vs f y))
        (L.comp (fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f) x)) x :=
      L.hasFDerivAt.comp x (hf.differentiable_iteratedFDerivAlong vs hlt x).hasFDerivAt
    rw [iteratedFDerivAlong_cons_apply, ih hlt.le, h.fderiv]
    rfl

/-- The derivative of a continuous linear map in the direction `v` is the constant `L v`. -/
@[simp]
theorem _root_.ContinuousLinearMap.iteratedFDerivAlong_singleton (L : E →L[𝕜] F) (v : E) :
    iteratedFDerivAlong 𝕜 [v] L = fun _ => L v := by
  funext x
  simp

/-- Every iterated directional derivative of order at least two of a continuous linear map
vanishes. -/
@[simp]
theorem _root_.ContinuousLinearMap.iteratedFDerivAlong_cons_cons (L : E →L[𝕜] F) (u v : E)
    (vs : List E) : iteratedFDerivAlong 𝕜 (u :: v :: vs) L = 0 := by
  induction vs generalizing u v with
  | nil => rw [iteratedFDerivAlong_cons, L.iteratedFDerivAlong_singleton]; funext x; simp
  | cons w ws ih => rw [iteratedFDerivAlong_cons, ih v w]; funext x; simp

/-- Differentiating a product of fewer than `vs.length` continuous linear maps along `vs`
vanishes. -/
theorem iteratedFDerivAlong_prod_clm_eq_zero {α A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    (L : α → E →L[𝕜] A) (t : Finset α) (vs : List E) (ht : t.card < vs.length) :
    iteratedFDerivAlong 𝕜 vs (fun x => ∏ l ∈ t, L l x) = 0 := by
  classical
  induction vs using List.reverseRecOn generalizing t with
  | nil => simp at ht
  | append_singleton vs v ih =>
    have hdf : iteratedFDerivAlong 𝕜 [v] (fun x => ∏ l ∈ t, L l x) =
        ∑ l ∈ t, L l v • fun y => ∏ l' ∈ t.erase l, L l' y := by
      funext y
      have hp := HasFDerivAt.finsetProd (u := t) (g := fun l x => L l x) (x := y)
        fun l _ => (L l).hasFDerivAt
      simpa [Finset.sum_apply, smul_eq_mul, mul_comm] using
        congrArg (fun M : E →L[𝕜] A => M v) hp.fderiv
    rw [iteratedFDerivAlong_append, hdf,
      iteratedFDerivAlong_sum (n := ∞) t
        (f := fun l => L l v • fun y => ∏ l' ∈ t.erase l, L l' y)
        (fun l _ => (contDiff_prod fun l' _ => (L l').contDiff).const_smul (L l v)) vs (by simp)]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [iteratedFDerivAlong_const_smul (n := ∞)
        (contDiff_prod fun l' _ => (L l').contDiff) (L l v) vs (by simp),
      ih (t.erase l) (by have := Finset.card_erase_lt_of_mem hl; simp at ht; omega), smul_zero]

/-- **Chain rule for an affine change of variables.** If `φ` has the constant derivative `L`,
the iterated directional derivative of `f ∘ φ` along `vs` is that of `f` along the image of `vs`
under `L`, evaluated at `φ z`. -/
theorem iteratedFDerivAlong_comp_of_hasFDerivAt {φ : G → E} {L : G →L[𝕜] E}
    (hφ : ∀ z, HasFDerivAt φ L z) {f : E → F} (hf : ContDiff 𝕜 n f) (vs : List G)
    (hvs : vs.length ≤ n) (z : G) :
    iteratedFDerivAlong 𝕜 vs (fun z => f (φ z)) z = iteratedFDerivAlong 𝕜 (vs.map L) f (φ z) := by
  induction vs generalizing z with
  | nil => rfl
  | cons v vs ih =>
    have hlt : ((vs.map L).length : ℕ∞ω) < n := by
      rw [List.length_map]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hvs
    have h : HasFDerivAt (fun y => iteratedFDerivAlong 𝕜 (vs.map L) f (φ y))
        ((fderiv 𝕜 (iteratedFDerivAlong 𝕜 (vs.map L) f) (φ z)).comp L) z :=
      ((hf.differentiable_iteratedFDerivAlong _ hlt) (φ z)).hasFDerivAt.comp z (hφ z)
    rw [List.length_map] at hlt
    rw [iteratedFDerivAlong_cons_apply, funext (ih hlt.le), List.map_cons,
      iteratedFDerivAlong_cons_apply, h.fderiv]
    rfl

/-- At a point `x` where `f` is `C^n` with `(v :: w :: vs).length ≤ n`, differentiating
`iteratedFDerivAlong 𝕜 vs f` in direction `w` followed by direction `v` equals its second
derivative applied to `v` and `w`. -/
theorem _root_.ContDiffAt.iteratedFDerivAlong_cons_cons_apply {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (v w : E) (vs : List E) (hvs : (v :: w :: vs).length ≤ n) :
    iteratedFDerivAlong 𝕜 (v :: w :: vs) f x =
      fderiv 𝕜 (fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f)) x v w := by
  obtain ⟨s, hs, hx, hfs⟩ := hf.contDiffOn' hvs (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfs
  have h2 : ContDiffOn 𝕜 2 (iteratedFDerivAlong 𝕜 vs f) s := hfs.iteratedFDerivAlong hs vs
    (by simp only [List.length_cons]; push_cast; exact le_of_eq (by ring))
  have hd : DifferentiableAt 𝕜 (fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f)) x :=
    ((h2.fderiv_of_isOpen hs (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hs.mem_nhds hx)
  rw [iteratedFDerivAlong_cons_apply, iteratedFDerivAlong_cons,
    fderiv_clm_apply hd (differentiableAt_const w)]
  simp

/-- For a `C^n` map `f` with `(v :: w :: vs).length ≤ n`, differentiating
`iteratedFDerivAlong 𝕜 vs f` in direction `w` followed by direction `v` equals its second
derivative applied to `v` and `w`. -/
theorem iteratedFDerivAlong_cons_cons_apply {f : E → F} (hf : ContDiff 𝕜 n f) (v w : E)
    (vs : List E) (hvs : (v :: w :: vs).length ≤ n) (x : E) :
    iteratedFDerivAlong 𝕜 (v :: w :: vs) f x =
      fderiv 𝕜 (fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f)) x v w :=
  hf.contDiffAt.iteratedFDerivAlong_cons_cons_apply v w vs hvs

/-- At a point `x` where `f` has smoothness at least `minSmoothness 𝕜 (v :: w :: vs).length`, the
first two directions in `v :: w :: vs` can be exchanged. -/
theorem _root_.ContDiffAt.iteratedFDerivAlong_swap_apply {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (v w : E) (vs : List E)
    (hvs : minSmoothness 𝕜 (v :: w :: vs).length ≤ n) :
    iteratedFDerivAlong 𝕜 (v :: w :: vs) f x = iteratedFDerivAlong 𝕜 (w :: v :: vs) f x := by
  have hlen : ((v :: w :: vs).length : ℕ∞ω) ≤ n := le_minSmoothness.trans hvs
  rw [hf.iteratedFDerivAlong_cons_cons_apply _ _ _ hlen,
    hf.iteratedFDerivAlong_cons_cons_apply _ _ _ (by simpa using hlen)]
  obtain ⟨m, hm, hmn, hm_ne⟩ := exist_minSmoothness_le_ne_infty hvs
  obtain ⟨s, hs, hx, hfs⟩ := hf.contDiffOn' hmn (by simp [hm_ne])
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfs
  have h2 : ContDiffOn 𝕜 (minSmoothness 𝕜 2) (iteratedFDerivAlong 𝕜 vs f) s :=
    hfs.iteratedFDerivAlong hs vs (le_of_eq_of_le
      (by rw [← minSmoothness_add]; congr 1; simp only [List.length_cons]; push_cast; ring) hm)
  exact ((h2 x hx).contDiffAt (hs.mem_nhds hx)).isSymmSndFDerivAt le_rfl v w

/-- Over `ℝ` or `ℂ`, the first two directions of a `C^k` map, for a list of `k` directions, can
be exchanged. See `List.Perm.iteratedFDerivAlong_eq` for arbitrary reorderings. -/
theorem iteratedFDerivAlong_swap [IsRCLikeNormedField 𝕜] {f : E → F} (hf : ContDiff 𝕜 n f)
    (v w : E) (vs : List E) (hvs : (v :: w :: vs).length ≤ n) :
    iteratedFDerivAlong 𝕜 (v :: w :: vs) f = iteratedFDerivAlong 𝕜 (w :: v :: vs) f :=
  funext fun x => (hf.contDiffAt (x := x)).iteratedFDerivAlong_swap_apply v w vs
    (by simpa using hvs)

/-- At a point `x` where `f` has smoothness at least `minSmoothness 𝕜 vs.length`, reordering `vs`
does not change the iterated directional derivative. -/
theorem _root_.List.Perm.iteratedFDerivAlong_eq_of_contDiffAt {vs ws : List E}
    (h : vs.Perm ws) {f : E → F} {x : E} (hf : ContDiffAt 𝕜 n f x)
    (hvs : minSmoothness 𝕜 vs.length ≤ n) :
    iteratedFDerivAlong 𝕜 vs f x = iteratedFDerivAlong 𝕜 ws f x := by
  obtain ⟨m, hm, hmn, hm_ne⟩ := exist_minSmoothness_le_ne_infty hvs
  obtain ⟨s, hs, hx, hfs⟩ := hf.contDiffOn' hmn (by simp [hm_ne])
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfs
  suffices ∀ y ∈ s, minSmoothness 𝕜 vs.length ≤ m →
      iteratedFDerivAlong 𝕜 vs f y = iteratedFDerivAlong 𝕜 ws f y from this x hx hm
  clear hvs hm hmn hf
  induction h with
  | nil => exact fun _ _ _ => rfl
  | @cons v l₁ l₂ _ ih =>
    intro y hy hle
    have hev : iteratedFDerivAlong 𝕜 l₁ f =ᶠ[𝓝 y] iteratedFDerivAlong 𝕜 l₂ f :=
      Filter.eventually_of_mem (hs.mem_nhds hy) fun z hz =>
        ih z hz (le_trans (minSmoothness_monotone (by exact_mod_cast Nat.le_succ _)) hle)
    rw [iteratedFDerivAlong_cons_apply, iteratedFDerivAlong_cons_apply, hev.fderiv_eq]
  | swap v w vs =>
    exact fun y hy hle => ((hfs y hy).contDiffAt (hs.mem_nhds hy)).iteratedFDerivAlong_swap_apply
      w v vs hle
  | trans h₁₂ _ ih₁ ih₂ =>
    exact fun y hy hle => (ih₁ y hy hle).trans (ih₂ y hy (h₁₂.length_eq ▸ hle))

/-- Over `ℝ` or `ℂ`, the iterated directional derivative of a `C^k` map along `k` directions does
not depend on the order of the directions. -/
theorem _root_.List.Perm.iteratedFDerivAlong_eq [IsRCLikeNormedField 𝕜] {vs ws : List E}
    (h : vs.Perm ws) {f : E → F} (hf : ContDiff 𝕜 n f) (hvs : vs.length ≤ n) :
    iteratedFDerivAlong 𝕜 vs f = iteratedFDerivAlong 𝕜 ws f :=
  funext fun x => h.iteratedFDerivAlong_eq_of_contDiffAt (hf.contDiffAt (x := x))
    (by simpa using hvs)

/-- At a point `x` where `f` is `C^n` with `k ≤ n`, the iterated directional derivative along
`m 0, …, m (k - 1)` is the `k`-th iterated derivative evaluated on them. -/
theorem _root_.ContDiffAt.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv {f : E → F} {x : E} {k : ℕ}
    (hf : ContDiffAt 𝕜 n f x) (hk : k ≤ n) (m : Fin k → E) :
    iteratedFDerivAlong 𝕜 (List.ofFn m) f x = iteratedFDeriv 𝕜 k f x m := by
  obtain ⟨s, hs, hx, hfs⟩ := hf.contDiffOn' hk (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfs
  suffices ∀ {j : ℕ}, (j : ℕ∞ω) ≤ k → ∀ (u : Fin j → E), ∀ y ∈ s,
      iteratedFDerivAlong 𝕜 (List.ofFn u) f y = iteratedFDeriv 𝕜 j f y u from this le_rfl m x hx
  intro j
  induction j with
  | zero => exact fun _ u _ _ => by simp [Subsingleton.elim u Fin.elim0]
  | succ j ih =>
    intro hj u y hy
    have hlt : (j : ℕ∞ω) < k := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
    have hev : iteratedFDerivAlong 𝕜 (List.ofFn fun i => u i.succ) f =ᶠ[𝓝 y]
        fun z => iteratedFDeriv 𝕜 j f z (fun i => u i.succ) :=
      Filter.eventually_of_mem (hs.mem_nhds hy) fun z hz => ih hlt.le (fun i => u i.succ) z hz
    have hd : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 j f) y :=
      ((hfs y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv hlt
    rw [List.ofFn_succ, iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_iteratedFDeriv_apply hd]
    exact congrArg _ (Fin.cons_self_tail u)

/-- The iterated directional derivative of a `C^k` map along the directions `m 0, …, m (k - 1)` is
the `k`-th iterated derivative evaluated on them. -/
theorem iteratedFDerivAlong_ofFn_eq_iteratedFDeriv {f : E → F} {k : ℕ} (hf : ContDiff 𝕜 k f)
    (m : Fin k → E) (x : E) :
    iteratedFDerivAlong 𝕜 (List.ofFn m) f x = iteratedFDeriv 𝕜 k f x m :=
  hf.contDiffAt.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv le_rfl m

/-- Exchanging two successive blocks of directions does not change the iterated directional
derivative of a sufficiently smooth map. -/
theorem _root_.ContDiffAt.iteratedFDerivAlong_append_comm {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (vs ws : List E)
    (hvs : minSmoothness 𝕜 (vs ++ ws).length ≤ n) :
    iteratedFDerivAlong 𝕜 (vs ++ ws) f x = iteratedFDerivAlong 𝕜 (ws ++ vs) f x :=
  List.perm_append_comm.iteratedFDerivAlong_eq_of_contDiffAt hf hvs

/-- An iterated directional derivative is bounded by the norm of the iterated Fréchet derivative
times the product of the norms of the directions. -/
theorem _root_.ContDiffAt.norm_iteratedFDerivAlong_le {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (vs : List E) (hvs : vs.length ≤ n) :
    ‖iteratedFDerivAlong 𝕜 vs f x‖ ≤ ‖iteratedFDeriv 𝕜 vs.length f x‖ * (vs.map norm).prod := by
  have heq := hf.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hvs vs.get
  rw [List.ofFn_get] at heq
  rw [heq, ← List.ofFn_getElem_eq_map vs norm, List.prod_ofFn]
  exact (iteratedFDeriv 𝕜 vs.length f x).le_opNorm vs.get

/-- An iterated directional derivative along coordinate-axis directions `(u, 0)` and `(0, v)` on
a product `E × F` is bounded by the norm of the iterated Fréchet derivative times the product of
the norms of the directions. -/
theorem _root_.ContDiffAt.norm_iteratedFDerivAlong_prod_le {f : E × F → G} {z : E × F}
    (hf : ContDiffAt 𝕜 n f z) (vs : List (E ⊕ F)) (hvs : vs.length ≤ n) :
    ‖iteratedFDerivAlong 𝕜 (vs.map (Sum.elim (·, 0) (0, ·))) f z‖ ≤
      ‖iteratedFDeriv 𝕜 vs.length f z‖ * (vs.map (Sum.elim norm norm)).prod := by
  have h := hf.norm_iteratedFDerivAlong_le (vs.map (Sum.elim (·, 0) (0, ·)))
    (by rwa [List.length_map])
  rw [List.length_map, List.map_map] at h
  refine h.trans_eq ?_
  congr 2
  refine List.map_congr_left fun v _ => ?_
  cases v <;> simp [Prod.norm_mk]

/-- The second Fréchet derivative of `iteratedFDerivAlong 𝕜 vs f` at `x` has operator norm
bounded by the norm of the `(vs.length + 2)`-th iterated Fréchet derivative times the product of
the norms of `vs`. -/
theorem _root_.ContDiffAt.norm_fderiv_fderiv_iteratedFDerivAlong_le {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (vs : List E) (hvs : ((vs.length + 2 : ℕ) : ℕ∞ω) ≤ n) :
    ‖fderiv 𝕜 (fderiv 𝕜 (iteratedFDerivAlong 𝕜 vs f)) x‖ ≤
      ‖iteratedFDeriv 𝕜 (vs.length + 2) f x‖ * (vs.map norm).prod := by
  have hnonneg : 0 ≤ (vs.map norm).prod :=
    List.prod_nonneg fun _ hr => by rcases List.mem_map.1 hr with ⟨_, _, rfl⟩; exact norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg (norm_nonneg _) hnonneg) fun v w => ?_
  have hlen : ((v :: w :: vs).length : ℕ∞ω) ≤ n := by
    simpa only [List.length_cons, Nat.add_assoc] using hvs
  rw [← hf.iteratedFDerivAlong_cons_cons_apply v w vs hlen]
  have h := hf.norm_iteratedFDerivAlong_le (v :: w :: vs) hlen
  simp only [List.length_cons, List.map_cons, List.prod_cons] at h
  exact h.trans_eq (by ring)

/-- If `f` has smoothness at least `minSmoothness 𝕜 k` at `x` (so `C^k` over `ℝ` or `ℂ`, and `C^ω`
otherwise), then its `k`-th iterated derivative at `x` is symmetric under any permutation of its
input slots. -/
theorem _root_.ContDiffAt.iteratedFDeriv_comp_perm_of_minSmoothness {f : E → F} {x : E} {k : ℕ}
    (hf : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 k ≤ n) (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv 𝕜 k f x (v ∘ σ) = iteratedFDeriv 𝕜 k f x v := by
  have hk : (k : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  rw [← hf.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hk (v ∘ σ),
    ← hf.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hk v]
  exact (σ.ofFn_comp_perm v).iteratedFDerivAlong_eq_of_contDiffAt hf
    (by simpa [List.length_ofFn] using hn)

/-- If `f` has smoothness at least `minSmoothness 𝕜 k` at `x`, then `iteratedFDeriv 𝕜 k f x` is
invariant under `ContinuousMultilinearMap.domDomCongr`. -/
theorem _root_.ContDiffAt.domDomCongr_iteratedFDeriv_of_minSmoothness {f : E → F} {x : E} {k : ℕ}
    (hf : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 k ≤ n) (σ : Equiv.Perm (Fin k)) :
    (iteratedFDeriv 𝕜 k f x).domDomCongr σ = iteratedFDeriv 𝕜 k f x :=
  ContinuousMultilinearMap.ext fun v => hf.iteratedFDeriv_comp_perm_of_minSmoothness hn v σ

end TauCeti
