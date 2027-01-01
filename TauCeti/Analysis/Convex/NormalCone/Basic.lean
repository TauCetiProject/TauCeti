/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import TauCeti.Analysis.Convex.ClosedProperConvex
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Topology.Order.OrderClosed
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Normal cones and the constrained subdifferential sum rule

Let `V` be a real topological vector space and `C ⊆ V`. The **normal cone** of `C` at `u` is the
set `N_C(u) = {f | ∀ v ∈ C, f (v - u) ≤ 0}` of continuous linear functionals
(`TauCeti.normalCone`), and the **indicator** of `C` is the function `ι_C : V → EReal` with value
`0` on `C` and `⊤` outside (`TauCeti.constraintIndicator`). Subgradients are taken for the
evaluation pairing `(v, f) ↦ f v` between `V` and its dual, `(topDualPairing ℝ V).flip`.

For a real energy `E : V → ℝ`, a point `u ∈ C` minimizes `E` on `C` exactly when
`0 ∈ ∂(E + ι_C)(u)` (`TauCeti.isMinOn_iff_zero_mem_subdifferential_add_constraintIndicator`).
The **sum rule** `∂(E + ι_C)(u) = ∂E(u) + N_C(u)`, a case of the Moreau–Rockafellar theorem, holds
at every `u ∈ C` when `C` is convex and `E` is convex and continuous at some point of `C`
(`TauCeti.subdifferential_add_constraintIndicator_eq`); the inclusion `⊇` at `u ∈ C` needs no
hypothesis on `E` or `C` (`TauCeti.subdifferential_add_normalCone_subset`). So a convex energy
continuous at a point of a convex constraint has `0 ∈ ∂E(u) + N_C(u)` at every constrained minimizer
`u`, and more generally `η ∈ ∂E(u) + N_C(u)` at every constrained minimizer of `E - η`.

The proof of `⊆` separates. For `f ∈ ∂(E + ι_C)(u)`, the tilted energy
`g v = E v - E u - f (v - u)` is nonnegative on `C` and vanishes at `u`, so the interior of the
strict epigraph of `g` misses the convex set `{(v, t) | v ∈ C, t ≤ 0}` of `V × ℝ`. Continuity of
`E` at `x₀ ∈ C` puts `(x₀, g x₀ + 1)` in that interior, so the geometric Hahn–Banach theorem
gives a functional `(v, t) ↦ ℓ v + λ t` separating the two sets. Testing at `(x₀, t)` for large
`t` shows `λ < 0`, so the separating hyperplane is not vertical. Dividing by `-λ` gives `h` with
`g v ≥ h (v - u)` everywhere and `h (w - u) ≥ 0` on `C`: then `f + h ∈ ∂E(u)` and `-h ∈ N_C(u)`.

## Main declarations

* `TauCeti.normalCone C u`: the normal cone `N_C(u)`, a `PointedCone` defined as the dual cone
  `PointedCone.dual` of `u - C`; `TauCeti.normalCone_univ` and
  `TauCeti.normalCone_anti` give the unconstrained case and restriction, and
  `TauCeti.normalCone_image_add` translation; a normal functional vanishes along directions in
  which `C` extends both ways (`TauCeti.apply_eq_zero_of_mem_normalCone`), and the normal
  functionals of a pointed cone at one of its points `u` are the functionals nonpositive on the
  cone that vanish at `u` (`TauCeti.mem_normalCone_pointedCone_iff`);
  `TauCeti.normalCone_closure` says that closing the set does not change the cone.
* `Convex.setOf_normalCone_eq`: the points of a convex set with a given normal cone form a convex
  set.
* `TauCeti.normalCone_eq_bot_of_mem_interior`: the normal cone at an interior point is `{0}`; for a
  convex set with nonempty interior this characterizes the interior
  (`Convex.normalCone_eq_bot_iff`).
* `TauCeti.constraintIndicator C`: the indicator `ι_C`;
  `TauCeti.subdifferential_constraintIndicator` identifies `∂ι_C(u)` with `N_C(u)` for `u ∈ C`.
* `TauCeti.isMinOn_iff_zero_mem_subdifferential_add_constraintIndicator`: constrained minima.
* `TauCeti.subdifferential_add_normalCone_subset` and
  `TauCeti.subdifferential_add_constraintIndicator_eq`: the sum rule.
* `TauCeti.isMinOn_sub_iff_mem_subdifferential_add_normalCone`: with a linear term, a point `u ∈ C`
  minimizes `E - η` on `C` exactly when `η ∈ ∂E(u) + N_C(u)`, under the hypotheses of the sum rule
  (the converse direction holds with no hypothesis on `E` or `C`:
  `TauCeti.isMinOn_sub_of_mem_subdifferential_add_normalCone`);
  `TauCeti.zero_mem_subdifferential_add_normalCone_of_isMinOn` is the case `η = 0`.
* `TauCeti.constraintIndicator_add_constraintIndicator`: `ι_C + ι_D = ι_{C ∩ D}`.
* `TauCeti.convex_epigraph_constraintIndicator` and
  `TauCeti.lowerSemicontinuous_constraintIndicator`: the indicator of a closed convex set is a
  closed convex function, never `⊥`, to which the Fenchel–Moreau theorem applies;
  `TauCeti.closedProperConvex_constraintIndicator_iff`: `ι_C` is closed proper convex exactly when
  `C` is nonempty, closed and convex.

## References

* I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, Classics in Applied
  Mathematics 28, SIAM 1999, Chapter I, §5, Proposition 5.6.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §23,
  Theorem 23.8.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Proposition 6.44(ii), p. 127.
-/

public section

noncomputable section

open Set Topology Pointwise

namespace TauCeti

section Indicator

variable {X : Type*}

/-- The indicator `ι_C` of a set `C` in convex analysis: `0` on `C` and `⊤` outside. -/
def constraintIndicator (C : Set X) (v : X) : EReal := by
  classical
  exact if v ∈ C then 0 else ⊤

/-- The indicator vanishes on the set. -/
@[simp]
theorem constraintIndicator_of_mem {C : Set X} {v : X} (hv : v ∈ C) :
    constraintIndicator C v = 0 := by
  simp [constraintIndicator, hv]

/-- The indicator is `⊤` off the set. -/
@[simp]
theorem constraintIndicator_of_notMem {C : Set X} {v : X} (hv : v ∉ C) :
    constraintIndicator C v = ⊤ := by
  simp [constraintIndicator, hv]

/-- A real energy plus the indicator of `C` is the energy on `C` and `⊤` outside. -/
theorem coe_add_constraintIndicator (E : X → ℝ) (C : Set X) [DecidablePred (· ∈ C)] :
    (fun v ↦ (E v : EReal) + constraintIndicator C v) =
      fun v ↦ if v ∈ C then (E v : EReal) else ⊤ := by
  funext v
  by_cases hv : v ∈ C <;> simp [hv]

/-- The sum of two indicators is the indicator of the intersection: `ι_C + ι_D = ι_{C ∩ D}`. -/
@[simp]
theorem constraintIndicator_add_constraintIndicator (C D : Set X) (v : X) :
    constraintIndicator C v + constraintIndicator D v = constraintIndicator (C ∩ D) v := by
  by_cases hC : v ∈ C <;> by_cases hD : v ∈ D <;> simp [hC, hD]

/-- The indicator takes the value `⊤` exactly off the set. -/
@[simp]
theorem constraintIndicator_eq_top_iff {C : Set X} {v : X} :
    constraintIndicator C v = ⊤ ↔ v ∉ C := by
  by_cases hv : v ∈ C <;> simp [hv]

/-- The indicator vanishes exactly on the set. -/
@[simp]
theorem constraintIndicator_eq_zero_iff {C : Set X} {v : X} :
    constraintIndicator C v = 0 ↔ v ∈ C := by
  by_cases hv : v ∈ C <;> simp [hv]

/-- The indicator is nonpositive exactly on the set. -/
@[simp]
theorem constraintIndicator_nonpos_iff {C : Set X} {v : X} :
    constraintIndicator C v ≤ 0 ↔ v ∈ C := by
  by_cases hv : v ∈ C <;> simp [hv]

/-- The indicator never takes the value `⊥`. -/
theorem constraintIndicator_ne_bot (C : Set X) (v : X) : constraintIndicator C v ≠ ⊥ := by
  by_cases hv : v ∈ C <;> simp [hv]

/-- The indicator determines the set. -/
theorem constraintIndicator_injective :
    Function.Injective (constraintIndicator : Set X → X → EReal) := fun C D h ↦ by
  ext v
  simpa only [constraintIndicator_eq_top_iff, eq_iff_iff, not_iff_not] using
    congrArg (· = ⊤) (congrFun h v)

/-- The indicator of `C` is the indicator function of the complement with value `⊤`. -/
theorem constraintIndicator_eq_indicator (C : Set X) :
    constraintIndicator C = Cᶜ.indicator fun _ ↦ ⊤ := by
  funext v
  by_cases hv : v ∈ C <;> simp [hv]

/-- The indicator of a closed set is lower semicontinuous. -/
theorem lowerSemicontinuous_constraintIndicator [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) : LowerSemicontinuous (constraintIndicator C) := by
  rw [constraintIndicator_eq_indicator]
  exact hC.isOpen_compl.lowerSemicontinuous_indicator le_top

/-- The real epigraph of the indicator of `C` is `C ×ˢ [0, ∞)`, so it is convex when `C` is. -/
theorem convex_epigraph_constraintIndicator [AddCommMonoid X] [SMul ℝ X] {C : Set X}
    (hC : Convex ℝ C) : Convex ℝ {p : X × ℝ | constraintIndicator C p.1 ≤ p.2} := by
  have h : {p : X × ℝ | constraintIndicator C p.1 ≤ p.2} = C ×ˢ Ici 0 := by
    ext ⟨v, r⟩
    by_cases hv : v ∈ C <;> simp [hv]
  rw [h]
  exact hC.prod (convex_Ici 0)

/-- The indicator `ι_C` is closed proper convex exactly when `C` is nonempty, closed and
convex. -/
theorem closedProperConvex_constraintIndicator_iff [TopologicalSpace X] [AddCommMonoid X]
    [SMul ℝ X] {C : Set X} :
    ClosedProperConvex (constraintIndicator C) ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hne, hcl, hcv⟩ ↦
    ⟨convex_epigraph_constraintIndicator hcv, lowerSemicontinuous_constraintIndicator hcl,
      constraintIndicator_ne_bot C, ?_⟩⟩
  · simpa [Set.Nonempty] using h.exists_ne_top
  · -- `C` is the sublevel set of `ι_C` at height `0`.
    simpa [preimage, Iic] using h.lowerSemicontinuous.isClosed_preimage 0
  · -- `C` is the effective domain of `ι_C`.
    simpa using convex_setOf_ne_top h.convex_epigraph
  · simpa [Set.Nonempty] using hne

end Indicator

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The normal cone `N_C(u) = {f | ∀ v ∈ C, f (v - u) ≤ 0}` of a set `C` at a point `u`: the dual
cone of the translate `u - C` for the evaluation pairing. -/
def normalCone (C : Set V) (u : V) : PointedCone ℝ (StrongDual ℝ V) :=
  PointedCone.dual (topDualPairing ℝ V).flip ((u - ·) '' C)

/-- The defining condition of the normal cone. -/
@[simp]
theorem mem_normalCone_iff {C : Set V} {u : V} {f : StrongDual ℝ V} :
    f ∈ normalCone C u ↔ ∀ v ∈ C, f (v - u) ≤ 0 := by
  simp only [normalCone, PointedCone.mem_dual, forall_mem_image, LinearMap.flip_apply,
    topDualPairing_apply]
  refine forall₂_congr fun v _ ↦ ?_
  rw [← neg_sub, map_neg, neg_nonneg]

/-- Enlarging the set shrinks the normal cone: `C ⊆ D` gives `N_D(u) ≤ N_C(u)`. -/
@[gcongr]
theorem normalCone_anti {C D : Set V} (h : C ⊆ D) (u : V) : normalCone D u ≤ normalCone C u :=
  PointedCone.dual_anti (image_mono h)

/-- **The unconstrained case**: the normal cone of the whole space is `⊥ = {0}`. -/
@[simp]
theorem normalCone_univ (u : V) : normalCone (univ : Set V) u = ⊥ := by
  rw [normalCone, image_univ_of_surjective fun w ↦ ⟨u - w, sub_sub_cancel u w⟩,
    PointedCone.dual_univ, Submodule.zero_eq_bot]
  intro f g hfg
  ext v
  exact LinearMap.congr_fun hfg v

/-- **Translation**: the normal cone of `C + a` at `u + a` is the normal cone of `C` at `u`. -/
theorem normalCone_image_add (C : Set V) (u a : V) :
    normalCone ((· + a) '' C) (u + a) = normalCone C u := by
  ext f
  simp only [mem_normalCone_iff, forall_mem_image, add_sub_add_right_eq_sub]

/-- A normal functional at `u` vanishes in every direction `v` with `u + v` and `u - v` in `C`;
for instance on the direction of an affine subspace `C` through `u`. -/
theorem apply_eq_zero_of_mem_normalCone {C : Set V} {u v : V} {f : StrongDual ℝ V}
    (hf : f ∈ normalCone C u) (h₁ : u + v ∈ C) (h₂ : u - v ∈ C) : f v = 0 := by
  have h₁ := mem_normalCone_iff.1 hf _ h₁
  have h₂ := mem_normalCone_iff.1 hf _ h₂
  simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, neg_nonpos] at h₁ h₂
  linarith

/-- **The normal cone of a cone.** A functional is normal to a pointed cone `K` at a point `u ∈ K`
if and only if it is nonpositive on `K` and vanishes at `u`. -/
theorem mem_normalCone_pointedCone_iff {K : PointedCone ℝ V} {u : V} (hu : u ∈ K)
    {f : StrongDual ℝ V} : f ∈ normalCone (K : Set V) u ↔ (∀ v ∈ K, f v ≤ 0) ∧ f u = 0 := by
  constructor
  · intro hf
    have hfu : f u = 0 :=
      apply_eq_zero_of_mem_normalCone hf (K.add_mem hu hu) (by simp)
    exact ⟨fun v hv ↦ by simpa [hfu] using mem_normalCone_iff.1 hf v hv, hfu⟩
  · rintro ⟨hf, hfu⟩
    exact mem_normalCone_iff.2 fun v hv ↦ by simpa [hfu] using hf v hv

/-- **The points of a convex set with a given normal cone form a convex set.** A functional is
normal to `C` at an interior point of a segment in `C` exactly when it is normal at both ends, so
the normal cone is constant along a segment whose ends have the same normal cone. For a polytope
these sets are the relative interiors of the faces. -/
theorem _root_.Convex.setOf_normalCone_eq {C : Set V} (hC : Convex ℝ C)
    (K : PointedCone ℝ (StrongDual ℝ V)) : Convex ℝ {u ∈ C | normalCone C u = K} := by
  refine convex_iff_openSegment_subset.2 ?_
  rintro x ⟨hx, rfl⟩ y ⟨hy, hxy⟩ _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hC hx hy ha.le hb.le hab, SetLike.ext fun f ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩⟩
  · have hfx := mem_normalCone_iff.1 hf x hx
    have hfy := mem_normalCone_iff.1 hf y hy
    refine mem_normalCone_iff.2 fun v hv ↦ ?_
    have hfv := mem_normalCone_iff.1 hf v hv
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at hfx hfy hfv ⊢
    -- `f` is at most `f (a x + b y)` at `x` and `y`, so it takes this value at `x`.
    obtain rfl : b = 1 - a := by linarith
    nlinarith
  · have hfy := mem_normalCone_iff.1 (hxy ▸ hf)
    refine mem_normalCone_iff.2 fun v hv ↦ ?_
    have h₁ := mem_normalCone_iff.1 hf v hv
    have h₂ := hfy v hv
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h₁ h₂ ⊢
    obtain rfl : b = 1 - a := by linarith
    nlinarith

/-- The normal cone is closed for any topology on the dual in which evaluations are
continuous. -/
theorem isClosed_normalCone [TopologicalSpace (StrongDual ℝ V)]
    (h : ∀ v : V, Continuous fun f : StrongDual ℝ V ↦ f v) (C : Set V) (u : V) :
    IsClosed (normalCone C u : Set (StrongDual ℝ V)) :=
  PointedCone.isClosed_dual h

/-- Taking the closure of a set does not change its normal cones. -/
@[simp]
theorem normalCone_closure (C : Set V) (u : V) : normalCone (closure C) u = normalCone C u := by
  refine le_antisymm (normalCone_anti subset_closure u) fun f hf ↦ ?_
  have hle : C ⊆ {v | f v ≤ f u} := fun v hv ↦ by
    simpa only [mem_ofPred_eq, map_sub, sub_nonpos] using mem_normalCone_iff.1 hf v hv
  refine mem_normalCone_iff.2 fun v hv ↦ ?_
  have h : f v ≤ f u := closure_minimal hle (isClosed_le f.continuous continuous_const) hv
  rwa [map_sub, sub_nonpos]

/-- The normal cone of a set at an interior point is `⊥ = {0}`. -/
theorem normalCone_eq_bot_of_mem_interior [SeparatelyContinuousAdd V] [ContinuousSMul ℝ V]
    {C : Set V} {u : V} (hu : u ∈ interior C) : normalCone C u = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  -- In every direction `v`, the point `u + t • v` stays in `C` for small `t > 0`.
  have hle (v : V) : f v ≤ 0 := by
    obtain ⟨t, htC, ht⟩ := (((tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) u v).eventually
      (mem_interior_iff_mem_nhds.1 hu)).and self_mem_nhdsWithin).exists
    have h := mem_normalCone_iff.1 hf _ htC
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right h ht
  ext v
  have hneg := hle (-v)
  rw [map_neg, neg_nonpos] at hneg
  exact le_antisymm (hle v) hneg

/-- For a convex set with nonempty interior, the normal cone at a point is `⊥ = {0}` exactly when
the point is interior. Without interior points this fails: a dense proper subspace has normal cone
`⊥` everywhere. -/
theorem _root_.Convex.normalCone_eq_bot_iff [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {C : Set V} (hC : Convex ℝ C) (hne : (interior C).Nonempty) {u : V} :
    normalCone C u = ⊥ ↔ u ∈ interior C := by
  refine ⟨fun h ↦ ?_, normalCone_eq_bot_of_mem_interior⟩
  by_contra hu
  obtain ⟨f, hf, hfC⟩ := geometric_hahn_banach_of_nonempty_interior_point hC hu hne
  have hfN : f ∈ normalCone C u := mem_normalCone_iff.2 fun v hv ↦ by
    rw [map_sub]
    exact sub_nonpos.2 (hfC v hv)
  rw [h] at hfN
  exact hf ((Submodule.mem_bot _).1 hfN)

/-- A subgradient of `E + ι_C` at a point `u` of `C` is a functional `f` with
`E u + f (v - u) ≤ E v` on `C`. -/
theorem mem_subdifferential_add_constraintIndicator_iff {E : V → ℝ} {C : Set V} {u : V}
    (hu : u ∈ C) {f : StrongDual ℝ V} :
    f ∈ subdifferential (topDualPairing ℝ V).flip
        (fun v ↦ (E v : EReal) + constraintIndicator C v) u ↔
      ∀ v ∈ C, E u + f (v - u) ≤ E v := by
  classical
  rw [coe_add_constraintIndicator, mem_subdifferential_ite_iff _ hu]
  simp only [LinearMap.flip_apply, topDualPairing_apply]

/-- The subdifferential of `E + ι_C` is empty off `C`. -/
theorem subdifferential_add_constraintIndicator_of_notMem (E : V → ℝ) {C : Set V} {u : V}
    (hu : u ∉ C) :
    subdifferential (topDualPairing ℝ V).flip (fun v ↦ (E v : EReal) + constraintIndicator C v) u =
      ∅ :=
  subdifferential_eq_empty_of_eq_top _ (by simp [hu])

/-- The subdifferential of the indicator of `C` at a point of `C` is the normal cone. -/
theorem subdifferential_constraintIndicator {C : Set V} {u : V} (hu : u ∈ C) :
    subdifferential (topDualPairing ℝ V).flip (constraintIndicator C) u = normalCone C u := by
  have hfun : constraintIndicator C =
      fun v ↦ (((fun _ : V ↦ (0 : ℝ)) v : ℝ) : EReal) + constraintIndicator C v := by
    funext v
    simp
  ext f
  rw [hfun, mem_subdifferential_add_constraintIndicator_iff hu]
  simp

/-- The subdifferential of the indicator of `C` is empty off `C`. -/
theorem subdifferential_constraintIndicator_of_notMem {C : Set V} {u : V} (hu : u ∉ C) :
    subdifferential (topDualPairing ℝ V).flip (constraintIndicator C) u = ∅ :=
  subdifferential_eq_empty_of_eq_top _ (constraintIndicator_of_notMem hu)

/-- **Constrained minima.** A point `u ∈ C` minimizes a real energy `E` on `C` exactly when
`0 ∈ ∂(E + ι_C)(u)`. No convexity is needed. -/
theorem isMinOn_iff_zero_mem_subdifferential_add_constraintIndicator {E : V → ℝ} {C : Set V}
    {u : V} (hu : u ∈ C) :
    IsMinOn E C u ↔
      0 ∈ subdifferential (topDualPairing ℝ V).flip
        (fun v ↦ (E v : EReal) + constraintIndicator C v) u := by
  rw [mem_subdifferential_add_constraintIndicator_iff hu, isMinOn_iff]
  simp

/-- **The sum rule, easy inclusion**: `∂E(u) + N_C(u) ⊆ ∂(E + ι_C)(u)` at every point `u ∈ C`, with
no hypothesis on `E` or `C`. -/
theorem subdifferential_add_normalCone_subset {E : V → ℝ} {C : Set V} {u : V} (hu : u ∈ C) :
    subdifferential (topDualPairing ℝ V).flip (fun v ↦ (E v : EReal)) u + normalCone C u ⊆
      subdifferential (topDualPairing ℝ V).flip
        (fun v ↦ (E v : EReal) + constraintIndicator C v) u := by
  rintro _ ⟨f, hf, h, hh, rfl⟩
  rw [mem_subdifferential_add_constraintIndicator_iff hu]
  intro v hv
  have h₁ := (mem_subdifferential_coe_iff _ E).1 hf v
  have h₂ := mem_normalCone_iff.1 hh v hv
  simp only [LinearMap.flip_apply, topDualPairing_apply, add_apply] at h₁ ⊢
  linarith

/-- **Minima with a linear term, unconditional direction**: if `η ∈ ∂E(u) + N_C(u)`, then `E - η` is
on `C` at least its value at `u`. So `u` minimizes `E - η` on `C` if `u ∈ C`. No hypothesis on `E`
or `C` is needed. -/
theorem isMinOn_sub_of_mem_subdifferential_add_normalCone {E : V → ℝ} {C : Set V} {u : V}
    {η : StrongDual ℝ V}
    (hη : η ∈ subdifferential (topDualPairing ℝ V).flip (fun v ↦ (E v : EReal)) u +
      normalCone C u) :
    IsMinOn (fun v ↦ E v - η v) C u := by
  obtain ⟨g, hg, n, hn, rfl⟩ := hη
  refine isMinOn_iff.2 fun v hv ↦ ?_
  have h₁ := (mem_subdifferential_coe_iff _ E).1 hg v
  have h₂ := mem_normalCone_iff.1 hn v hv
  simp only [LinearMap.flip_apply, topDualPairing_apply, add_apply] at h₁ ⊢
  linarith [map_sub g v u, map_sub n v u]

section SumRule

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- The last step of the separation: a nonvertical functional `(v, t) ↦ ℓ v + λ t`, `λ < 0`,
bounded by `c` on the graph of `g` and below by `c` on `C × {0}`, gives `h = ℓ / (-λ)` with
`g v ≥ h (v - u)` and `h (w - u) ≥ 0` on `C`, when `g u = 0`. -/
private theorem exists_le_and_nonneg_of_le {g : V → ℝ} {C : Set V} {u : V} {ℓ : StrongDual ℝ V}
    {lam c : ℝ} (hlam : lam < 0) (hle : ∀ v, ℓ v + lam * g v ≤ c) (hC : ∀ w ∈ C, c ≤ ℓ w)
    (huC : u ∈ C) (hgu : g u = 0) :
    ∃ h : StrongDual ℝ V, (∀ v, h (v - u) ≤ g v) ∧ ∀ w ∈ C, 0 ≤ h (w - u) := by
  have hu := hle u
  rw [hgu, mul_zero, add_zero] at hu
  have hcu := hC u huC
  refine ⟨(-lam)⁻¹ • ℓ, fun v ↦ ?_, fun w hw ↦ ?_⟩
  · have h := hle v
    rw [smul_apply, smul_eq_mul, map_sub, inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · rw [smul_apply, smul_eq_mul, map_sub]
    exact mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith [hC w hw])

/-- **Separation for the sum rule.** If a convex real function `g`, continuous at a point `x₀` of
a convex set `C`, is nonnegative on `C` and vanishes at `u ∈ C`, then there is a continuous linear
functional `h` with `g v ≥ h (v - u)` everywhere and `h (w - u) ≥ 0` on `C`. -/
theorem exists_le_and_nonneg_of_convexOn {g : V → ℝ} (hg : ConvexOn ℝ univ g) {C : Set V}
    (hC : Convex ℝ C) {x₀ u : V} (hx₀ : x₀ ∈ C) (hgx₀ : ContinuousAt g x₀) (hu : u ∈ C)
    (hgu : g u = 0) (hgC : ∀ w ∈ C, 0 ≤ g w) :
    ∃ h : StrongDual ℝ V, (∀ v, h (v - u) ≤ g v) ∧ ∀ w ∈ C, 0 ≤ h (w - u) := by
  set K : Set (V × ℝ) := {p | g p.1 < p.2}
  set T : Set (V × ℝ) := {p | p.1 ∈ C ∧ p.2 ≤ 0}
  have hKc : Convex ℝ K := by simpa using hg.convex_strict_epigraph
  have hTc : Convex ℝ T := hC.prod (convex_Iic 0)
  -- The point `(x₀, g x₀ + 1)` is interior to the strict epigraph.
  have hint : (x₀, g x₀ + 1) ∈ interior K := hgx₀.mem_interior_strict_epigraph (lt_add_one _)
  have hdisj : Disjoint (interior K) T := by
    refine Set.disjoint_left.2 fun p hpK hpT ↦ ?_
    have : g p.1 < p.2 := interior_subset hpK
    have := hgC p.1 hpT.1
    linarith [hpT.2]
  obtain ⟨φ, c, hφK, hφT⟩ :=
    geometric_hahn_banach_open hKc.interior isOpen_interior hTc hdisj
  -- Write `φ (v, t) = ℓ v + λ t`.
  set ℓ : StrongDual ℝ V := φ.comp (ContinuousLinearMap.inl ℝ V ℝ) 
  set lam : ℝ := φ (0, 1) 
  have hφ (v : V) (t : ℝ) : φ (v, t) = ℓ v + lam * t := by
    have hvt : ((v, t) : V × ℝ) = (v, 0) + t • (0, 1) := by ext <;> simp
    rw [hvt, map_add, map_smul]
    simp [ℓ, lam, mul_comm]
  -- `φ ≤ c` on the whole strict epigraph, by closure.
  have hφK' : ∀ p ∈ K, φ p ≤ c := by
    have hcl : K ⊆ closure (interior K) := by
      rw [hKc.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩]
      exact subset_closure
    intro p hp
    exact (closure_minimal (fun q hq ↦ (hφK q hq).le) (isClosed_le φ.continuous
      continuous_const)) (hcl hp)
  -- The separating hyperplane is not vertical: `λ < 0`.
  have hlam_neg : lam < 0 := by
    have h₁ := hφK (x₀, max (g x₀ + 1) 1) (hgx₀.mem_interior_strict_epigraph
      (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)))
    have h₂ := hφT (x₀, 0) ⟨hx₀, le_rfl⟩
    rw [hφ] at h₁ h₂
    have : lam * max (g x₀ + 1) 1 < 0 := by linarith
    exact neg_of_mul_neg_left this (le_max_of_le_right zero_le_one)
  -- `ℓ v + λ g v ≤ c` everywhere.
  have hle (v : V) : ℓ v + lam * g v ≤ c := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := hφK' (v, g v + ε / (-lam)) (by
      have : 0 < ε / (-lam) := div_pos hε (by linarith)
      simpa [K] using this)
    rw [hφ, mul_add] at h
    have hlam0 : lam ≠ 0 := hlam_neg.ne
    have h' : lam * (ε / -lam) = -ε := by field_simp
    linarith
  exact exists_le_and_nonneg_of_le hlam_neg hle (fun w hw ↦ by
    simpa [hφ] using hφT (w, 0) ⟨hw, le_rfl⟩) hu hgu

/-- **The sum rule** (Moreau–Rockafellar): for a convex set `C`, a convex real energy `E`
continuous at some point of `C`, and `u ∈ C`, `∂(E + ι_C)(u) = ∂E(u) + N_C(u)`. -/
theorem subdifferential_add_constraintIndicator_eq {E : V → ℝ} (hE : ConvexOn ℝ univ E)
    {C : Set V} (hC : Convex ℝ C) {x₀ : V} (hx₀ : x₀ ∈ C) (hEx₀ : ContinuousAt E x₀) {u : V}
    (hu : u ∈ C) :
    subdifferential (topDualPairing ℝ V).flip (fun v ↦ (E v : EReal) + constraintIndicator C v) u =
      subdifferential (topDualPairing ℝ V).flip (fun v ↦ (E v : EReal)) u + normalCone C u := by
  refine Subset.antisymm (fun f hf ↦ ?_) (subdifferential_add_normalCone_subset hu)
  rw [mem_subdifferential_add_constraintIndicator_iff hu] at hf
  -- Tilt `E` by `f` and separate.
  have hg : ConvexOn ℝ univ (fun v ↦ E v - E u - f (v - u)) := by
    have hfun : (fun v ↦ E v - E u - f (v - u)) = fun v ↦ (E - ⇑f) v + (f u - E u) := by
      funext v
      simp only [map_sub, Pi.sub_apply]
      ring
    rw [hfun]
    exact (hE.sub (f.toLinearMap.concaveOn convex_univ)).add_const (f u - E u)
  have hgc : ContinuousAt (fun v ↦ E v - E u - f (v - u)) x₀ :=
    (hEx₀.sub continuousAt_const).sub
      (f.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))
  obtain ⟨h, hh, hC'⟩ := exists_le_and_nonneg_of_convexOn hg hC hx₀ hgc hu (by simp)
    (fun w hw ↦ by linarith [hf w hw])
  · refine ⟨f + h, ?_, -h, mem_normalCone_iff.2 fun w hw ↦ by simpa using hC' w hw, by simp⟩
    rw [mem_subdifferential_coe_iff]
    intro v
    have := hh v
    simp only [LinearMap.flip_apply, topDualPairing_apply, add_apply] at this ⊢
    linarith

/-- **Minima with a linear term.** For a convex set `C` and a convex real energy `E` continuous at
some point of `C`, a point `u ∈ C` minimizes `E - η` on `C` exactly when `η ∈ ∂E(u) + N_C(u)`.
Equivalently, the variational inequality `η (v - u) ≤ E v - E u` for all `v ∈ C` splits as a
subgradient of `E` plus a normal vector of `C`. -/
theorem isMinOn_sub_iff_mem_subdifferential_add_normalCone {E : V → ℝ} (hE : ConvexOn ℝ univ E)
    {C : Set V} (hC : Convex ℝ C) {x₀ : V} (hx₀ : x₀ ∈ C) (hEx₀ : ContinuousAt E x₀) {u : V}
    (hu : u ∈ C) (η : StrongDual ℝ V) :
    IsMinOn (fun v ↦ E v - η v) C u ↔
      η ∈ subdifferential (topDualPairing ℝ V).flip (fun v ↦ (E v : EReal)) u +
        normalCone C u := by
  refine ⟨fun hmin ↦ ?_, isMinOn_sub_of_mem_subdifferential_add_normalCone⟩
  -- Subtract `η` from `E`.
  have hE' : ConvexOn ℝ univ (fun v ↦ E v - η v) := hE.sub (η.toLinearMap.concaveOn convex_univ)
  have hEx₀' : ContinuousAt (fun v ↦ E v - η v) x₀ := hEx₀.sub η.continuous.continuousAt
  have h0 := (isMinOn_iff_zero_mem_subdifferential_add_constraintIndicator hu).1 hmin
  rw [subdifferential_add_constraintIndicator_eq hE' hC hx₀ hEx₀' hu] at h0
  obtain ⟨g, hg, n, hn, hgn⟩ := h0
  -- Restore `η`: `g + η ∈ ∂E(u)` and `η = (g + η) + n`.
  have hfun : (fun v ↦ ((E v - η v : ℝ) : EReal)) =
      fun v ↦ (E v : EReal) + (((topDualPairing ℝ V).flip v (-η) + 0 : ℝ) : EReal) := by
    funext v
    simp [sub_eq_add_neg, EReal.coe_add]
  rw [hfun, mem_subdifferential_add_affine_iff, sub_neg_eq_add] at hg
  refine ⟨g + η, hg, n, hn, by
    simp only at hgn ⊢
    rw [add_right_comm, hgn, zero_add]⟩

/-- **First-order condition at a constrained minimum.** For a convex set `C` and a convex real
energy `E` continuous at some point of `C`, every minimizer `u ∈ C` of `E` on `C` satisfies
`0 ∈ ∂E(u) + N_C(u)`. -/
theorem zero_mem_subdifferential_add_normalCone_of_isMinOn {E : V → ℝ} (hE : ConvexOn ℝ univ E)
    {C : Set V} (hC : Convex ℝ C) {x₀ : V} (hx₀ : x₀ ∈ C) (hEx₀ : ContinuousAt E x₀) {u : V}
    (hu : u ∈ C) (hmin : IsMinOn E C u) :
    0 ∈ subdifferential (topDualPairing ℝ V).flip (fun v ↦ (E v : EReal)) u + normalCone C u :=
  (isMinOn_sub_iff_mem_subdifferential_add_normalCone hE hC hx₀ hEx₀ hu 0).1 (by simpa using hmin)

end SumRule

end TauCeti
