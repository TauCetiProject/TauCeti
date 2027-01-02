/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.NormalCone.Basic
public import TauCeti.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Instances.EReal

/-!
# Support functions

Let `E` and `F` be real vector spaces paired by a bilinear form `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. The
*support function* of a set `C ⊆ E` is the extended-real function

`σ_C y = ⨆ x ∈ C, B x y`

on `F` (`TauCeti.supportFunction`). It is `⊥` exactly when `C` is empty, and is not `⊤` exactly
when the pairing values in direction `y` are bounded above (`TauCeti.supportFunction_ne_top_iff`).
It is the Legendre–Fenchel conjugate of the indicator `ι_C` of `C`
(`TauCeti.fenchelConjugate_constraintIndicator`), so it is convex, and lower semicontinuous
whenever each functional `B x` is continuous; it is subadditive and positively homogeneous; and it
does not see the difference between `C` and its convex hull, nor, when each functional `B · y` is
continuous, its closed convex hull (`TauCeti.supportFunction_closure_convexHull`).

When `E` is locally convex, `B` represents every continuous linear functional on `E` and each
functional `B · y` is continuous, the Fenchel–Moreau theorem identifies the conjugate of `σ_C`
with the indicator of the closed convex hull of `C`
(`TauCeti.fenchelConjugate_flip_supportFunction`). Hence the support function determines the
closed convex hull: a point lies in `closure (convexHull ℝ C)` exactly when `B x y ≤ σ_C y` for
every `y` (`TauCeti.mem_closure_convexHull_iff_forall_le_supportFunction`), and two sets have the
same support function exactly when their closed convex hulls agree
(`TauCeti.supportFunction_eq_supportFunction_iff`). The inner product pairing of a real Hilbert
space satisfies these hypotheses (`TauCeti.fenchelConjugate_innerₗ_supportFunction_innerₗ`,
`TauCeti.mem_closure_convexHull_iff_forall_inner_le_supportFunction`). Under the conventions of
`EReal` both identities hold for empty `C`, where `σ_C = ⊥` and its conjugate is `⊤`.

## Main declarations

* `TauCeti.supportFunction B C`: the support function of `C` for the pairing `B`.
* `TauCeti.fenchelConjugate_constraintIndicator`: `ι_C⋆ = σ_C` for any pairing.
* `TauCeti.supportFunction_add_le` and `TauCeti.supportFunction_smul`: sublinearity.
* `TauCeti.convex_epigraph_supportFunction` and `TauCeti.lowerSemicontinuous_supportFunction`; for
  nonempty `C`, `TauCeti.closedProperConvex_supportFunction`.
* `TauCeti.le_supportFunction_of_lowerSemicontinuousAt`: if `σ_C z ≠ ⊤`, a lower semicontinuous
  function lying below `σ_C` at points `y + t • z` with `t > 0` arbitrarily small lies below `σ_C`
  at `y`.
* `TauCeti.supportFunction_univ_of_flip_ne_zero`: `σ` of the whole space is `⊤` at `y` when the
  functional `B · y` is not zero; for the inner product, this is every `y ≠ 0`
  (`TauCeti.supportFunction_innerₗ_univ_of_ne_zero`).
* `TauCeti.supportFunction_closure_convexHull`: `σ` of the closed convex hull of `C` is `σ_C`.
* `TauCeti.fenchelConjugate_flip_supportFunction`: for a pairing representing the continuous
  dual, `σ_C⋆` is the indicator of the closed convex hull of `C`;
  `TauCeti.fenchelConjugate_innerₗ_supportFunction_innerₗ` is the Hilbert space case.
* `TauCeti.mem_closure_convexHull_iff_forall_le_supportFunction` and
  `TauCeti.supportFunction_eq_supportFunction_iff`: the support function determines the closed
  convex hull; `TauCeti.mem_closure_convexHull_iff_forall_inner_le_supportFunction` is the
  Hilbert space case of the former.

* `Set.realSupportFunction`: the real supremum of inner products in a given direction
  (`Set.realSupportFunction_eq_sSup`); it is invariant under convex hull and closure
  (`Set.realSupportFunction_convexHull`, `Set.realSupportFunction_closure`), is attained on
  nonempty compact sets (`IsCompact.isGreatest_realSupportFunction`), is nonnegatively
  homogeneous in the direction (`Set.realSupportFunction_smul_right`), and satisfies the
  closed-ball estimate `Set.abs_realSupportFunction_sub_le_of_subset_closedBall`, so for bounded
  sets it is Lipschitz (`Bornology.IsBounded.exists_lipschitzWith_realSupportFunction`) and
  continuous (`Set.continuous_realSupportFunction`); it is then also convex
  (`Bornology.IsBounded.convexOn_realSupportFunction`). It transforms under
  linear isometries by `Set.realSupportFunction_image_linearIsometryEquiv`, and the support
  function of a closed ball is `Set.realSupportFunction_closedBall`. Adding a point to a set
  takes the maximum with its value (`Set.realSupportFunction_insert`), so the support function of a
  pair of points and of a segment is the larger of the two endpoint values
  (`Set.realSupportFunction_pair`, `Set.realSupportFunction_segment`), and the support function
  of the cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal basis `b` is `u ↦ ∑ j, |⟪b j, u⟫|`
  (`Set.realSupportFunction_setOf_abs_inner_le_one`). In a real Hilbert space it determines the
  closed convex hull of a nonempty bounded set
  (`Set.realSupportFunction_eq_realSupportFunction_iff`), hence a nonempty bounded closed convex
  set itself (`Set.eq_of_realSupportFunction_eq`).

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, §1.7.

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer 2017, Example 13.3(i), p. 221.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., CMS Books
  in Mathematics, Springer 2006, Corollary 4.2.3, p. 77.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

section Pairing

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The support function `y ↦ ⨆ x ∈ C, B x y` of a set `C ⊆ E` for the pairing `B`. It is `⊥` when
`C` is empty and `⊤` where `B · y` is unbounded above on `C`. -/
def supportFunction (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) (y : F) : EReal :=
  ⨆ x ∈ C, (B x y : EReal)

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {C D : Set E} {x : E} {y : F} {a : EReal}

/-- The defining formula for the support function. -/
theorem supportFunction_apply (C : Set E) (y : F) :
    supportFunction B C y = ⨆ x ∈ C, (B x y : EReal) := (rfl)

/-- Every point of `C` bounds the support function from below. -/
theorem le_supportFunction (hx : x ∈ C) (y : F) : (B x y : EReal) ≤ supportFunction B C y :=
  le_iSup₂_of_le x hx le_rfl

/-- An upper bound for the support function is an upper bound for the pairing on `C`. -/
theorem supportFunction_le_iff : supportFunction B C y ≤ a ↔ ∀ x ∈ C, (B x y : EReal) ≤ a :=
  iSup₂_le_iff

/-- The support function is not `⊤` exactly when the pairing values on `C` in direction `y`
are bounded above. -/
@[simp] theorem supportFunction_ne_top_iff :
    supportFunction B C y ≠ ⊤ ↔ BddAbove ((fun x ↦ B x y) '' C) := by
  have hbound (a : ℝ) :
      supportFunction B C y ≤ (a : EReal) ↔ a ∈ upperBounds ((fun x ↦ B x y) '' C) := by
    simp only [supportFunction_le_iff, mem_upperBounds, forall_mem_image, EReal.coe_le_coe_iff]
  constructor
  · intro h
    obtain ⟨a, ha, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr h)
    exact ⟨a, (hbound a).mp ha.le⟩
  · rintro ⟨a, ha⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top a) ((hbound a).mpr ha)

/-- The support function of the empty set is `⊥`. -/
@[simp]
theorem supportFunction_empty (y : F) : supportFunction B ∅ y = ⊥ := by
  simp [supportFunction_apply]

/-- The support function takes the value `⊥` exactly at empty sets. -/
@[simp]
theorem supportFunction_eq_bot_iff : supportFunction B C y = ⊥ ↔ C = ∅ := by
  simp [supportFunction_apply, eq_empty_iff_forall_notMem]

/-- The support function of a nonempty set is never `⊥`. -/
theorem supportFunction_ne_bot (hC : C.Nonempty) (y : F) : supportFunction B C y ≠ ⊥ := by
  simpa using hC.ne_empty

/-- The support function of a singleton `{x}` is `B x`. -/
@[simp]
theorem supportFunction_singleton (x : E) (y : F) : supportFunction B {x} y = B x y := by
  simp [supportFunction_apply]

/-- The support function of the whole space is `⊤` in every direction `y` for which the functional
`B · y` is not zero. -/
theorem supportFunction_univ_of_flip_ne_zero (hy : B.flip y ≠ 0) :
    supportFunction B univ y = ⊤ := by
  have hs : Function.Surjective fun x ↦ B x y := LinearMap.surjective hy
  rw [← not_ne_iff, supportFunction_ne_top_iff, image_univ_of_surjective hs]
  exact not_bddAbove_univ

/-- The support function of a union is the pointwise maximum. -/
@[simp]
theorem supportFunction_union (C D : Set E) (y : F) :
    supportFunction B (C ∪ D) y = supportFunction B C y ⊔ supportFunction B D y :=
  iSup_union

/-- The support function is monotone in the set. -/
@[gcongr]
theorem supportFunction_mono (h : C ⊆ D) : supportFunction B C ≤ supportFunction B D :=
  fun _ ↦ biSup_mono h

/-- **Indicator–support duality**: the conjugate of the indicator of `C` is the support function
of `C`. -/
@[simp]
theorem fenchelConjugate_constraintIndicator (C : Set E) :
    fenchelConjugate B (constraintIndicator C) = supportFunction B C := by
  funext y
  refine le_antisymm (fenchelConjugate_le B fun x ↦ ?_)
    ((supportFunction_le_iff B).2 fun x hx ↦ ?_)
  · by_cases hx : x ∈ C
    · simpa [hx] using le_supportFunction B hx y
    · simp [hx]
  · simpa [hx] using sub_le_fenchelConjugate B (constraintIndicator C) x y

/-- The support function is subadditive. -/
theorem supportFunction_add_le (C : Set E) (y z : F) :
    supportFunction B C (y + z) ≤ supportFunction B C y + supportFunction B C z :=
  (supportFunction_le_iff B).2 fun x hx ↦ by
    rw [map_add, EReal.coe_add]
    exact add_le_add (le_supportFunction B hx y) (le_supportFunction B hx z)

/-- The support function is positively homogeneous. -/
theorem supportFunction_smul (C : Set E) {t : ℝ} (ht : 0 < t) (y : F) :
    supportFunction B C (t • y) = t * supportFunction B C y := by
  simp only [supportFunction_apply, map_smul, smul_eq_mul, EReal.coe_mul]
  rw [EReal.mul_iSup (EReal.coe_pos.2 ht) (EReal.coe_ne_top t)]
  exact iSup_congr fun x ↦ EReal.mul_iSup (EReal.coe_pos.2 ht) (EReal.coe_ne_top t) _ |>.symm

/-- The support function of a nonempty set vanishes at `0`. -/
@[simp]
theorem supportFunction_zero (hC : C.Nonempty) : supportFunction B C 0 = 0 := by
  simp [supportFunction_apply, biSup_const hC]

/-- The real epigraph of a support function is convex. -/
theorem convex_epigraph_supportFunction (C : Set E) :
    Convex ℝ {p : F × ℝ | supportFunction B C p.1 ≤ p.2} := by
  rw [← fenchelConjugate_constraintIndicator]
  exact convex_epigraph_fenchelConjugate B _

/-- A support function is lower semicontinuous for every topology on `F` in which each functional
`B x` is continuous. -/
theorem lowerSemicontinuous_supportFunction [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (C : Set E) : LowerSemicontinuous (supportFunction B C) := by
  rw [← fenchelConjugate_constraintIndicator]
  exact lowerSemicontinuous_fenchelConjugate B hB _

/-- The support function of a nonempty set is closed proper convex, for every topology on `F` in
which each functional `B x` is continuous. -/
theorem closedProperConvex_supportFunction [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (hC : C.Nonempty) : ClosedProperConvex (supportFunction B C) where
  convex_epigraph := convex_epigraph_supportFunction B C
  lowerSemicontinuous := lowerSemicontinuous_supportFunction B hB C
  ne_bot := supportFunction_ne_bot B hC
  exists_ne_top := ⟨0, by simp [supportFunction_zero B hC]⟩

/-- Let `z` be a direction in which the support function of `C` is not `⊤`. A function `G` that is
lower semicontinuous at `y` and lies below the support function at points `y + t • z` with `t > 0`
arbitrarily small lies below it at `y`. -/
theorem le_supportFunction_of_lowerSemicontinuousAt [TopologicalSpace F] [ContinuousAdd F]
    [ContinuousSMul ℝ F] {G : F → EReal} (hG : LowerSemicontinuousAt G y) {z : F}
    (hz : supportFunction B C z ≠ ⊤)
    (hle : ∃ᶠ t in 𝓝[>] (0 : ℝ), G (y + t • z) ≤ supportFunction B C (y + t • z)) :
    G y ≤ supportFunction B C y := by
  -- With `r = σ_C z`, sublinearity bounds `σ_C (y + t • z)` by `σ_C y + t * r` for `t > 0`.
  set r : ℝ := (supportFunction B C z).toReal
  have hbound : ∀ t : ℝ, 0 < t →
      supportFunction B C (y + t • z) ≤ supportFunction B C y + ((t * r : ℝ) : EReal) := by
    intro t ht
    refine (supportFunction_add_le B C y (t • z)).trans (add_le_add le_rfl ?_)
    rw [supportFunction_smul B C ht, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (EReal.le_coe_toReal hz) (EReal.coe_nonneg.2 ht.le)
  have hlim : Tendsto (fun t : ℝ ↦ supportFunction B C y + ((t * r : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (supportFunction B C y)) := by
    have hreal : Tendsto (fun t : ℝ ↦ ((t * r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ ((t * r : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (continuous_id.mul continuous_const)
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hadd := EReal.Tendsto.add (tendsto_const_nhds (x := supportFunction B C y)) hreal
      (.inr EReal.zero_ne_bot) (.inr EReal.zero_ne_top)
    rwa [add_zero] at hadd
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ge_of_tendsto_of_frequently hlim ?_
  have hnear := (tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) y z).eventually (hG a ha)
  refine (hle.and_eventually (hnear.and self_mem_nhdsWithin)).mono ?_
  rintro t ⟨htG, hat, ht⟩
  exact hat.le.trans (htG.trans (hbound t ht))

/-- The support function of the convex hull of `C` is the support function of `C`. -/
@[simp]
theorem supportFunction_convexHull (C : Set E) :
    supportFunction B (convexHull ℝ C) = supportFunction B C := by
  refine le_antisymm (fun y ↦ (supportFunction_le_iff B).2 fun x hx ↦ ?_)
    (supportFunction_mono B (subset_convexHull ℝ C))
  -- The values `r` with `r ≤ σ_C y` form an interval of `ℝ`, so its preimage under the linear
  -- functional `B · y` is a convex set containing `C`.
  have hI : Convex ℝ {r : ℝ | (r : EReal) ≤ supportFunction B C y} := Set.OrdConnected.convex
    ⟨fun _ _ _ hs _ hr ↦ (EReal.coe_le_coe_iff.2 hr.2).trans hs⟩
  exact convexHull_min (fun x hx ↦ le_supportFunction B hx y) (hI.linear_preimage (B.flip y)) hx

/-- The support function of the closure of `C` is the support function of `C`, when every
functional `B · y` is continuous. -/
theorem supportFunction_closure [TopologicalSpace E] (hB : ∀ y, Continuous fun x ↦ B x y)
    (C : Set E) : supportFunction B (closure C) = supportFunction B C := by
  refine le_antisymm (fun y ↦ (supportFunction_le_iff B).2 fun x hx ↦ ?_)
    (supportFunction_mono B subset_closure)
  exact closure_minimal (fun x hx ↦ le_supportFunction B hx y)
    (isClosed_Iic.preimage (continuous_coe_real_ereal.comp (hB y))) hx

/-- The support function of the closed convex hull of `C` is the support function of `C`, when
every functional `B · y` is continuous. -/
@[simp]
theorem supportFunction_closure_convexHull [TopologicalSpace E]
    (hB : ∀ y, Continuous fun x ↦ B x y) (C : Set E) :
    supportFunction B (closure (convexHull ℝ C)) = supportFunction B C := by
  rw [supportFunction_closure B hB, supportFunction_convexHull]

end Pairing

section DualPairing

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}

/-- **Support–indicator duality**: for a pairing `B` that represents every continuous linear
functional on the locally convex space `E` and makes every functional `B · y` continuous, the
conjugate of the support function of `C` is the indicator of the closed convex hull of `C`. -/
theorem fenchelConjugate_flip_supportFunction (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hBc : ∀ y, Continuous fun x ↦ B x y) (C : Set E) :
    fenchelConjugate B.flip (supportFunction B C) =
      constraintIndicator (closure (convexHull ℝ C)) := by
  rw [← supportFunction_closure_convexHull B hBc, ← fenchelConjugate_constraintIndicator]
  exact fenchelConjugate_flip_fenchelConjugate_eq hB
    (convex_epigraph_constraintIndicator (convex_convexHull ℝ C).closure)
    (lowerSemicontinuous_constraintIndicator isClosed_closure) (constraintIndicator_ne_bot _)

/-- For a pairing `B` that represents every continuous linear functional on the locally convex
space `E` and makes every functional `B · y` continuous, a point lies in the closed convex hull of
`C` exactly when it satisfies every inequality `B x y ≤ σ_C y`. -/
theorem mem_closure_convexHull_iff_forall_le_supportFunction
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hBc : ∀ y, Continuous fun x ↦ B x y)
    {C : Set E} {x : E} :
    x ∈ closure (convexHull ℝ C) ↔ ∀ y, (B x y : EReal) ≤ supportFunction B C y := by
  rw [← constraintIndicator_nonpos_iff, ← fenchelConjugate_flip_supportFunction hB hBc,
    fenchelConjugate_le_iff]
  simp only [LinearMap.flip_apply, EReal.sub_nonpos]

/-- For a pairing `B` that represents every continuous linear functional on the locally convex
space `E` and makes every functional `B · y` continuous, two sets have the same support function
exactly when they have the same closed convex hull. -/
theorem supportFunction_eq_supportFunction_iff (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hBc : ∀ y, Continuous fun x ↦ B x y) {C D : Set E} :
    supportFunction B C = supportFunction B D ↔
      closure (convexHull ℝ C) = closure (convexHull ℝ D) := by
  refine ⟨fun h ↦ constraintIndicator_injective ?_, fun h ↦ ?_⟩
  · rw [← fenchelConjugate_flip_supportFunction hB hBc, h,
      fenchelConjugate_flip_supportFunction hB hBc]
  · rw [← supportFunction_closure_convexHull B hBc, h, supportFunction_closure_convexHull B hBc]

end DualPairing

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For the inner product pairing, the support function of the whole space is `⊤` away from `0`. -/
@[simp]
theorem supportFunction_innerₗ_univ_of_ne_zero {x : H} (hx : x ≠ 0) :
    supportFunction (innerₗ H) univ x = ⊤ :=
  supportFunction_univ_of_flip_ne_zero _ fun h ↦
    hx (by simpa using LinearMap.congr_fun h x)

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Support–indicator duality** on a real Hilbert space: the conjugate of the support function
of `C` is the indicator of the closed convex hull of `C`. -/
@[simp]
theorem fenchelConjugate_innerₗ_supportFunction_innerₗ (C : Set H) :
    fenchelConjugate (innerₗ H) (supportFunction (innerₗ H) C) =
      constraintIndicator (closure (convexHull ℝ C)) := by
  rw [← fenchelConjugate_flip_supportFunction exists_innerₗ_eq continuous_innerₗ_apply_left,
    flip_innerₗ]

/-- On a real Hilbert space, a point lies in the closed convex hull of `C` exactly when it satisfies
every inequality `⟪x, y⟫ ≤ σ_C y`. -/
theorem mem_closure_convexHull_iff_forall_inner_le_supportFunction {C : Set H} {x : H} :
    x ∈ closure (convexHull ℝ C) ↔ ∀ y, (⟪x, y⟫ : EReal) ≤ supportFunction (innerₗ H) C y := by
  simpa only [innerₗ_apply_apply] using mem_closure_convexHull_iff_forall_le_supportFunction
    exists_innerₗ_eq continuous_innerₗ_apply_left

end Hilbert

end TauCeti

open scoped Pointwise

namespace Set

open TauCeti (supportFunction le_supportFunction supportFunction_le_iff supportFunction_empty
  supportFunction_ne_bot supportFunction_ne_top_iff supportFunction_singleton)

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- The real support function is the `EReal.toReal` of the extended-real support function for
the inner product pairing. It is zero where the extended-real value is infinite. -/
def realSupportFunction (K : Set E) (u : E) : ℝ :=
  (supportFunction (innerₗ E) K u).toReal

/-- The defining formula for `realSupportFunction` in terms of `TauCeti.supportFunction`. -/
theorem realSupportFunction_def (K : Set E) (u : E) :
    realSupportFunction K u = (supportFunction (innerₗ E) K u).toReal := (rfl)

/-- The real support function of the empty set is zero. -/
@[simp] theorem realSupportFunction_empty (u : E) : realSupportFunction (∅ : Set E) u = 0 := by
  rw [realSupportFunction_def, supportFunction_empty, EReal.toReal_bot]

/-- The real support function of a singleton is the inner product with its point. -/
@[simp] theorem realSupportFunction_singleton (x u : E) : realSupportFunction {x} u = ⟪x, u⟫ := by
  rw [realSupportFunction_def, supportFunction_singleton, EReal.toReal_coe, innerₗ_apply_apply]

/-- Taking the convex hull of a set does not change its real support function. -/
@[simp] theorem realSupportFunction_convexHull (K : Set E) :
    realSupportFunction (convexHull ℝ K) = realSupportFunction K := by
  funext u
  rw [realSupportFunction_def, realSupportFunction_def, TauCeti.supportFunction_convexHull]

/-- Taking the closure of a set does not change its real support function. -/
@[simp] theorem realSupportFunction_closure (K : Set E) :
    realSupportFunction (closure K) = realSupportFunction K := by
  funext u
  rw [realSupportFunction_def, realSupportFunction_def,
    TauCeti.supportFunction_closure _ TauCeti.continuous_innerₗ_apply_left]

/-- For a nonempty set with bounded-above inner product values, the real and extended-real
support functions agree after coercion. -/
theorem coe_realSupportFunction {u : E} (hK : K.Nonempty)
    (hb : BddAbove ((fun x ↦ ⟪x, u⟫) '' K)) :
    (realSupportFunction K u : EReal) = supportFunction (innerₗ E) K u := by
  have hne_top : supportFunction (innerₗ E) K u ≠ ⊤ := by
    simpa only [supportFunction_ne_top_iff, innerₗ_apply_apply] using hb
  rw [realSupportFunction_def]
  exact EReal.coe_toReal hne_top (supportFunction_ne_bot _ hK _)

/-- Each point gives a lower bound for the real support function when the image in that
direction is bounded above. -/
theorem le_realSupportFunction {x u : E} (hx : x ∈ K)
    (hb : BddAbove ((fun y ↦ ⟪y, u⟫) '' K)) : ⟪x, u⟫ ≤ realSupportFunction K u := by
  rw [← EReal.coe_le_coe_iff, coe_realSupportFunction ⟨x, hx⟩ hb, ← innerₗ_apply_apply]
  exact le_supportFunction (innerₗ E) hx u

/-- On a nonempty set with bounded-above inner product values, a bound for the real support
function is exactly a bound for all inner product values. -/
@[simp] theorem realSupportFunction_le_iff {u : E} {a : ℝ} (hK : K.Nonempty)
    (hb : BddAbove ((fun x ↦ ⟪x, u⟫) '' K)) :
    realSupportFunction K u ≤ a ↔ ∀ x ∈ K, ⟪x, u⟫ ≤ a := by
  rw [← EReal.coe_le_coe_iff, coe_realSupportFunction hK hb, supportFunction_le_iff]
  simp only [innerₗ_apply_apply, EReal.coe_le_coe_iff]

/-- The real support function is monotone under inclusion of nonempty sets with
bounded-above inner product values in the larger set. -/
theorem realSupportFunction_mono {L : Set E} {u : E} (hK : K.Nonempty) (hKL : K ⊆ L)
    (hL : BddAbove ((fun x ↦ ⟪x, u⟫) '' L)) :
    realSupportFunction K u ≤ realSupportFunction L u :=
  (realSupportFunction_le_iff hK (hL.mono (image_mono hKL))).2 fun _ hx ↦
    le_realSupportFunction (hKL hx) hL

/-- The real support function is the real supremum of the inner product values in direction
`u`. Both sides are zero for an empty or unbounded-above image. -/
theorem realSupportFunction_eq_sSup (K : Set E) (u : E) :
    realSupportFunction K u = sSup ((fun x ↦ ⟪x, u⟫) '' K) := by
  obtain rfl | hK := K.eq_empty_or_nonempty
  · simp only [realSupportFunction_empty, image_empty, Real.sSup_empty]
  by_cases hb : BddAbove ((fun x ↦ ⟪x, u⟫) '' K)
  · exact le_antisymm
      ((realSupportFunction_le_iff hK hb).2 fun x hx ↦ le_csSup hb (mem_image_of_mem _ hx))
      (csSup_le (hK.image _) (forall_mem_image.mpr fun _ hx ↦ le_realSupportFunction hx hb))
  · have htop : supportFunction (innerₗ E) K u = ⊤ := by
      apply not_ne_iff.mp
      simpa only [supportFunction_ne_top_iff, innerₗ_apply_apply] using hb
    simp only [realSupportFunction_def, htop, EReal.toReal_top, Real.sSup_of_not_bddAbove hb]

/-- The real support function of a nonempty compact set attains the greatest inner product
value in each direction. -/
theorem _root_.IsCompact.isGreatest_realSupportFunction (hK : IsCompact K) (hne : K.Nonempty)
    (u : E) :
    IsGreatest ((fun x ↦ ⟪x, u⟫) '' K) (realSupportFunction K u) := by
  rw [realSupportFunction_eq_sSup]
  have hcont : Continuous (fun x : E ↦ ⟪x, u⟫) := by fun_prop
  exact (hK.image hcont).isGreatest_sSup (hne.image _)

/-- The real support function is additive under Minkowski addition of nonempty sets whose
inner product values in the given direction are bounded above, in particular for nonempty
compact sets. -/
theorem realSupportFunction_add_of_bddAbove {L : Set E} (hK : K.Nonempty) (hL : L.Nonempty)
    (u : E)
    (hKu : BddAbove ((fun x ↦ ⟪x, u⟫) '' K))
    (hLu : BddAbove ((fun x ↦ ⟪x, u⟫) '' L)) :
    realSupportFunction (K + L) u = realSupportFunction K u + realSupportFunction L u := by
  have himage : (fun x ↦ ⟪x, u⟫) '' (K + L) =
      (fun x ↦ ⟪x, u⟫) '' K + (fun x ↦ ⟪x, u⟫) '' L := by
    have hmap : (⇑((innerₗ E).flip u) : E → ℝ) = fun x ↦ ⟪x, u⟫ := by
      funext x
      rw [LinearMap.flip_apply, innerₗ_apply_apply]
    rw [← hmap]
    exact Set.image_add ((innerₗ E).flip u)
  simp only [realSupportFunction_eq_sSup, himage,
    csSup_add (hK.image _) hKu (hL.image _) hLu]

/-- Scaling a set by a nonnegative real scales its real support function by the same factor. -/
theorem realSupportFunction_smul (K : Set E) (u : E) {c : ℝ} (hc : 0 ≤ c) :
    realSupportFunction (c • K) u = c * realSupportFunction K u := by
  simp only [realSupportFunction_eq_sSup,
    Set.image_smul_comm (fun x : E ↦ ⟪x, u⟫) c K
      (fun x ↦ real_inner_smul_left x u c),
    Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Negating the set reverses the direction in its real support function. -/
theorem realSupportFunction_neg (K : Set E) (u : E) :
    realSupportFunction (-K) u = realSupportFunction K (-u) := by
  simp only [realSupportFunction_eq_sSup, ← Set.image_neg_eq_neg (s := K), image_image,
    inner_neg_left, inner_neg_right]

/-- The real support function is nonnegatively homogeneous in the direction. This holds for every
set, including empty sets and sets unbounded in the direction. -/
theorem realSupportFunction_smul_right (K : Set E) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    realSupportFunction K (c • u) = c * realSupportFunction K u := by
  rw [← realSupportFunction_smul K u hc, realSupportFunction_eq_sSup, realSupportFunction_eq_sSup,
    ← image_smul, image_image]
  simp only [real_inner_smul_left, real_inner_smul_right]

/-- The real support function vanishes in the zero direction. -/
@[simp] theorem realSupportFunction_zero_right (K : Set E) : realSupportFunction K 0 = 0 := by
  simpa only [zero_smul, zero_mul] using realSupportFunction_smul_right K le_rfl (0 : E)

/-- A set contained in the closed ball of nonnegative radius `R` about zero has a real
support function with Lipschitz bound `R`. This includes the empty set, whose support
function is zero. -/
theorem abs_realSupportFunction_sub_le_of_subset_closedBall {R : ℝ}
    (hK : K ⊆ Metric.closedBall (0 : E) R) (hR : 0 ≤ R) (u v : E) :
    |realSupportFunction K u - realSupportFunction K v| ≤ R * ‖u - v‖ := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · simpa only [realSupportFunction_empty, sub_self, abs_zero]
      using mul_nonneg hR (norm_nonneg (u - v))
  have hnorm {x : E} (hx : x ∈ K) : ‖x‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hK hx)
  have hinner {x : E} (hx : x ∈ K) (w : E) : ⟪x, w⟫ ≤ R * ‖w‖ :=
    (real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_right (hnorm hx) (norm_nonneg w))
  have hb (w : E) : BddAbove ((fun x ↦ ⟪x, w⟫) '' K) :=
    ⟨R * ‖w‖, forall_mem_image.mpr fun _ hx ↦ hinner hx w⟩
  have hsub (a b : E) : realSupportFunction K a - realSupportFunction K b ≤ R * ‖a - b‖ := by
    apply sub_le_iff_le_add.mpr
    apply (realSupportFunction_le_iff hne (hb a)).2
    intro x hx
    have hle : ⟪x, b⟫ ≤ realSupportFunction K b := le_realSupportFunction hx (hb b)
    have hdiff : ⟪x, a⟫ - ⟪x, b⟫ ≤ R * ‖a - b‖ := by
      rw [← inner_sub_right]
      exact hinner hx (a - b)
    linarith
  exact abs_sub_le_iff.mpr ⟨hsub u v, norm_sub_rev v u ▸ hsub v u⟩

/-- The real support function of a bounded set is Lipschitz. -/
theorem _root_.Bornology.IsBounded.exists_lipschitzWith_realSupportFunction
    (hK : Bornology.IsBounded K) :
    ∃ L, LipschitzWith L (realSupportFunction K) := by
  obtain ⟨R, hR, hsub⟩ := hK.subset_closedBall_lt 0 0
  refine ⟨R.toNNReal, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hR.le]
  exact abs_realSupportFunction_sub_le_of_subset_closedBall hsub hR.le u v

/-- The real support function of a bounded set is continuous. -/
theorem continuous_realSupportFunction (hK : Bornology.IsBounded K) :
    Continuous (realSupportFunction K) :=
  hK.exists_lipschitzWith_realSupportFunction.elim fun _ h ↦ h.continuous

/-- The real support function of a bounded set is convex. -/
theorem _root_.Bornology.IsBounded.convexOn_realSupportFunction (hK : Bornology.IsBounded K) :
    ConvexOn ℝ univ (realSupportFunction K) := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · rw [funext (realSupportFunction_empty (E := E))]
    exact convexOn_const 0 convex_univ
  exact TauCeti.convexOn_univ_toReal (TauCeti.convex_epigraph_supportFunction (innerₗ E) K)
    (supportFunction_ne_bot _ hne) fun u ↦
      (supportFunction_ne_top_iff _).2 (hK.image_inner u).bddAbove

/-- The real support function of the image of a set under a linear isometric equivalence `f` is
the support function of the set, read in the direction `f.symm u`. -/
theorem realSupportFunction_image_linearIsometryEquiv {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : E ≃ₗᵢ[ℝ] F) (K : Set E) (u : F) :
    realSupportFunction (f '' K) u = realSupportFunction K (f.symm u) := by
  simp only [realSupportFunction_eq_sSup, image_image, f.inner_map_eq_flip]

/-- The real support function of the closed ball of center `c` and radius `r ≥ 0` is
`u ↦ ⟪c, u⟫ + r ‖u‖`. -/
theorem realSupportFunction_closedBall (c u : E) {r : ℝ} (hr : 0 ≤ r) :
    realSupportFunction (Metric.closedBall c r) u = ⟪c, u⟫ + r * ‖u‖ := by
  have hb : BddAbove ((fun x ↦ ⟪x, u⟫) '' Metric.closedBall c r) :=
    (Metric.isBounded_closedBall.image_inner u).bddAbove
  refine le_antisymm ((realSupportFunction_le_iff (Metric.nonempty_closedBall.2 hr) hb).2
    fun x hx ↦ ?_) ?_
  · -- Cauchy–Schwarz: `⟪x - c, u⟫ ≤ ‖x - c‖ ‖u‖ ≤ r ‖u‖`.
    have h := real_inner_le_norm (x - c) u
    rw [inner_sub_left] at h
    have := mul_le_mul_of_nonneg_right (mem_closedBall_iff_norm.1 hx) (norm_nonneg u)
    linarith
  · rcases eq_or_ne ‖u‖ 0 with hu | hu
    · have h0 : ⟪c, u⟫ = ⟪c, u⟫ + r * ‖u‖ := by rw [hu, mul_zero, add_zero]
      exact h0 ▸ le_realSupportFunction (Metric.mem_closedBall_self hr) hb
    · -- The bound is attained at `c + (r / ‖u‖) • u`.
      have hx : c + (r / ‖u‖) • u ∈ Metric.closedBall c r := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr (norm_nonneg u)), div_mul_cancel₀ _ hu]
      have h := le_realSupportFunction hx hb
      have hr' : r / ‖u‖ * ‖u‖ ^ 2 = r * ‖u‖ := by field_simp
      rwa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hr'] at h

/-- Adding a point `x` to a nonempty set whose inner products with `u` are bounded above replaces
the real support function in the direction `u` by its maximum with `⟪x, u⟫`. -/
theorem realSupportFunction_insert (x : E) {u : E} (hK : K.Nonempty)
    (hb : BddAbove ((fun y ↦ ⟪y, u⟫) '' K)) :
    realSupportFunction (insert x K) u = max ⟪x, u⟫ (realSupportFunction K u) := by
  rw [realSupportFunction_eq_sSup, image_insert_eq, csSup_insert hb (hK.image _),
    realSupportFunction_eq_sSup]

/-- The real support function of a pair of points is the larger of their inner products with the
direction. -/
@[simp] theorem realSupportFunction_pair (x y u : E) :
    realSupportFunction {x, y} u = max ⟪x, u⟫ ⟪y, u⟫ := by
  rw [realSupportFunction_eq_sSup, image_pair, sSup_pair]

/-- The real support function of the segment `[x, y]` is the larger of the inner products of its
endpoints with the direction. -/
@[simp] theorem realSupportFunction_segment (x y u : E) :
    realSupportFunction (segment ℝ x y) u = max ⟪x, u⟫ ⟪y, u⟫ := by
  rw [← convexHull_pair, realSupportFunction_convexHull, realSupportFunction_pair]

/-- **The support function of a cube.** The cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal
basis `b` has support function `u ↦ ∑ j, |⟪b j, u⟫|`. -/
@[simp] theorem realSupportFunction_setOf_abs_inner_le_one {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype ι] (b : OrthonormalBasis ι ℝ F) (u : F) :
    realSupportFunction {x | ∀ j, |⟪b j, x⟫| ≤ 1} u = ∑ j, |⟪b j, u⟫| := by
  -- The bound is attained at the vertex `∑ j, ± b j` with the signs of `⟪b j, u⟫`.
  set s : ι → ℝ := fun j ↦ if 0 ≤ ⟪b j, u⟫ then 1 else -1
  have hs (j : ι) : ⟪b j, ∑ k, s k • b k⟫ = s j := b.orthonormal.inner_right_fintype s j
  have hmem : ∑ k, s k • b k ∈ {x | ∀ j, |⟪b j, x⟫| ≤ 1} := fun j ↦ by
    rw [hs]
    by_cases h : 0 ≤ ⟪b j, u⟫ <;> simp [s, h]
  have hval : ⟪∑ k, s k • b k, u⟫ = ∑ j, |⟪b j, u⟫| := by
    simp only [sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : 0 ≤ ⟪b j, u⟫
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (not_le.1 h)]
  -- Expanding `x` in the basis, `⟪x, u⟫ = ∑ j, ⟪b j, x⟫ ⟪b j, u⟫ ≤ ∑ j, |⟪b j, u⟫|`.
  have hle (x : F) (hx : x ∈ {x | ∀ j, |⟪b j, x⟫| ≤ 1}) : ⟪x, u⟫ ≤ ∑ j, |⟪b j, u⟫| := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [sum_inner, real_inner_smul_left]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc ⟪b j, x⟫ * ⟪b j, u⟫ ≤ |⟪b j, x⟫| * |⟪b j, u⟫| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 * |⟪b j, u⟫| := by gcongr; exact hx j
      _ = |⟪b j, u⟫| := one_mul _
  have hbdd : BddAbove ((fun x ↦ ⟪x, u⟫) '' {x | ∀ j, |⟪b j, x⟫| ≤ 1}) :=
    ⟨_, forall_mem_image.2 hle⟩
  exact le_antisymm ((realSupportFunction_le_iff ⟨_, hmem⟩ hbdd).2 hle)
    (hval ▸ le_realSupportFunction hmem hbdd)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K L : Set H}

/-- In a real Hilbert space, two nonempty bounded sets have the same real support function exactly
when they have the same closed convex hull. -/
theorem realSupportFunction_eq_realSupportFunction_iff (hK : K.Nonempty)
    (hKb : Bornology.IsBounded K) (hL : L.Nonempty) (hLb : Bornology.IsBounded L) :
    realSupportFunction K = realSupportFunction L ↔
      closure (convexHull ℝ K) = closure (convexHull ℝ L) := by
  rw [← TauCeti.supportFunction_eq_supportFunction_iff TauCeti.exists_innerₗ_eq
    TauCeti.continuous_innerₗ_apply_left]
  refine ⟨fun h ↦ funext fun u ↦ ?_, fun h ↦ funext fun u ↦ ?_⟩
  · rw [← coe_realSupportFunction hK (hKb.image_inner u).bddAbove,
      ← coe_realSupportFunction hL (hLb.image_inner u).bddAbove, h]
  · rw [realSupportFunction_def, realSupportFunction_def, h]

/-- In a real Hilbert space, a nonempty bounded closed convex set is determined by its real
support function. -/
theorem eq_of_realSupportFunction_eq (hK : K.Nonempty) (hKb : Bornology.IsBounded K)
    (hKc : IsClosed K) (hKv : Convex ℝ K) (hL : L.Nonempty) (hLb : Bornology.IsBounded L)
    (hLc : IsClosed L) (hLv : Convex ℝ L) (h : realSupportFunction K = realSupportFunction L) :
    K = L := by
  simpa only [hKv.convexHull_eq, hLv.convexHull_eq, hKc.closure_eq, hLc.closure_eq] using
    (realSupportFunction_eq_realSupportFunction_iff hK hKb hL hLb).1 h

end Hilbert

end Set

end

end
