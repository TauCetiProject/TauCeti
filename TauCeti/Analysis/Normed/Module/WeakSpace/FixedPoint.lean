/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.Convex.RyllNardzewski
import TauCeti.Analysis.Normed.Module.WeakSpace.Krein

/-!
# Common fixed points of semigroups of linear isometries

The Ryll-Nardzewski fixed-point theorem (`TauCeti.exists_forall_smul_eq_of_distal`) for a semigroup
of continuous linear operators on a normed space, given as a multiplicative map `ρ` from a semigroup
`S` to the continuous linear endomorphisms of the space. Such operators are weakly continuous, and
they are distal as soon as they are uniformly bounded below: `‖x - y‖ ≤ C * ‖ρ s x - ρ s y‖` for a
constant `C` independent of `s`. This holds with `C = 1` for isometries, and for every uniformly
bounded representation of a group.

* `TauCeti.exists_mem_forall_apply_eq_of_antilipschitzWith`: the semigroup has a common fixed point
  in every nonempty weakly compact convex set that it maps into itself.
* `TauCeti.exists_mem_closure_convexHull_range_forall_apply_eq`: in a Banach space, if the orbit of
  a vector is relatively weakly compact, then its closed convex hull contains a common fixed point.
  By Krein's theorem this hull is weakly compact.

The second statement produces invariant means: applied to the translates of a weakly almost periodic
function on a group, it gives a constant function in the closed convex hull of the translates.

## References

* C. Ryll-Nardzewski, *On fixed points of semigroups of endomorphisms of linear spaces*, Proc. Fifth
  Berkeley Sympos. Math. Statist. and Probability, Vol. II, Part 1 (1967), 55–61.
-/

public section

open Set Topology
open scoped NNReal

namespace TauCeti

variable {𝕜 E S F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [Semigroup S] [FunLike F S (E →L[𝕜] E)] [MulHomClass F S (E →L[𝕜] E)]

/-- **The Ryll-Nardzewski theorem for linear operators.** A semigroup of continuous linear operators
on a real or complex normed space that is uniformly bounded below, for instance a semigroup of
linear isometries, has a common fixed point in every nonempty weakly compact convex set that it maps
into itself. -/
theorem exists_mem_forall_apply_eq_of_antilipschitzWith (ρ : F) {C : ℝ≥0}
    (hρ : ∀ s, AntilipschitzWith C (ρ s)) {Q : Set E} (hQ : IsCompact (toWeakSpace 𝕜 E '' Q))
    (hQc : Convex ℝ Q) (hne : Q.Nonempty) (hmaps : ∀ s, MapsTo (ρ s) Q Q) :
    ∃ x ∈ Q, ∀ s, ρ s x = x := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  have hmap (s : S) (x : E) :
      WeakSpace.map (ρ s) (toWeakSpace 𝕜 E x) = toWeakSpace 𝕜 E (ρ s x) :=
    (WeakSpace.map_apply (ρ s) _).trans (by rw [LinearEquiv.symm_apply_apply])
  have hmapsW (s : S) : MapsTo (WeakSpace.map (ρ s)) (toWeakSpace 𝕜 E '' Q)
      (toWeakSpace 𝕜 E '' Q) :=
    mapsTo_image_iff.2 fun x hx ↦ ⟨ρ s x, hmaps s hx, (hmap s x).symm⟩
  let : SemigroupAction S (toWeakSpace 𝕜 E '' Q) :=
    { smul s := (hmapsW s).restrict
      mul_smul := by
        rintro s t ⟨_, x, hx, rfl⟩
        refine Subtype.ext ?_
        -- Unfold the action just defined.
        change WeakSpace.map (ρ (s * t)) (toWeakSpace 𝕜 E x) =
          WeakSpace.map (ρ s) (WeakSpace.map (ρ t) (toWeakSpace 𝕜 E x))
        rw [hmap, hmap, hmap, map_mul, mul_apply_eq_comp] }
  have hsmul (s : S) (x : toWeakSpace 𝕜 E '' Q) :
      ((s • x : toWeakSpace 𝕜 E '' Q) : WeakSpace 𝕜 E) = WeakSpace.map (ρ s) x := rfl
  have hsymm (s : S) (x : E) :
      (toWeakSpace 𝕜 E).symm (WeakSpace.map (ρ s) (toWeakSpace 𝕜 E x)) = ρ s x := by
    rw [hmap, LinearEquiv.symm_apply_apply]
  have : ContinuousConstSMul S (toWeakSpace 𝕜 E '' Q) :=
    ⟨fun s ↦ (WeakSpace.map (ρ s)).continuous.restrict (hmapsW s)⟩
  have hQcW : Convex ℝ (toWeakSpace 𝕜 E '' Q) :=
    hQc.linear_image ((toWeakSpace 𝕜 E).toLinearMap.restrictScalars ℝ)
  have hdist (x y : toWeakSpace 𝕜 E '' Q) (hxy : x ≠ y) : (0 : E) ∉ closure (range fun s : S ↦
      (toWeakSpace 𝕜 E).symm (s • x : toWeakSpace 𝕜 E '' Q) -
        (toWeakSpace 𝕜 E).symm (s • y : toWeakSpace 𝕜 E '' Q)) := by
    obtain ⟨_, x, hx, rfl⟩ := x
    obtain ⟨_, y, hy, rfl⟩ := y
    intro h0
    -- The differences `ρ s x - ρ s y` stay in the closed set `{z | ‖x - y‖ ≤ C * ‖z‖}`.
    have hclosed : IsClosed {z : E | ‖x - y‖ ≤ C * ‖z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have h : ‖x - y‖ ≤ C * ‖(0 : E)‖ := closure_minimal (range_subset_iff.2 fun s ↦ by
      simpa [hsmul, hsymm, dist_eq_norm] using (hρ s).le_mul_dist x y) hclosed h0
    exact hxy (Subtype.ext (congrArg (toWeakSpace 𝕜 E) (by simpa [sub_eq_zero] using h)))
  obtain ⟨⟨_, x, hx, rfl⟩, hfix⟩ := exists_forall_smul_eq_of_distal (S := S) hQ hQcW
    (hne.image _) (fun s x y a b ha hb hab ↦ by
      simp only [hsmul, map_add, ContinuousLinearMap.map_smul_of_tower]) hdist
  refine ⟨x, hx, fun s ↦ (toWeakSpace 𝕜 E).injective ?_⟩
  rw [← hmap, ← hsmul s ⟨toWeakSpace 𝕜 E x, mem_image_of_mem _ hx⟩, hfix s]

/-- In a real or complex Banach space, let a semigroup of continuous linear operators be uniformly
bounded below, for instance a semigroup of linear isometries. If the orbit of a vector `x` is
relatively weakly compact, then the closed convex hull of the orbit contains a common fixed point of
the semigroup. -/
theorem exists_mem_closure_convexHull_range_forall_apply_eq [CompleteSpace E] [Nonempty S] (ρ : F)
    {C : ℝ≥0} (hρ : ∀ s, AntilipschitzWith C (ρ s)) {x : E}
    (hx : IsCompact (closure (toWeakSpace 𝕜 E '' range fun s ↦ ρ s x))) :
    ∃ y ∈ closure (convexHull ℝ (range fun s ↦ ρ s x)), ∀ s, ρ s y = y := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine exists_mem_forall_apply_eq_of_antilipschitzWith ρ hρ
    (isCompact_toWeakSpace_closure_convexHull_iff.2 hx) (convex_convexHull ℝ _).closure
    ((range_nonempty _).convexHull.closure) fun s ↦ ?_
  refine MapsTo.closure (fun y hy ↦ ?_) (ρ s).continuous
  have h := ((ρ s : E →ₗ[𝕜] E).restrictScalars ℝ).image_convexHull (range fun s ↦ ρ s x)
  refine convexHull_mono ?_ (h.subset (mem_image_of_mem _ hy))
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact ⟨s * t, by simp⟩

end TauCeti
