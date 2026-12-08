/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import TauCeti.GroupTheory.Amenable.Basic

import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.Barycenter

/-!
# Day's fixed point theorem

A topological group is amenable exactly when every jointly continuous affine action on a
nonempty compact convex subset of a Hausdorff locally convex real space has a fixed point.
An invariant mean gives a fixed point by averaging an orbit. Conversely, the action on the
weak-* compact convex set of means gives an invariant mean from a fixed point.

## References

* M. M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5 (1961), 585–590.
* N. W. Rickert, *Amenable groups and groups with the fixed point property*, Trans. Amer. Math.
  Soc. 127 (1967), 221–232, Theorem 4.2.
-/

public section

open Set
open scoped BoundedContinuousFunction

namespace TauCeti

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Day's fixed point theorem, forward implication.** A jointly continuous affine action of
an amenable group on a nonempty compact convex set has a fixed point when the ambient real
space has separating dual, for example when it is Hausdorff and locally convex. The ambient
space may lie in any universe. -/
theorem exists_forall_smul_eq_of_amenable [Amenable G] {E : Type v} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [SeparatingDual ℝ E] {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) [MulAction G K] [ContinuousSMul G K]
    (haff : ∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
        a • ((g • x : K) : E) + b • ((g • y : K) : E)) :
    ∃ x : K, ∀ g : G, g • x = x := by
  let := isCompact_iff_compactSpace.mp hK
  obtain ⟨m, hm⟩ := Amenable.exists_isLeftInvariant (G := G)
  obtain ⟨x₀⟩ := hne.to_subtype
  obtain ⟨x, hx⟩ := m.exists_orbit_barycenter hKc x₀
  refine ⟨x, fun g => Subtype.ext (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun l => ?_)⟩
  let f : C(K, ℝ) := ⟨fun y => l y.val, l.continuous.comp continuous_subtypeVal⟩
  let f' : C(K, ℝ) := f.comp (Homeomorph.smul g).toContinuousMap
  have hf := hx f (fun y z a b ha hb hab => by
    simp [f, map_add, smul_eq_mul])
  have hf' := hx f' (fun y z a b ha hb hab => by
    simp only [f', f, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Homeomorph.coe_toContinuousMap, Homeomorph.smul_apply]
    rw [haff g y z a b ha hb hab, map_add, map_smul, map_smul]
    rfl)
  have h : m (UCB.orbit x₀ f') = m (UCB.orbit x₀ f) := by
    simpa only [f', UCB.leftTranslation_orbit, inv_inv] using
      hm.apply_leftTranslation g⁻¹ (UCB.orbit x₀ f)
  exact hf'.trans (h.trans hf.symm)

/-- **Day's fixed point theorem.** Amenability is equivalent to the fixed point property for
jointly continuous affine actions on nonempty compact convex sets in Hausdorff locally convex
real spaces. The converse uses the weak-* dual of `UCB G`, in the universe of `G`. -/
theorem amenable_iff_forall_exists_smul_eq (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    Amenable G ↔
      ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (K : Set E) (hKc : Convex ℝ K), IsCompact K → K.Nonempty →
        ∀ [MulAction G K] [ContinuousSMul G K],
          (∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
            ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
              a • ((g • x : K) : E) + b • ((g • y : K) : E)) →
          ∃ x : K, ∀ g : G, g • x = x := by
  constructor
  · intro h E _ _ _ _ _ _ _ K hKc hK hne _ _ haff
    exact exists_forall_smul_eq_of_amenable hK hKc hne haff
  · intro h
    obtain ⟨φ, hφ⟩ := h (WeakDual ℝ (UCB G)) (range Mean.toWeakDual)
      Mean.convex_range_toWeakDual Mean.isCompact_range_toWeakDual
      ⟨_, mem_range_self (Mean.eval G 1)⟩ Mean.smul_convexComb_range_toWeakDual
    obtain ⟨m, hm⟩ := φ.property
    have he : (⟨m.toWeakDual, mem_range_self m⟩ : range Mean.toWeakDual) = φ := Subtype.ext hm
    refine (amenable_iff G).2 ⟨m, m.isLeftInvariant_iff_forall_smul_eq.2 ?_⟩
    simpa only [he] using hφ

end TauCeti
