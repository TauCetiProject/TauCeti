/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import TauCeti.GroupTheory.Amenable.WeakStar

/-!
# The action of a group on its means, and Day's fixed point criterion

A topological group `G` acts on the means on `TauCeti.UCB G` by `(g • m) f = m (L_(g⁻¹) f)`, where
`(L_g f)(x) = f (g⁻¹ * x)` is left translation. Since `L_g L_h = L_(g * h)`, this is a left action,
and its fixed points are exactly the left-invariant means. So `G` is amenable exactly when its
action on its means has a fixed point.

For the weak-* topology on means the action map `G × Mean G → Mean G` is jointly continuous: means
are `1`-Lipschitz, so evaluation is jointly continuous (`TauCeti.Mean.instContinuousEval`), and
`g ↦ L_g f` is norm-continuous. Through `TauCeti.Mean.toWeakDual` the means form a nonempty compact
convex subset of the weak-* dual `WeakDual ℝ (UCB G)`, a Hausdorff locally convex real space, and
each `g` acts on this subset by the restriction of the transpose of `L_(g⁻¹)`, a linear map, so
affinely. This is the action through which fixed point theorems for affine actions on compact
convex sets produce invariant means.

In particular we obtain one half of Day's fixed point theorem: if every jointly continuous affine
action of `G` on a nonempty compact convex subset of a Hausdorff locally convex real space has a
fixed point, then `G` is amenable. The spaces only need to range over the universe of `G`, which
contains `WeakDual ℝ (UCB G)`.

## Main definitions

* `TauCeti.Mean.instMulAction`: the action `(g • m) f = m (L_(g⁻¹) f)` of `G` on its means.
* `TauCeti.Mean.instMulActionRangeToWeakDual`: the same action on the set of means in the weak-*
  dual of `UCB G`.

## Main results

* `TauCeti.Mean.isLeftInvariant_iff_forall_smul_eq`: the fixed points of the action are the
  left-invariant means.
* `TauCeti.Mean.instContinuousSMul`, `TauCeti.Mean.instContinuousSMulRangeToWeakDual`: the action
  map is jointly continuous.
* `TauCeti.Mean.coe_smul_add_smul`: each `g` acts affinely on the means in the weak-* dual.
* `TauCeti.amenable_iff_exists_forall_smul_eq`: `G` is amenable exactly when its action on the
  means in the weak-* dual has a fixed point.
* `TauCeti.Amenable.of_forall_exists_smul_eq`: the reverse implication of Day's fixed point
  theorem.

## References

* M. M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5 (1961).
* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G.1.
-/

public section

noncomputable section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Mean

/-! ### The action on means -/

/-- A topological group `G` acts on its means by `(g • m) f = m (L_(g⁻¹) f)`. -/
instance instSMul : SMul G (Mean G) where
  smul g m := mk₀
    { toFun f := m (UCB.leftTranslation g⁻¹ f)
      map_add' f f' := by simp only [map_add]
      map_smul' c f := by simp only [map_smul, smul_eq_mul, RingHom.id_apply] }
    (fun f hf => map_nonneg m <| by
      simpa only [map_zero] using UCB.leftTranslation_le_leftTranslation_iff (g := g⁻¹).2 hf)
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, UCB.leftTranslation_apply_one, map_one])

/-- The defining formula `(g • m) f = m (L_(g⁻¹) f)` of the action of `G` on its means. -/
@[simp]
theorem smul_apply (g : G) (m : Mean G) (f : UCB G) :
    (g • m) f = m (UCB.leftTranslation g⁻¹ f) :=
  mk₀_apply _ _ _ f

/-- The action `(g • m) f = m (L_(g⁻¹) f)` of `G` on its means is a left action. -/
instance instMulAction : MulAction G (Mean G) where
  toSMul := instSMul
  one_smul m := ext fun f => by simp
  mul_smul g h m := ext fun f => by simp

/-- A mean is left invariant exactly when it is a fixed point of the action of `G` on its means. -/
theorem isLeftInvariant_iff_forall_smul_eq {m : Mean G} :
    m.IsLeftInvariant ↔ ∀ g : G, g • m = m := by
  refine ⟨fun hm g => ext fun f => ?_, fun h => isLeftInvariant_iff.2 fun g f => ?_⟩
  · simpa using hm.apply_leftTranslation g⁻¹ f
  · simpa using congr($(h g⁻¹) f)

/-- The action map `G × Mean G → Mean G` is jointly continuous for the weak-* topology on means. -/
instance instContinuousSMul : ContinuousSMul G (Mean G) where
  continuous_smul := by
    refine isEmbedding_toWeakDual.isInducing.continuous_iff.2 <|
      WeakDual.continuous_of_continuous_eval fun f => ?_
    simp only [Function.comp_def, toWeakDual_apply, smul_apply]
    exact continuous_snd.eval ((UCB.continuous_leftTranslation_apply f).comp
      (continuous_fst (X := G) (Y := Mean G)).inv)

/-! ### The action on the means in the weak-* dual -/

/-- The action of `G` on the set of means in the weak-* dual of `UCB G`, transported from the
action on `Mean G` along `TauCeti.Mean.toWeakDual`. -/
instance instMulActionRangeToWeakDual :
    MulAction G (Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) :=
  isEmbedding_toWeakDual.toHomeomorph.symm.toEquiv.mulAction G

/-- The action of `g` on the means in the weak-* dual is induced by the action on means. -/
@[simp]
theorem coe_smul_mk_toWeakDual (g : G) (m : Mean G) :
    ((g • (⟨m.toWeakDual, m, rfl⟩ : Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) :
      Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) : WeakDual ℝ (UCB G)) =
      (g • m).toWeakDual := by
  rw [Equiv.smul_def]
  simp

/-- The element `g` acts on the means in the weak-* dual by the transpose of `L_(g⁻¹)`. -/
theorem coe_smul_apply (g : G) (x : Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G)))
    (f : UCB G) :
    ((g • x : Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) : WeakDual ℝ (UCB G)) f =
      (x : WeakDual ℝ (UCB G)) (UCB.leftTranslation g⁻¹ f) := by
  obtain ⟨_, m, rfl⟩ := x
  simp

/-- Each element of `G` acts affinely on the means in the weak-* dual: it preserves convex
combinations of two points. -/
theorem coe_smul_add_smul (g : G) (x y : Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((g • (⟨a • (x : WeakDual ℝ (UCB G)) + b • (y : WeakDual ℝ (UCB G)),
        convex_range_toWeakDual x.property y.property ha hb hab⟩ :
          Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) :
      Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) : WeakDual ℝ (UCB G)) =
      a • ((g • x : Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) :
        WeakDual ℝ (UCB G)) +
      b • ((g • y : Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) :
        WeakDual ℝ (UCB G)) := by
  refine DFunLike.ext _ _ fun f => ?_
  -- Evaluate through `WeakDual.toStrongDual`, whose values at sums and multiples are computed.
  rw [coe_smul_apply, ← WeakDual.toStrongDual_apply, ← WeakDual.toStrongDual_apply (_ + _)]
  simp [coe_smul_apply]

/-- The action map of `G` on the means in the weak-* dual is jointly continuous. -/
instance instContinuousSMulRangeToWeakDual :
    ContinuousSMul G (Set.range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) where
  continuous_smul := by
    have e := isEmbedding_toWeakDual (G := G)
    simp only [Equiv.smul_def]
    exact e.toHomeomorph.continuous.comp <|
      continuous_fst.smul (e.toHomeomorph.symm.continuous.comp continuous_snd)

end Mean

/-- A topological group is amenable exactly when its action on the means in the weak-* dual of
`UCB G` has a fixed point. -/
theorem amenable_iff_exists_forall_smul_eq :
    Amenable G ↔
      ∃ x : Set.range (Mean.toWeakDual : Mean G → WeakDual ℝ (UCB G)), ∀ g : G, g • x = x := by
  refine ⟨fun ⟨m, hm⟩ => ⟨⟨m.toWeakDual, m, rfl⟩, fun g => Subtype.ext ?_⟩, ?_⟩
  · rw [Mean.coe_smul_mk_toWeakDual, Mean.isLeftInvariant_iff_forall_smul_eq.1 hm g]
  · rintro ⟨⟨_, m, rfl⟩, hx⟩
    refine ⟨m, Mean.isLeftInvariant_iff_forall_smul_eq.2 fun g => Mean.toWeakDual_injective ?_⟩
    simpa using congr(($(hx g) : WeakDual ℝ (UCB G)))

universe u

/-- **Day's fixed point theorem, reverse implication.** A topological group `G` is amenable if
every action of `G` by affine maps on a nonempty compact convex subset `K` of a Hausdorff locally
convex real space, with jointly continuous action map `G × K → K`, has a fixed point. The spaces
only range over the universe of `G`: the hypothesis is applied to the means in the weak-* dual of
`UCB G`. -/
theorem Amenable.of_forall_exists_smul_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (h : ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
      (K : Set E) (hKc : Convex ℝ K), IsCompact K → K.Nonempty →
      ∀ [MulAction G K] [ContinuousSMul G K],
        (∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
            a • ((g • x : K) : E) + b • ((g • y : K) : E)) →
        ∃ x : K, ∀ g : G, g • x = x) :
    Amenable G :=
  have : LocallyConvexSpace ℝ (WeakDual ℝ (UCB G)) := WeakBilin.locallyConvexSpace
  amenable_iff_exists_forall_smul_eq.2 <|
    h _ _ Mean.convex_range_toWeakDual Mean.isCompact_range_toWeakDual (Set.range_nonempty _)
      fun g x y _ _ ha hb hab => Mean.coe_smul_add_smul g x y ha hb hab

end TauCeti
