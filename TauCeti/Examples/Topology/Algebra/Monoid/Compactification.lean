/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Int
public import TauCeti.Topology.Algebra.Monoid.Compactification.Group

/-!
# Examples of semigroup compactifications

* The order of the factors in the product of the compactification is the order in `M`.
* A compact Hausdorff group is its own compactification for the algebra of all continuous functions.
  In particular, all its continuous functions are almost periodic.
* The addition of the Stone–Čech compactification of `ℤ`, attached to the algebra of all bounded
  functions, is not jointly continuous. So the criterion for joint continuity by totally bounded
  sets of translates is not vacuous.
-/

public section

noncomputable section

open StarSubalgebra
open scoped BoundedContinuousFunction

/-- The product of two points of `M` in the compactification evaluates `f` at their product, in the
same order. -/
example {M : Type*} [Monoid M] [TopologicalSpace M] [SeparatelyContinuousMul M]
    (A : StarSubalgebra ℂ (M →ᵇ ℂ)) [IsClosed (A : Set (M →ᵇ ℂ))] [A.IsMAdmissible] (x y : M)
    (f : A) : (A.toCompactification x * A.toCompactification y) f = (f : M →ᵇ ℂ) (x * y) := by
  simp

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- A compact Hausdorff group is its own compactification. -/
example : G ≃ₜ* (⊤ : StarSubalgebra ℂ (G →ᵇ ℂ)).Compactification :=
  compactificationContinuousMulEquiv injective_toCompactification_top

/-- Every continuous function on a compact Hausdorff group is almost periodic. -/
example (f : G →ᵇ ℂ) :
    TotallyBounded (Set.range fun a ↦ f.compContinuous (ContinuousMap.mulLeft a)) := by
  let e : G ≃ₜ* (⊤ : StarSubalgebra ℂ (G →ᵇ ℂ)).Compactification :=
    compactificationContinuousMulEquiv injective_toCompactification_top
  have : ContinuousMul (⊤ : StarSubalgebra ℂ (G →ᵇ ℂ)).Compactification :=
    e.symm.toHomeomorph.isInducing.continuousMul e.symm
  exact Compactification.continuousMul_iff_totallyBounded.1 this f StarSubalgebra.mem_top

end Compact

/-- The addition of the compactification of `ℤ` attached to all bounded functions is not jointly
continuous: the translates of the indicator function of `{0}` are at distance at least `1` from each
other. -/
example : ¬ ContinuousAdd (⊤ : StarSubalgebra ℂ (ℤ →ᵇ ℂ)).Compactification := by
  rw [Compactification.continuousAdd_iff_totallyBounded]
  push Not
  let f : ℤ →ᵇ ℂ := .ofNormedAddCommGroup (Pi.single 0 1) continuous_of_discreteTopology 1
    fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  refine ⟨f, StarSubalgebra.mem_top, fun h ↦ ?_⟩
  obtain ⟨t, ht, hft⟩ := Metric.totallyBounded_iff.1 h (1 / 2) (by norm_num)
  choose g hg hfg using fun a : ℤ ↦ Set.mem_iUnion₂.1 (hft ⟨a, rfl⟩)
  -- Two different translates lie in the same ball of radius `1 / 2`.
  obtain ⟨a, -, b, -, hab, hgab⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo (fun a _ ↦ hg a) ht
  have hd := (dist_triangle_right _ _ (g a)).trans_lt
    (add_lt_add (hfg a) (hgab ▸ hfg b))
  have h1 := (BoundedContinuousFunction.dist_coe_le_dist (-a)).trans_lt hd
  have hba : b + -a ≠ 0 := by lia
  norm_num [f, hba] at h1
