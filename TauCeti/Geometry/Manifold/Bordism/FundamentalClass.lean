/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Unoriented
public import TauCeti.Geometry.Manifold.Bordism.Basic
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological

/-!
# The fundamental class of an unoriented bordism class

Let `K` be a Dedekind-finite ring whose only unit is `1`, such as `ZMod 2`. A cycle `f : M → X` of
unoriented bordism has a class `f_*[M]` in `Hₙ(X; K)`, the image of the fundamental class of the
closed manifold `M` (`TauCeti.BordismCycle.fundamentalClass`). It is natural in `X` and additive on
disjoint unions, and bordant cycles have the same class (`TauCeti.Bordism.fundamentalClass_eq`): the
fundamental class of the boundary of a compact manifold `W` is zero in the homology of `W`.

So a cycle whose class is not zero does not bound. For instance, a nonempty closed manifold which is
a retract of `X` is not null-bordant over `X`, such as `M` over itself by the identity
(`TauCeti.BordismCycle.not_nonempty_bordism_empty_of_leftInverse`).

## Main definitions and results

* `TauCeti.BordismCycle.fundamentalClass`: the class of a cycle, with its values on images,
  disjoint unions, the empty cycle, and homeomorphic cycles.
* `TauCeti.Bordism.fundamentalClass_eq`: bordant cycles have the same class.
* `TauCeti.BordismCycle.not_nonempty_bordism_empty_of_leftInverse`: a nonempty closed manifold which
  is a retract of `X` does not bound over `X`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3.
* H. Miller, *Notes on Cobordism*, Chapter 1, Section 1, for the homomorphism from unoriented
  bordism to homology.
-/

public section

noncomputable section

open Set Topology ContinuousMap
open scoped Manifold ContDiff

universe w

namespace TauCeti

namespace BordismCycle

variable {n : ℕ} {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]

/-- **The fundamental class of a cycle** `f : M → X` with coefficients in a Dedekind-finite ring `K`
whose only unit is `1`, such as `ZMod 2`: the image in `Hₙ(X; K)` of the fundamental class of the
closed manifold `M`. -/
def fundamentalClass (s : BordismCycle.{w} n X) :
    ((singularChains K).obj (TopCat.of X)).homology n :=
  singularHomologyMap K n s.toContinuousMap (unorientedFundamentalClass K n s.M)

/-- The equation which defines `TauCeti.BordismCycle.fundamentalClass`. -/
theorem fundamentalClass_def (s : BordismCycle.{w} n X) : fundamentalClass K s =
    singularHomologyMap K n s.toContinuousMap (unorientedFundamentalClass K n s.M) :=
  (rfl)

/-- The fundamental class of the image of a cycle under `g` is the image of its fundamental
class. -/
@[simp]
theorem fundamentalClass_map (g : C(X, Y)) (s : BordismCycle.{w} n X) :
    fundamentalClass K (s.map g) = singularHomologyMap K n g (fundamentalClass K s) := by
  rw [fundamentalClass_def, fundamentalClass_def, ← singularHomologyMap_comp, toContinuousMap_map]
  -- The manifold of `s.map g` is that of `s`, by definition.
  rfl

/-- The fundamental class of a disjoint union is the sum of the fundamental classes. -/
@[simp]
theorem fundamentalClass_sum (s t : BordismCycle.{w} n X) :
    fundamentalClass K (s.sum t) = fundamentalClass K s + fundamentalClass K t := by
  rw [fundamentalClass_def, fundamentalClass_def, fundamentalClass_def,
    ← toContinuousMap_sum_comp_inl s t, ← toContinuousMap_sum_comp_inr s t,
    singularHomologyMap_comp, singularHomologyMap_comp, ← map_add]
  exact congrArg _ (unorientedFundamentalClass_sum K n s.M t.M)

/-- The fundamental class of the empty cycle is zero. -/
@[simp]
theorem fundamentalClass_empty : fundamentalClass K (empty.{w} n X) = 0 := by
  have : Subsingleton (((singularChains K).obj (TopCat.of (empty.{w} n X).M)).homology n) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularHomology_of_isEmpty (ModuleCat.of K K) _ n)
  rw [fundamentalClass_def, Subsingleton.elim (unorientedFundamentalClass K n _) 0, map_zero]

/-- Cycles which are homeomorphic over `X` have the same fundamental class. -/
theorem fundamentalClass_eq_of_homeomorph {s t : BordismCycle.{w} n X} (e : s.M ≃ₜ t.M)
    (he : ∀ x, t.f (e x) = s.f x) : fundamentalClass K s = fundamentalClass K t := by
  have h : s.toContinuousMap = t.toContinuousMap.comp e.toContinuousMap :=
    ContinuousMap.ext fun x ↦ by simpa using (he x).symm
  rw [fundamentalClass_def, fundamentalClass_def, h, singularHomologyMap_comp,
    singularHomologyMap_unorientedFundamentalClass]

end BordismCycle

namespace Bordism

variable {n : ℕ} {X : Type w} [TopologicalSpace X] {s t : BordismCycle.{w} n X}

/-- **The fundamental class is an invariant of bordism.** Bordant cycles have the same fundamental
class in `Hₙ(X; K)`, for every Dedekind-finite ring `K` whose only unit is `1`. -/
theorem fundamentalClass_eq (B : Bordism s t) (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]
    [Subsingleton Kˣ] : s.fundamentalClass K = t.fundamentalClass K := by
  let I := 𝓡∂ (n + 1)
  let e : s.M ⊕ t.M ≃ₜ I.boundary B.W := B.boundaryDiffeomorph.toHomeomorph
  let j : C(s.M ⊕ t.M, X) := B.F.comp ((ContinuousMap.subtypeVal (I.boundary B.W)).comp
    e.toContinuousMap)
  have hs : j.comp ⟨Sum.inl, continuous_inl⟩ = s.toContinuousMap :=
    ContinuousMap.ext fun x ↦ (B.F_inl x).trans (congrFun s.coe_toContinuousMap x).symm
  have ht : j.comp ⟨Sum.inr, continuous_inr⟩ = t.toContinuousMap :=
    ContinuousMap.ext fun y ↦ (B.F_inr y).trans (congrFun t.coe_toContinuousMap y).symm
  -- The fundamental class of the boundary of `B.W` is zero in the homology of `B.W`.
  have h₀ := singularHomologyMap_subtypeVal_unorientedFundamentalClass_eq_zero K (n := n)
    (B := I.boundary B.W) (I.isOpen_interior_of_finiteDimensional B.W).isOpenEmbedding_subtypeVal
    (by rw [Subtype.range_coe, I.compl_boundary])
    (isCollared_subtypeVal_boundary_of_compactSpace (n := n) (M := B.W))
  have h : singularHomologyMap K n j (unorientedFundamentalClass K n (s.M ⊕ t.M)) = 0 := by
    simp only [j, singularHomologyMap_comp, singularHomologyMap_unorientedFundamentalClass, h₀,
      map_zero]
  rw [unorientedFundamentalClass_sum, map_add, ← singularHomologyMap_comp,
    ← singularHomologyMap_comp, hs, ht, ← BordismCycle.fundamentalClass_def,
    ← BordismCycle.fundamentalClass_def] at h
  -- The only unit of `K` is `1`, so `-1 = 1`.
  have h₁ : (-1 : K) = 1 := congrArg Units.val (Subsingleton.elim (-1 : Kˣ) 1)
  rw [eq_neg_of_add_eq_zero_left h, ← neg_one_smul K, h₁, one_smul]

end Bordism

namespace BordismCycle

variable {n : ℕ} {X : Type w} [TopologicalSpace X]

/-- **Retracts do not bound.** Let `f : M → X` be a cycle with `M` nonempty, such that `f` has a
continuous left inverse, for instance the identity of a nonempty closed manifold. Then it is not
bordant over `X` to the empty cycle, since its class in mod `2` homology is not zero. -/
theorem not_nonempty_bordism_empty_of_leftInverse (s : BordismCycle.{w} n X) [Nonempty s.M]
    {g : C(X, s.M)} (hg : Function.LeftInverse g s.f) :
    ¬ Nonempty (Bordism s (empty n X)) := by
  rintro ⟨B⟩
  let K := ULift.{w} (ZMod 2)
  have : Subsingleton Kˣ :=
    (Units.mapEquiv (ULift.ringEquiv (R := ZMod 2)).toMulEquiv).toEquiv.subsingleton
  have h := B.fundamentalClass_eq K
  rw [fundamentalClass_empty, fundamentalClass_def] at h
  have hid : g.comp s.toContinuousMap = .id _ := ContinuousMap.ext fun x ↦ by simpa using hg x
  refine unorientedFundamentalClass_ne_zero (K := K) (n := n) (M := s.M) ?_
  rw [← singularHomologyMap_id (unorientedFundamentalClass K n s.M), ← hid,
    singularHomologyMap_comp, h, map_zero]

end BordismCycle

end TauCeti
