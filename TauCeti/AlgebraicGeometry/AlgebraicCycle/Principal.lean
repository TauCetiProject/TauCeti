/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# Principal cycles

This file defines the principal cycle `div(r) = Σ_x ord_x(r) [x]` of a nonzero rational function
`r` on a locally Noetherian integral scheme, as one of Mathlib's algebraic cycles, following
[Stacks, Section 42.17](https://stacks.math.columbia.edu/tag/02RO).

* `Scheme.exists_mem_nhds_finite_inter_support_ord`: the orders of vanishing of a nonzero rational
  function have locally finite support. The function is a unit on a nonempty open `U`, and on a
  Noetherian open only finitely many codimension-one points lie outside `U`.
* `Scheme.mem_closure_setOf_ord_ne_zero_iff`: by this local finiteness, the closure of a set of
  points at which a rational function has nonzero order is the union of their closures.
* `AlgebraicCycle.div r`: the principal cycle of `r`, with `div(r s) = div r + div s`,
  `div(r⁻¹) = -div r` and `div 1 = 0`.
* `AlgebraicCycle.map_height_div_of_isIso`: the pushforward of `div r` along an isomorphism is the
  principal cycle of the transported function.
* `AlgebraicCycle.toAlgebraicCycle_principalDivisor`: on a Noetherian integral scheme, `div r` is
  the principal Weil divisor of `r`, viewed as a cycle.
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

variable {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]

namespace Scheme

/-- The orders of a nonzero rational function on a locally Noetherian integral scheme have locally
finite support. The function is a unit on a nonempty open `U`, where its orders vanish, and a
Noetherian open `V` contains only finitely many codimension-one points outside `U`
(`CodimensionOnePoint.finite_setOfPred_notMem`). -/
lemma exists_mem_nhds_finite_inter_support_ord (r : W.functionFieldˣ) (z : W) :
    ∃ t ∈ 𝓝 z, (t ∩ Function.support fun x ↦ W.ord (r : W.functionField) x).Finite := by
  obtain ⟨U, -, f, hU, hfr, hf⟩ := exists_isUnit_germ_eq W (r : W.functionField) r.ne_zero
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have : IsNoetherianRing Γ(W, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : NoetherianSpace (Scheme.Opens.toScheme V) := noetherianSpace_of_isAffineOpen V hV
  have : Nonempty V := ⟨⟨z, hzV⟩⟩
  have : Nonempty ((Scheme.Opens.ι V) ⁻¹ᵁ U) := by
    obtain ⟨x, hxU, hxV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
      (Set.nonempty_coe_sort.mp hU) ⟨z, hzV⟩
    exact ⟨⟨⟨x, hxV⟩, hxU⟩⟩
  refine ⟨V, V.isOpen.mem_nhds hzV, ((CodimensionOnePoint.finite_setOfPred_notMem
    ((Scheme.Opens.ι V) ⁻¹ᵁ U)).image fun x ↦ (Scheme.Opens.ι V) x.val).subset ?_⟩
  rintro x ⟨hxV, hx⟩
  have hx1 : coheight x = 1 := by
    by_contra h
    exact hx (W.ord_eq_zero_of_coheight_neq_one h _)
  have hxU : x ∉ U := fun hxU ↦ hx (by rw [← hfr]; exact W.ord_of_isUnit hf hxU)
  obtain ⟨y, rfl⟩ : x ∈ Set.range (Scheme.Opens.ι V) := by rwa [Scheme.Opens.range_ι]
  exact ⟨⟨y, (coheight_eq_of_isOpenImmersion (Scheme.Opens.ι V)).symm.trans hx1⟩, hxU, rfl⟩

/-- A point lies in the closure of a set of points at which a rational function has nonzero
order exactly when it specializes from one of them. -/
theorem mem_closure_setOf_ord_ne_zero_iff (P : W → Prop) (f : W.functionField) {p : W} :
    p ∈ closure {q | P q ∧ W.ord f q ≠ 0} ↔ ∃ q, P q ∧ W.ord f q ≠ 0 ∧ q ⤳ p := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  set S := {q | P q ∧ W.ord f q ≠ 0}
  -- The points of `S` are locally finite, so the closure of `S` is the union of their closures.
  have hlf : LocallyFinite fun q : S ↦ ({q.val} : Set W) := by
    intro z
    obtain ⟨t, ht, hfin⟩ := exists_mem_nhds_finite_inter_support_ord (Units.mk0 f hf) z
    refine ⟨t, ht, (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro ⟨q, hqS⟩ ⟨_, rfl, hqt⟩
    exact ⟨hqt, hqS.2⟩
  rw [← Set.iUnion_of_singleton_coe S, hlf.closure_iUnion]
  simp only [Set.mem_iUnion, ← specializes_iff_mem_closure, Subtype.exists]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq.1, hq.2, hqp⟩, fun ⟨q, hq, hq0, hqp⟩ ↦ ⟨q, ⟨hq, hq0⟩, hqp⟩⟩

end Scheme

namespace AlgebraicCycle

/-- The principal cycle `div(r) = Σ_x ord_x(r) [x]` of a nonzero rational function `r` on a locally
Noetherian integral scheme, with coefficients Mathlib's orders of vanishing `Scheme.ord`. These
vanish away from the points of codimension one. -/
noncomputable def div (r : W.functionFieldˣ) : AlgebraicCycle W ℤ where
  toFun x := W.ord (r : W.functionField) x
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z _ := Scheme.exists_mem_nhds_finite_inter_support_ord r z

/-- The coefficients of `div r` are the orders of vanishing of `r`. -/
@[simp]
lemma div_apply (r : W.functionFieldˣ) (x : W) : div r x = W.ord (r : W.functionField) x :=
  (rfl)

/-- `div(r s) = div r + div s`. -/
@[simp]
lemma div_mul (r s : W.functionFieldˣ) : div (r * s) = div r + div s := by
  ext x
  simp [Scheme.ord_mul r.ne_zero s.ne_zero]

/-- `div(r⁻¹) = -div r`. -/
@[simp]
lemma div_inv (r : W.functionFieldˣ) : div r⁻¹ = -div r := by
  ext x
  simp

/-- The principal cycle of the constant function one vanishes. -/
@[simp]
lemma div_one : div (1 : W.functionFieldˣ) = 0 := by
  ext x
  simp

open CategoryTheory in
/-- The pushforward of the principal cycle of `r` along an isomorphism `f : W ⟶ X` of locally
Noetherian integral schemes is the principal cycle of the transported rational function
`(f⁻¹)^* r`. -/
lemma map_height_div_of_isIso {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (f : W ⟶ X)
    [IsIso f] (r : W.functionFieldˣ) :
    AlgebraicCycle.map f height height (div r) =
      div (Units.map (inv f).functionFieldMap.hom.toMonoidHom r) := by
  ext x
  obtain ⟨w, rfl⟩ := f.surjective x
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, div_apply, div_apply, Units.coe_map]
  refine Eq.trans ?_ (Scheme.ord_functionFieldMap (inv f) _ _).symm
  exact congrArg _ (Scheme.hom_inv_apply (asIso f) w).symm

/-- On a Noetherian integral scheme, the principal cycle of a rational function is the principal
Weil divisor of the function, extended by zero away from codimension one. -/
@[simp]
lemma toAlgebraicCycle_principalDivisor {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (r : X.functionFieldˣ) :
    SchemeWeilDivisor.toAlgebraicCycle
      ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul r)) = div r := by
  ext x
  by_cases hx : coheight x = 1
  · rw [SchemeWeilDivisor.toAlgebraicCycle_apply _ ⟨x, hx⟩, div_apply]
    -- The coefficient `coeff D x` of a Weil divisor is by definition its value `D x`.
    refine ((WeilDivisor.OrderSystem.ofScheme X).coeff_principalDivisor _ _).trans ?_
    simp
  · rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx, div_apply,
      Scheme.ord_eq_zero_of_coheight_neq_one hx]

end AlgebraicCycle

end TauCeti.AlgebraicGeometry
