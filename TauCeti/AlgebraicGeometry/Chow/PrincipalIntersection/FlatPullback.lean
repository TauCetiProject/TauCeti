/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.FlatPullback
public import TauCeti.Topology.LocallyFinsupp.Indicator
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.Topology.LocallyFinsupp.Finsupp
import TauCeti.Topology.Sober

/-!
# Flat pullback of intersections with a function

Let `f : Y ⟶ X` be a flat morphism of pure relative dimension between schemes locally of finite
type over a field, and let `g` be a global function on `X`. Then intersecting with `g` commutes
with flat pullback of cycles:

`f^* (g · α) = f^* g · f^* α`

as cycles, for every cycle `α` on `X` (`Chow.pullback_principalIntersection`). This is the cycle
level form of Fulton, *Intersection Theory*, Proposition 2.3 (d), for principal divisors.

For a single integral closed subscheme `V` the identity reads `f^* div(g|_V) = div(f^* g|_{f⁻¹ V})`,
the sum on the right running over the components of `f⁻¹(V)` with their multiplicities. Over the
generic point of `V` this is the flat pullback of a principal cycle
(`AlgebraicGeometry.Scheme.Hom.pullback_div_apply`), and the general case follows by base change
along the closed immersion of `V` and the projection formula for closed immersions. A coefficient
of either side at a point `y` only involves the points of `α` specializing to the image of `y`,
which are finitely many, so the identity for single points extends to all cycles.

## Main results

* `Chow.pullback_principalIntersection`: `f^* (g · α) = f^* g · f^* α` for `f` flat of pure
  relative dimension over a field.
* `Chow.principalIntersection_indicator_specializes_apply`: the coefficient of `g · α` at `x` only
  depends on the points of `α` specializing to `x`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 2.3 (d) and §1.7.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.AlgebraicCycle (div)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Local

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The coefficient of `g · α` at `x` only depends on the coefficients of `α` at the points
specializing to `x`. -/
theorem principalIntersection_indicator_specializes_apply (g : Γ(X, ⊤))
    (α : AlgebraicCycle X ℤ) (x : X) :
    principalIntersection g (Function.locallyFinsupp.indicator α {v | v ⤳ x}) x =
      principalIntersection g α x := by
  classical
  rw [principalIntersection_apply, principalIntersection_apply]
  refine finsum_congr fun v ↦ ?_
  by_cases hv : v ⤳ x
  · rw [Function.locallyFinsupp.indicator_apply, Set.indicator_of_mem (by exact hv)]
  · rw [principalIntersection_single_apply_of_not_specializes _ hv, mul_zero, mul_zero]

end Local

section GenericPoint

variable {X W : Scheme.{u}}

/-- The pullback of the fundamental cycle of an irreducible scheme vanishes away from the generic
points of the source. -/
private lemma pullback_single_genericPoint_apply_of_notMem_genericPoints [IsLocallyNoetherian X]
    [IrreducibleSpace W] [DecidableEq W] (f : X ⟶ W) {v : X} (hv : v ∉ genericPoints X) :
    AlgebraicCycle.pullback f (Function.locallyFinsuppWithin.single (genericPoint W) (1 : ℤ)) v =
      0 := by
  rw [AlgebraicCycle.pullback_apply, Function.locallyFinsuppWithin.single_apply]
  split_ifs with hfv
  · refine mul_eq_zero_of_right _ (Nat.cast_eq_zero.mpr ?_)
    have hW : f v ∈ genericPoints W := hfv ▸ TauCeti.mem_genericPoints_iff.mpr fun y hy ↦
      (hy.antisymm (genericPoint_specializes y)).eq
    exact AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint f fun hg ↦
      hv (f.mem_genericPoints_of_isFiberGenericPoint hg hW)
  · exact zero_mul _

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
  [IsIntegral W] [IsLocallyNoetherian X] [IsLocallyNoetherian W]

/-- Pulling back the intersection of a function with the fundamental cycle of an integral scheme
along a flat morphism. -/
private lemma pullback_principalIntersection_single_genericPoint [DecidableEq W] (f : X ⟶ W)
    [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f] (h : Γ(W, ⊤)) :
    AlgebraicCycle.pullback f
        (principalIntersection h (Function.locallyFinsuppWithin.single (genericPoint W) 1)) =
      principalIntersection (f.appTop h)
        (AlgebraicCycle.pullback f (Function.locallyFinsuppWithin.single (genericPoint W) 1)) := by
  classical
  by_cases h0 : W.germToFunctionField ⊤ h = 0
  · -- A function with zero germ on an integral scheme is zero.
    obtain rfl : h = 0 := W.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
    simp [principalIntersection_zero]
  let r : W.functionFieldˣ := Units.mk0 _ h0
  have hdiv : principalIntersection h (Function.locallyFinsuppWithin.single (genericPoint W) 1) =
      div r := by
    ext x
    rw [principalIntersection_single_genericPoint_apply, AlgebraicCycle.div_apply, Units.val_mk0]
  ext x
  rw [hdiv, Scheme.Hom.pullback_div_apply k f n r x, principalIntersection_apply]
  -- Only the generic points of `X` contribute to the right hand side.
  rw [← TauCeti.finsum_comp_eq_of_injective (g := Subtype.val (p := (· ∈ genericPoints X)))
    Subtype.val_injective _ fun v hv ↦ ?_]
  · refine finsum_congr fun ξ ↦ ?_
    have hgen := f.isFiberGenericPoint_of_mem_genericPoints ξ.property
    have hfξ := (Flat.generalizingMap f).apply_eq_genericPoint_of_mem_genericPoints f.continuous
      ξ.property
    have : IsDominant ((vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι ≫ f) :=
      f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp (Flat.generalizingMap f)
        ξ.property
    have : IsLocallyNoetherian (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian
        (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
    simp only [AlgebraicCycle.pullback_apply, Function.locallyFinsuppWithin.single_apply, hfξ,
      ↓reduceIte, one_mul, AlgebraicCycle.pullbackMultiplicity_of_isField_stalk f hgen
        (hfξ ▸ Field.toIsField W.functionField)]
    congr 1
    by_cases hx : x ∈ Set.range (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
    · obtain ⟨w, rfl⟩ := hx
      rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
        principalIntersection_single_subschemeι_apply]
      refine congrArg (Scheme.ord · w) ((ConcreteCategory.congr_hom
        (((vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι ≫
          f).germToFunctionField_functionFieldMap ⊤) h).trans ?_)
      -- The sides differ by `Scheme.Hom.comp_app` and by `(ι ≫ f) ⁻¹ᵁ ⊤ = ⊤`, which holds by
      -- definition (`Scheme.Hom.preimage_top`) and occurs in the types of the sections.
      rfl
    · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx,
        principalIntersection_single_apply_of_not_specializes]
      exact fun hξx ↦ hx
        ((mem_range_subschemeι_vanishingIdeal_closure_singleton_iff _ x).mpr hξx)
  · -- A point with a nonzero coefficient in the pullback of the generic point is generic.
    exact mul_eq_zero_of_left (pullback_single_genericPoint_apply_of_notMem_genericPoints f
      fun hv' ↦ hv ⟨⟨v, hv'⟩, rfl⟩) _

end GenericPoint

section General

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- Flat pullback commutes with intersecting the closure of a single point with a function. By base
change along the reduced closure of the point, this is the case of the generic point of an integral
scheme. -/
private lemma pullback_principalIntersection_single [DecidableEq X] (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f] (g : Γ(X, ⊤)) (v : X) :
    AlgebraicCycle.pullback f (principalIntersection g (Function.locallyFinsuppWithin.single v 1)) =
      principalIntersection (f.appTop g)
        (AlgebraicCycle.pullback f (Function.locallyFinsuppWithin.single v 1)) := by
  classical
  let ι := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  -- The reduced closure `V` of `v` and its base change `Y ×_X V` are schemes over `k`.
  let : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.Over (Spec (.of k)) :=
    ⟨ι ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (ι ≫ X ↘ Spec (.of k)))
  have : IsLocallyNoetherian (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ι
  let : (pullback f ι).Over (Spec (.of k)) := ⟨pullback.fst f ι ≫ Y ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (pullback f ι ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst f ι ≫ Y ↘ Spec (.of k)))
  have : IsLocallyNoetherian (pullback f ι) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f ι)
  have : (pullback.snd f ι).IsOver (Spec (.of k)) := ⟨by
    -- Both structure morphisms are defined through `X` and `Y`.
    change pullback.snd f ι ≫ ι ≫ X ↘ Spec (.of k) = pullback.fst f ι ≫ Y ↘ Spec (.of k)
    rw [← Category.assoc, ← pullback.condition, Category.assoc, comp_over]⟩
  have : LocallyOfFiniteType f := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have H := IsPullback.of_hasPullback f ι
  have hv : Function.locallyFinsuppWithin.single v (1 : ℤ) = AlgebraicCycle.map ι height height
      (Function.locallyFinsuppWithin.single (genericPoint _) 1) := by
    rw [AlgebraicCycle.map_height_single_of_isClosedImmersion,
      subschemeι_genericPoint_vanishingIdeal_closure_singleton]
  have hg : (pullback.fst f ι).appTop (f.appTop g) = (pullback.snd f ι).appTop (ι.appTop g) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [hv, ← map_principalIntersection, ← AlgebraicCycle.map_height_pullback_of_isClosedImmersion H,
    ← AlgebraicCycle.map_height_pullback_of_isClosedImmersion H, ← map_principalIntersection, hg,
    pullback_principalIntersection_single_genericPoint k (pullback.snd f ι) n]

/-- **Flat pullback of an intersection with a function** (Fulton, *Intersection Theory*,
Proposition 2.3 (d), for principal divisors). For `f : Y ⟶ X` flat of pure relative dimension `n`
between schemes locally of finite type over a field `k`, a global function `g` on `X` and a cycle
`α` on `X`, `f^* (g · α) = f^* g · f^* α` as cycles. -/
theorem pullback_principalIntersection (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] (g : Γ(X, ⊤)) (α : AlgebraicCycle X ℤ) :
    AlgebraicCycle.pullback f (principalIntersection g α) =
      principalIntersection (f.appTop g) (AlgebraicCycle.pullback f α) := by
  classical
  let L := (AlgebraicCycle.pullback f).comp (principalIntersection g)
  let R := (principalIntersection (f.appTop g)).comp (AlgebraicCycle.pullback (R := ℤ) f)
  -- The two sides agree on finitely supported cycles.
  have hLR : L.comp Function.locallyFinsupp.ofFinsupp =
      R.comp Function.locallyFinsupp.ofFinsupp := by
    refine Finsupp.addHom_ext fun v c ↦ ?_
    have hs : Function.locallyFinsupp.ofFinsupp (Finsupp.single v c) =
        c • Function.locallyFinsuppWithin.single v 1 := by
      ext x
      simp [Finsupp.single_apply, Pi.single_apply]
    simp only [AddMonoidHom.comp_apply, hs, map_zsmul, L, R,
      pullback_principalIntersection_single k f n g v]
  ext y
  -- Both coefficients at `y` only involve the finitely many points of `α` specializing to `f y`.
  let β := Function.locallyFinsupp.indicator α {v | v ⤳ f y}
  have hfin : (Function.support β).Finite :=
    Function.locallyFinsupp.finite_support_indicator_setOf_specializes α (f y)
  have hβ : β = Function.locallyFinsupp.ofFinsupp (Finsupp.ofSupportFinite β hfin) := by
    ext
    rw [Function.locallyFinsupp.ofFinsupp_apply, Finsupp.ofSupportFinite_coe]
  have hL : L α y = L β y := by
    simp only [L, AddMonoidHom.comp_apply, AlgebraicCycle.pullback_apply, β,
      principalIntersection_indicator_specializes_apply]
  have hR : R α y = R β y := by
    simp only [R, AddMonoidHom.comp_apply]
    rw [← principalIntersection_indicator_specializes_apply _ (AlgebraicCycle.pullback f α),
      ← principalIntersection_indicator_specializes_apply _ (AlgebraicCycle.pullback f β)]
    congr 2
    ext w
    simp only [Function.locallyFinsupp.indicator_apply, Set.indicator, Set.mem_ofPred_eq]
    split_ifs with hw
    · rw [AlgebraicCycle.pullback_apply, AlgebraicCycle.pullback_apply,
        Function.locallyFinsupp.indicator_apply, Set.indicator_of_mem (hw.map f.continuous)]
    · rfl
  change L α y = R α y
  rw [hL, hR, hβ, ← AddMonoidHom.comp_apply L, hLR, AddMonoidHom.comp_apply]

end General

end TauCeti.AlgebraicGeometry.Chow
