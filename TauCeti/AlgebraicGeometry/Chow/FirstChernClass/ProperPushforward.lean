/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.CartierDivisor.ProjectionFormula

/-!
# The projection formula for the first Chern class

Let `f : X ⟶ Y` be a proper morphism of schemes locally of finite type over a field and `L` a line
bundle on `Y`. For a cycle `α` on `X`, this file proves the projection formula
`f_* (c₁(f^* L) ∩ α) = c₁(L) ∩ f_* α` in the Chow group of `Y`.

It holds already for cycles, once Cartier divisors are chosen compatibly. Choose a Cartier divisor
`E_w` on the reduced closure of every point `w` of `Y`. For a point `v` of `X`, the morphism `f`
restricts to a proper dominant morphism `g_v` from the closure of `v` to the closure of `f v`. The
divisors `g_v^* E_{f v}` satisfy `f_* [g_v^* E_{f v}] = [κ(v) : κ(f v)] • [E_{f v}]`, and summing
over `v` gives `f_* (Σ_v α(v) [g_v^* E_{f v}]) = Σ_w (f_* α)(w) [E_w]`. If `E_w` represents the
restriction of `L`, then `g_v^* E_{f v}` represents the restriction of `f^* L`.

## Main declarations

* `Chow.pullbackCartierFamily`: the family `v ↦ g_v^* E_{f v}`, and
  `Chow.toLineBundleClass_pullbackCartierFamily`: its line bundles;
* `Chow.map_height_cartierIntersection_pullbackCartierFamily`: the projection formula for cycles;
* `Chow.properPushforward_cyclesC1`: the projection formula for `c₁`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 2.5(c).
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The morphism from the reduced closure of `v` to the reduced closure of `f v` induced by `f`. -/
private noncomputable abbrev closureMap (v : X) :
    (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme ⟶
      (vanishingIdeal ⟨closure {f v}, isClosed_closure⟩).subscheme :=
  subschemeMap _ _ f <| vanishingIdeal_le_map_vanishingIdeal f <|
    (Set.mapsTo_singleton.mpr (Set.mem_singleton (f v))).closure f.continuous

private instance (v : X) : IsDominant (closureMap f v) :=
  isDominant_subschemeMap_vanishingIdeal_closure_singleton f rfl _

/-- The pullback along `f : X ⟶ Y` of a family `E` of Cartier divisors on the reduced closures of
the points of `Y`: on the closure of `v`, it is the pullback of `E (f v)` along the dominant
morphism to the closure of `f v` induced by `f`. -/
noncomputable def pullbackCartierFamily (E : ∀ w : Y,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme) (v : X) :
    Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme :=
  (E (f v)).pullback (closureMap f v)
    (Scheme.CartierDivisor.isLocalEquationAt_one_of_isDominant _ _)

variable (E : ∀ w : Y,
  Scheme.CartierDivisor (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme)

/-- The value of the pulled-back family at `v` is the pullback of `E (f v)` along the morphism
`subschemeMap` from the closure of `v` to the closure of `f v`. -/
theorem pullbackCartierFamily_apply (v : X)
    (hle : vanishingIdeal ⟨closure {f v}, isClosed_closure⟩ ≤
      (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).map f)
    (h : (E (f v)).IsLocalEquationAt (subschemeMap _ _ f hle (genericPoint _)) 1) :
    pullbackCartierFamily f E v = (E (f v)).pullback (subschemeMap _ _ f hle) h :=
  (rfl)

/-- If `E (f v)` represents the restriction of `L` to the closure of `f v`, then the pulled-back
family represents the restriction of `f^* L` to the closure of `v`. -/
theorem toLineBundleClass_pullbackCartierFamily {a : LineBundleClass Y} {v : X}
    (h : (E (f v)).toLineBundleClass =
      LineBundleClass.pullback (vanishingIdeal ⟨closure {f v}, isClosed_closure⟩).subschemeι a) :
    (pullbackCartierFamily f E v).toLineBundleClass =
      LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
        (LineBundleClass.pullback f a) := by
  rw [pullbackCartierFamily, Scheme.CartierDivisor.toLineBundleClass_pullback, h,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, subschemeMap_subschemeι]

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (κ : Type u) [Field κ]
  [X.Over (Spec (.of κ))] [Y.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
  [f.IsOver (Spec (.of κ))] [IsProper f]

omit [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    [f.IsOver (Spec (.of κ))] in
include κ in
/-- The projection formula for one closure:
`f_* [g_v^* E_{f v}] = [κ(v) : κ(f v)] • [E_{f v}]`. -/
private lemma map_height_pullbackCartierFamily (v : X) :
    AlgebraicCycle.map f height height
        (AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
          height height (pullbackCartierFamily f E v).toAlgebraicCycle) =
      f.residueDegree v •
        AlgebraicCycle.map (vanishingIdeal ⟨closure {f v}, isClosed_closure⟩).subschemeι
          height height (E (f v)).toAlgebraicCycle := by
  let i := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  let j := (vanishingIdeal ⟨closure {f v}, isClosed_closure⟩).subschemeι
  let g := closureMap f v
  have hg : g ≫ j = i ≫ f := subschemeMap_subschemeι _ _ _ _
  have : IsProper (g ≫ j) := hg ▸ inferInstance
  have : IsProper g := .of_comp _ j
  let _ : (vanishingIdeal ⟨closure {f v}, isClosed_closure⟩).subscheme.Over (Spec (.of κ)) :=
    ⟨j ≫ Y ↘ Spec (.of κ)⟩
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {f v}, isClosed_closure⟩).subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ Y ↘ Spec (.of κ)))
  let _ : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.Over (Spec (.of κ)) :=
    ⟨g ≫ j ≫ Y ↘ Spec (.of κ)⟩
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (g ≫ j ≫ Y ↘ Spec (.of κ)))
  have : g.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have : j.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have hdeg : g.toRationalMap.topologicalDegree = f.residueDegree v := by
    rw [Scheme.Hom.topologicalDegree_toRationalMap,
      Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree,
      Scheme.Hom.residueDegree_eq_of_comp_eq hg]
    exact congrArg f.residueDegree (subschemeι_genericPoint_vanishingIdeal_closure_singleton v)
  have hcomp := AlgebraicCycle.map_height_comp κ g j (pullbackCartierFamily f E v).toAlgebraicCycle
  simp only [hg] at hcomp
  rw [← AlgebraicCycle.map_height_comp_of_isClosedImmersion]
  refine hcomp.trans ?_
  rw [pullbackCartierFamily, Scheme.CartierDivisor.map_height_toAlgebraicCycle_pullback κ, hdeg]
  exact map_nsmul (AddMonoidHom.mk' (AlgebraicCycle.map (R := ℤ) j height height)
    (AlgebraicCycle.map_add _ _ _)) _ _

omit [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    [f.IsOver (Spec (.of κ))] in
include κ in
/-- **The projection formula for cycles.** For a proper morphism `f : X ⟶ Y` over a field, a cycle
`α` on `X` and a family `E` of Cartier divisors on the closures of the points of `Y`, the
pushforward of the intersection of `α` with the pulled-back family is the intersection of `f_* α`
with `E`. This is an equality of cycles. -/
theorem map_height_cartierIntersection_pullbackCartierFamily (α : AlgebraicCycle X ℤ) :
    AlgebraicCycle.map f height height (cartierIntersection (pullbackCartierFamily f E) α) =
      cartierIntersection E (AlgebraicCycle.map f height height α) := by
  let _ : X.Over (Spec (.of κ)) := ⟨f ≫ Y ↘ Spec (.of κ)⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (f ≫ Y ↘ Spec (.of κ)))
  have : f.IsOver (Spec (.of κ)) := ⟨rfl⟩
  let c (v : X) : AlgebraicCycle X ℤ :=
    AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
      height height (pullbackCartierFamily f E v).toAlgebraicCycle
  let e (w : Y) : AlgebraicCycle Y ℤ :=
    AlgebraicCycle.map (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι
      height height (E w).toAlgebraicCycle
  have hc : LocallyFinite fun v ↦ (α v • c v).support :=
    Function.locallyFinsupp.locallyFinite_support_zsmul c
      (fun _ ↦ AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset _ _ _ _) α
  have hsum : cartierIntersection (pullbackCartierFamily f E) α =
      Function.locallyFinsupp.locallyFiniteSum (fun v ↦ α v • c v) hc := by
    ext x
    rw [cartierIntersection_apply, Function.locallyFinsupp.locallyFiniteSum_apply]
    rfl
  have hv (v : X) (y : Y) : AlgebraicCycle.map f height height (α v • c v) y =
      α v * f.residueDegree v * e (f v) y := by
    have h : AlgebraicCycle.map f height height (α v • c v) =
        α v • AlgebraicCycle.map f height height (c v) :=
      map_zsmul (AddMonoidHom.mk' (AlgebraicCycle.map (R := ℤ) f height height)
        (AlgebraicCycle.map_add _ _ _)) _ _
    rw [h, map_height_pullbackCartierFamily f E κ v]
    simp [e, mul_assoc]
  ext y
  have hfin := Function.locallyFinsupp.finite_support_apply _
    (AlgebraicCycle.locallyFinite_support_map f height height _ hc) y
  rw [hsum, AlgebraicCycle.map_locallyFiniteSum, Function.locallyFinsupp.locallyFiniteSum_apply,
    ← finsum_fiberwise f _ hfin, cartierIntersection_apply]
  -- Sum over the fibres of `f`: the summands over `w` all involve the same cycle `[E_w]`.
  refine finsum_congr fun w ↦ ?_
  rw [AlgebraicCycle.map_height_apply κ, ← finsum_set_coe_eq_finsum_mem, finsum_smul]
  refine finsum_congr fun ⟨v, hvw⟩ ↦ ?_
  obtain rfl : f v = w := hvw
  rw [hv, smul_eq_mul]

/-- **The projection formula for the first Chern class** (Fulton, *Intersection Theory*,
Proposition 2.5(c)): `f_* (c₁(f^* L) ∩ α) = c₁(L) ∩ f_* α` for a proper morphism `f : X ⟶ Y` of
schemes locally of finite type over a field, a line bundle `L` on `Y` and a cycle `α` on `X`. -/
theorem properPushforward_cyclesC1 {n : ℤ} (a : LineBundleClass Y)
    (α : cyclesOfDimension X (n + 1)) :
    ChowGroup.properPushforward κ f (cyclesC1 κ n (LineBundleClass.pullback f a) α) =
      cyclesC1 κ n a (cyclesMap κ f α) := by
  choose E hE using fun w : Y ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι a)
  rw [cyclesC1_eq_cycleClass κ fun w _ ↦ hE w,
    cyclesC1_eq_cycleClass κ fun v _ ↦ toLineBundleClass_pullbackCartierFamily f E (hE (f v)),
    ChowGroup.properPushforward_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesMap, coe_cyclesCartierIntersection, coe_cyclesCartierIntersection, coe_cyclesMap,
    map_height_cartierIntersection_pullbackCartierFamily f E κ]

end TauCeti.AlgebraicGeometry.Chow
