/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ProperPushforward
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.CartierDivisor.FlatPullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.Topology.Sober

/-!
# Flat pullback of the first Chern class

Let `f : X ⟶ Y` be a flat morphism of pure relative dimension `n` between schemes locally of finite
type over a field and `L` a line bundle on `Y`. For a `(k + 1)`-cycle `α` on `Y`, this file proves
`f^* (c₁(L) ∩ α) = c₁(f^* L) ∩ f^* α` in the Chow group `CH_{k+n}(X)`.

As for the projection formula (`Chow.properPushforward_cyclesC1`), this holds already for cycles,
once Cartier divisors are chosen compatibly. Choose a Cartier divisor `E_w` on the reduced closure
of every point `w` of `Y`, and on the closure of a point `v` of `X` take its pullback
`g_v^* E_{f v}` along the dominant morphism `g_v = f.closureMap v` (`Chow.pullbackCartierFamily`).
Then `f^* (Σ_w α(w) [E_w]) = Σ_v (f^* α)(v) [g_v^* E_{f v}]` as cycles.

For the closure `V` of a single point `w`, the base change `X ×_Y V ⟶ V` of `f` is flat onto the
integral scheme `V`, and the flat pullback of the cycle of `E_w` along it is the sum of the cycles
of the pullbacks of `E_w` to the reduced irreducible components of `X ×_Y V`, counted with the
lengths of their generic local rings
(`TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.pullback_toAlgebraicCycle_apply`). Flat pullback
commutes with pushforward along the closed immersion `V ⟶ Y`, and the projection formula for the
closed immersion `X ×_Y V ⟶ X` transports the intersection back to `X`. A coefficient of either
side at a point `x` only involves the finitely many points of `α` specializing to `f x`, so the
identity for single points extends to all cycles.

## Main declarations

* `Chow.pullback_cartierIntersection`: `f^* (Σ_w α(w) [E_w]) = Σ_v (f^* α)(v) [g_v^* E_{f v}]` for
  `f` flat of pure relative dimension over a field;
* `Chow.flatPullback_cyclesC1`: `f^* (c₁(L) ∩ α) = c₁(f^* L) ∩ f^* α`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 2.3 (d) and Proposition 2.5 (d).
* [The Stacks Project, Section 42.25](https://stacks.math.columbia.edu/tag/02SN).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (κ : Type u) [Field κ]

section GenericPoint

variable {X W : Scheme.{u}} [X.Over (Spec (.of κ))] [W.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (W ↘ Spec (.of κ))]
  [IsIntegral W] [IsLocallyNoetherian X] [IsLocallyNoetherian W]

/-- On an integral base `W`, the flat pullback of the cycle of a Cartier divisor `D` is the
intersection of `f^* [W]` with any family of Cartier divisors which, on the closures of the generic
points of `X`, are the pullbacks of `D`. -/
private lemma pullback_toAlgebraicCycle_eq_cartierIntersection [DecidableEq W] (f : X ⟶ W) [Flat f]
    [f.IsOver (Spec (.of κ))] (n : ℕ) [PureRelativeDimension n f]
    (D : Scheme.CartierDivisor W)
    (G : ∀ v : X,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)
    (hG : ∀ (ξ : X) (hξ : ξ ∈ genericPoints X), G ξ =
      haveI := f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
        (Flat.generalizingMap f) hξ
      D.pullback ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ f)
        (Scheme.CartierDivisor.isLocalEquationAt_one_of_isDominant _ D)) :
    AlgebraicCycle.pullback f D.toAlgebraicCycle =
      cartierIntersection G
        (AlgebraicCycle.pullback f (Function.locallyFinsuppWithin.single (genericPoint W) 1)) := by
  ext x
  rw [D.pullback_toAlgebraicCycle_apply κ f n x, cartierIntersection_apply]
  -- Only the generic points of `X` contribute to the right hand side.
  rw [← TauCeti.finsum_comp_eq_of_injective (g := Subtype.val (p := (· ∈ genericPoints X)))
    Subtype.val_injective _ fun v hv ↦ ?_]
  · refine finsum_congr fun ξ ↦ ?_
    have hgen := f.isFiberGenericPoint_of_mem_genericPoints ξ.property
    have hfξ := (Flat.generalizingMap f).apply_eq_genericPoint_of_mem_genericPoints f.continuous
      ξ.property
    simp only [AlgebraicCycle.pullback_apply, Function.locallyFinsuppWithin.single_apply, hfξ,
      ↓reduceIte, one_mul, AlgebraicCycle.pullbackMultiplicity_of_isField_stalk f hgen
        (hfξ ▸ Field.toIsField W.functionField), hG ξ.val ξ.property, smul_eq_mul]
  · -- A point with a nonzero coefficient in the pullback of the generic point is generic.
    rw [AlgebraicCycle.pullback_single_genericPoint_apply_of_notMem_genericPoints f 1
      fun hv' ↦ hv ⟨⟨v, hv'⟩, rfl⟩, zero_smul]

end GenericPoint

section General

variable {X Y : Scheme.{u}} [X.Over (Spec (.of κ))] [Y.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (E : ∀ w : Y, Scheme.CartierDivisor (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme)

/-- Flat pullback commutes with intersecting the closure of a single point with a family of Cartier
divisors. By base change along the reduced closure `V` of the point, this is the case of the
generic point of the integral scheme `V`. -/
private lemma pullback_cartierIntersection_single [DecidableEq Y] (f : X ⟶ Y) [Flat f]
    [f.IsOver (Spec (.of κ))] (n : ℕ) [PureRelativeDimension n f] (w : Y) :
    AlgebraicCycle.pullback f (cartierIntersection E (Function.locallyFinsuppWithin.single w 1)) =
      cartierIntersection (pullbackCartierFamily f E)
        (AlgebraicCycle.pullback f (Function.locallyFinsuppWithin.single w 1)) := by
  classical
  let ι := (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme ↘ Spec (.of κ)) :=
    ι.locallyOfFiniteType_over_of_isOver _
  have : IsLocallyNoetherian (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ι
  have : IsLocallyNoetherian (pullback f ι) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f ι)
  -- The base change of the reduced closure of `w` is a scheme over `κ` through `X`.
  refine (pullback.fst f ι).induced_over (Spec (.of κ)) ?_
  intro _ _ _
  have : (pullback.snd f ι).IsOver (Spec (.of κ)) := f.isOver_pullback_snd _ ι
  have : LocallyOfFiniteType f := f.locallyOfFiniteType_of_isOver (Spec (.of κ))
  have H := IsPullback.of_hasPullback f ι
  rw [cartierIntersection_single, one_smul,
    ← AlgebraicCycle.map_height_single_genericPoint_vanishingIdeal_closure_singleton w (1 : ℤ),
    ← AlgebraicCycle.map_height_pullback_of_isClosedImmersion H,
    ← AlgebraicCycle.map_height_pullback_of_isClosedImmersion H,
    ← map_height_cartierIntersection_pullbackCartierFamily (pullback.fst f ι) _ κ,
    pullbackCartierFamily_comp]
  refine congrArg (AlgebraicCycle.map _ height height) <|
    pullback_toAlgebraicCycle_eq_cartierIntersection κ (pullback.snd f ι) n (E w) _
      fun ξ hξ ↦ ?_
  have := (pullback.snd f ι).isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
    (Flat.generalizingMap _) hξ
  -- The generic points of `X ×_Y V` lie over the generic point of `V`, which maps to `w`.
  refine pullbackCartierFamily_eq_pullback _ E ?_ _ ?_
  · rw [pullback.condition, Scheme.Hom.comp_apply,
      (Flat.generalizingMap _).apply_eq_genericPoint_of_mem_genericPoints
        (pullback.snd f ι).continuous hξ,
      subschemeι_genericPoint_vanishingIdeal_closure_singleton]
  · rw [Category.assoc, pullback.condition]

/-- **Flat pullback of an intersection with Cartier divisors** (Fulton, *Intersection Theory*,
Proposition 2.3 (d)). For `f : X ⟶ Y` flat of pure relative dimension `n` between schemes locally
of finite type over a field `κ`, a family `E` of Cartier divisors on the closures of the points of
`Y` and a cycle `α` on `Y`, `f^* (Σ_w α(w) [E_w]) = Σ_v (f^* α)(v) [g_v^* E_{f v}]` as cycles,
where `g_v^* E_{f v}` is the pullback of `E_{f v}` to the closure of `v`
(`Chow.pullbackCartierFamily`). -/
theorem pullback_cartierIntersection (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of κ))] (n : ℕ)
    [PureRelativeDimension n f] (α : AlgebraicCycle Y ℤ) :
    AlgebraicCycle.pullback f (cartierIntersection E α) =
      cartierIntersection (pullbackCartierFamily f E) (AlgebraicCycle.pullback f α) := by
  classical
  let L := (AlgebraicCycle.pullback f).comp (cartierIntersection E)
  let R := (cartierIntersection (pullbackCartierFamily f E)).comp
    (AlgebraicCycle.pullback (R := ℤ) f)
  -- The two sides agree on finitely supported cycles.
  have hLR : L.comp Function.locallyFinsupp.ofFinsupp =
      R.comp Function.locallyFinsupp.ofFinsupp := by
    refine Finsupp.addHom_ext fun w c ↦ ?_
    have hs : Function.locallyFinsupp.ofFinsupp (Finsupp.single w c) =
        c • Function.locallyFinsuppWithin.single w 1 := by
      ext x
      simp [Finsupp.single_apply, Pi.single_apply]
    simp only [AddMonoidHom.comp_apply, hs, map_zsmul, L, R,
      pullback_cartierIntersection_single κ E f n w]
  ext x
  -- Both coefficients at `x` only involve the finitely many points of `α` specializing to `f x`.
  let β := Function.locallyFinsupp.indicator α {w | w ⤳ f x}
  have hfin : (Function.support β).Finite :=
    Function.locallyFinsupp.finite_support_indicator_setOf_specializes α (f x)
  have hβ : β = Function.locallyFinsupp.ofFinsupp (Finsupp.ofSupportFinite β hfin) := by
    ext
    rw [Function.locallyFinsupp.ofFinsupp_apply, Finsupp.ofSupportFinite_coe]
  have hL : L α x = L β x := by
    simp only [L, AddMonoidHom.comp_apply, AlgebraicCycle.pullback_apply, β,
      cartierIntersection_indicator_specializes_apply]
  have hR : R α x = R β x := by
    simp only [R, AddMonoidHom.comp_apply]
    rw [← cartierIntersection_indicator_specializes_apply _ (AlgebraicCycle.pullback f α),
      ← cartierIntersection_indicator_specializes_apply _ (AlgebraicCycle.pullback f β)]
    congr 2
    ext v
    rw [Function.locallyFinsupp.indicator_apply, Function.locallyFinsupp.indicator_apply]
    by_cases hv : v ∈ {v | v ⤳ x}
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, AlgebraicCycle.pullback_apply,
        AlgebraicCycle.pullback_apply, Function.locallyFinsupp.indicator_apply,
        Set.indicator_of_mem (Specializes.map hv f.continuous)]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
  have h : L α x = R α x := by
    rw [hL, hR, hβ, ← AddMonoidHom.comp_apply L, hLR, AddMonoidHom.comp_apply]
  simpa only [L, R, AddMonoidHom.comp_apply] using h

/-- **Flat pullback of the first Chern class** (Fulton, *Intersection Theory*, Proposition 2.5 (d);
[Stacks, Section 42.25](https://stacks.math.columbia.edu/tag/02SN)):
`f^* (c₁(L) ∩ α) = c₁(f^* L) ∩ f^* α` in `CH_{k+n}(X)`, for a flat morphism `f : X ⟶ Y` of pure
relative dimension `n` between schemes locally of finite type over a field, a line bundle `L` on
`Y` and a `(k + 1)`-cycle `α` on `Y`. -/
theorem flatPullback_cyclesC1 (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of κ))] (n : ℕ)
    [PureRelativeDimension n f] {k : ℤ} (a : LineBundleClass Y)
    (α : cyclesOfDimension Y (k + 1)) :
    ChowGroup.flatPullback κ f n (cyclesC1 κ k a α) =
      cyclesC1 κ (k + n) (LineBundleClass.pullback f a)
        ⟨AlgebraicCycle.pullback f α, add_right_comm k 1 (n : ℤ) ▸
          pullback_mem_cyclesOfDimension κ f n α.property⟩ := by
  choose E hE using fun w : Y ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι a)
  rw [cyclesC1_eq_cycleClass κ fun w _ ↦ hE w,
    cyclesC1_eq_cycleClass κ fun v _ ↦ toLineBundleClass_pullbackCartierFamily f E (hE (f v)),
    ChowGroup.flatPullback_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesPullback, coe_cyclesCartierIntersection, coe_cyclesCartierIntersection,
    pullback_cartierIntersection κ E f n]

end General

end TauCeti.AlgebraicGeometry.Chow
