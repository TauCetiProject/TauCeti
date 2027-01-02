/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Ample
public import TauCeti.AlgebraicGeometry.Quotient.RelationFamily.Basic

/-! # Equations for a family of equivalence classes

The theorem `IsEquivalenceRelation.eventually_exists_relationFamily_app_eq_baseIdeal_of_isAmple`
chooses sections on the product once in each sufficiently high degree. Pulling them back along a
generalized point gives equations for its class. Evaluating them on a pair tests equality of the
classes even over a nonreduced test scheme.

For a compactification `Z ⟶ P`, apply
`Scheme.IdealSheafData.eventually_comap_eq_baseIdeal_of_isAmple` to the ideal of the
relation in the product of `Z` and `P`. The kernel of restriction in a single high degree
then recovers the class in the ambient scheme, with a degree bound independent of the test. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.IsEquivalenceRelation

variable {S Z R : Scheme.{u}} {f : Z ⟶ S} {i : R ⟶ pullback f f}

/-- A fixed list of equations cuts out all the classes of a closed equivalence relation.
For any two generalized points the classes coincide exactly when every equation vanishes
on the pair. This requires no flatness or reducedness of the test scheme. -/
public theorem eventually_exists_relationFamily_app_eq_baseIdeal_of_isAmple
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] [i.ker.sheaf.IsFiniteType] (L : InvertibleSheaf (pullback f f))
    (hL : (LineBundleClass.mk L).IsAmple) :
    ∀ᶠ n in atTop, ∃ (k : ℕ) (s : Fin k → Γ((TauCeti.tensorPow L n).obj, ⊤)),
      ∀ (T : Over S) (x : T ⟶ Over.mk f),
        (relationFamily i.ker).app (op T) x =
          ((InvertibleSheaf.pullback ((Over.pullback f).map x).left).obj
            (TauCeti.tensorPow L n)).baseIdeal
              (fun a ↦ ((Over.pullback f).map x).left.pullbackSections
                (TauCeti.tensorPow L n).obj ⊤ (s a)) ∧
        ∀ (y : T ⟶ Over.mk f) (g : T.left ⟶ pullback f f),
          g ≫ pullback.fst f f = x.left → g ≫ pullback.snd f f = y.left →
          ((relationFamily i.ker).app (op T) x = (relationFamily i.ker).app (op T) y ↔
            ∀ a, g.pullbackSections (TauCeti.tensorPow L n).obj ⊤ (s a) = 0) := by
  filter_upwards [i.ker.eventually_exists_baseIdeal_eq_of_isAmple L hL] with n hn
  obtain ⟨k, s, hs⟩ := hn
  let M := TauCeti.tensorPow L n
  refine ⟨k, s, fun T x ↦ ⟨?_, ?_⟩⟩
  · rw [relationFamily_app, InvertibleSheaf.baseIdeal_pullbackSections, hs]
  intro y g hx hy
  rw [relationFamily_app_eq_iff hrel]
  have hker : i.ker ≤ g.ker ↔ ∀ a, g.pullbackSections M.obj ⊤ (s a) = 0 := by
    rw [← hs, M.baseIdeal_le_iff]
    exact forall_congr' fun a ↦ M.zeroIdealSheaf_le_ker_iff g (s a)
  rw [← hker]
  constructor
  · rintro ⟨r, h₁, h₂⟩
    have h : r ≫ i = g := pullback.hom_ext
      (by rw [Category.assoc, h₁, hx]) (by rw [Category.assoc, h₂, hy])
    exact (r.le_ker_comp i).trans (congrArg Scheme.Hom.ker h).le
  · intro h
    refine ⟨IsClosedImmersion.lift i g h, ?_, ?_⟩ <;>
      rw [← Category.assoc, IsClosedImmersion.lift_fac] <;> assumption

end CategoryTheory.IsEquivalenceRelation
