/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Finite
public import TauCeti.AlgebraicGeometry.RationalPoint.Over

/-!
# Finite fibres of rational points

Over an algebraically closed field, the rational lifts through a quasi-compact, locally
quasi-finite morphism form a finite type. They inject into the points of the rational fibre.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Over.Hom

universe u

variable {k : Type u} [Field k]

local notation "pt" => IsLocalRing.closedPoint k

variable [IsAlgClosed k]

/-- A quasi-compact, locally quasi-finite morphism has finitely many rational lifts of a fixed
rational point over an algebraically closed field. -/
instance finite_rationalFiber {C T : Over (Spec (.of k))}
    (p : C ⟶ T) [LocallyQuasiFinite p.left] [QuasiCompact p.left]
    (q : 𝟙_ (Over (Spec (.of k))) ⟶ T) :
    Finite {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q} := by
  let P : Over (Spec (.of k)) := Over.mk (pullback.snd p.left q.left)
  -- The slice unit is the identity of `Spec k`, whose carrier is `PrimeSpectrum k`.
  have : Subsingleton ↥(𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have := p.left.isFinite_pullback_snd_of_field q.left
  have : LocallyOfFiniteType P.hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.snd p.left q.left))
  let liftPoint (c : {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q}) :
      𝟙_ (Over (Spec (.of k))) ⟶ P :=
    Over.homMk (pullback.lift c.val.left (𝟙 _) (by
      simpa only [Over.comp_left, Category.id_comp] using congrArg CommaMorphism.left c.property))
      (pullback.lift_snd _ _ _)
  let V := (pullback.snd p.left q.left) ⁻¹' ({pt} : Set (Spec (.of k)))
  let : Finite V := ((pullback.snd p.left q.left).finite_preimage_singleton pt).to_subtype
  let eval (c : {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q}) : V :=
    ⟨(liftPoint c).left pt, by
      apply Set.mem_preimage.mpr
      exact Set.mem_singleton_of_eq (Subsingleton.elim _ _)⟩
  refine Finite.of_injective eval fun a b h ↦ Subtype.ext (Over.OverMorphism.ext ?_)
  have heq : liftPoint a = liftPoint b :=
    TauCeti.RationalPoint.point_ext (congrArg Subtype.val h)
  simpa only [liftPoint, Over.homMk_left, pullback.lift_fst] using
    congrArg (fun s : 𝟙_ (Over (Spec (.of k))) ⟶ P ↦ s.left ≫ pullback.fst p.left q.left) heq

end CategoryTheory.Over.Hom
