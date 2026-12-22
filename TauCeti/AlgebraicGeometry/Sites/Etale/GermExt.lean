/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Testing coverings and sections of étale sheaves at geometric points

Let `S` be a scheme. The points `AlgebraicGeometry.Scheme.pointSmallEtale x` of the small étale
site of `S` attached to geometric points `x : Spec Ω ⟶ S` form a conservative family (Mathlib's
`AlgebraicGeometry.Scheme.isConservativeFamilyOfPoints_pointSmallEtale'`). This file records two
consequences in terms of elements: a sieve on an étale `S`-scheme `U` is covering exactly when
every lift of a geometric point to `U` factors through a member of the sieve
(`AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff_forall_fiber`), and two sections of an étale
sheaf, of sets or of modules for instance, with the same germs at all geometric points are equal
(`AlgebraicGeometry.Scheme.eq_of_forall_toPresheafFiber_eq`).

## References

* The Stacks Project, Tag 03PO (stalks of étale sheaves).
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- A sieve on an étale `S`-scheme `U` is covering exactly when every lift to `U` of a geometric
point of `S` factors through a member of the sieve. -/
theorem mem_smallEtaleTopology_iff_forall_fiber {U : S.Etale} (R : Sieve U) :
    R ∈ smallEtaleTopology S U ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)
        (u : (pointSmallEtale x).fiber.obj U), ∃ (V : S.Etale) (f : V ⟶ U)
          (v : (pointSmallEtale x).fiber.obj V), R f ∧ (pointSmallEtale x).fiber.map f v = u := by
  refine ⟨fun hR Ω _ _ x u ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, f, hf, v, hv⟩ := (pointSmallEtale x).jointly_surjective R hR u
    exact ⟨V, f, v, hf, hv⟩
  · obtain ⟨ι, V, f, rfl⟩ := R.exists_eq_ofArrows
    rw [ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun u ↦ ?_
    -- A geometric point of `S` with image `U.hom u`, and a lift of it to `U` with image `u`.
    let x := S.fromSpecAlgebraicClosure (U.hom u)
    obtain ⟨u', hu'⟩ := pointSmallEtaleFiberObjToPreimage_surjective x
      (S.fromSpecAlgebraicClosure_apply (U.hom u) _) U ⟨u, rfl⟩
    obtain ⟨W, g, w, ⟨_, p, _, ⟨i⟩, rfl⟩, hw⟩ := h _ x u'
    refine Set.mem_iUnion.2 ⟨i, (pointSmallEtaleFiberObjToPreimage x
      (S.fromSpecAlgebraicClosure_apply (U.hom u) _) ((pointSmallEtale x).fiber.map p w)).val, ?_⟩
    rw [Subtype.ext_iff] at hu'
    subst hw
    exact hu'

/-- **Sections are determined by their germs.** Two sections, over an étale `S`-scheme `U`, of an
étale sheaf on `S` with values in a concrete category such as sets or modules, which have the same
germs at all lifts to `U` of geometric points of `S`, are equal. -/
theorem eq_of_forall_toPresheafFiber_eq {A : Type*} [Category* A] {FA : A → A → Type*}
    {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    [HasColimitsOfSize.{u, u} A] [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(smallEtaleTopology S).HasSheafCompose (CategoryTheory.forget A)]
    (F : Sheaf (smallEtaleTopology S) A) {U : S.Etale} {s t : ToType (F.obj.obj (op U))}
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)
      (u : (pointSmallEtale x).fiber.obj U),
        (pointSmallEtale x).toPresheafFiber U u F.obj s =
          (pointSmallEtale x).toPresheafFiber U u F.obj t) : s = t := by
  let R : Sieve U :=
    { arrows V f := F.obj.map f.op s = F.obj.map f.op t
      downward_closed := fun {V W f} hf g ↦ by simp [hf] }
  have hR : R ∈ smallEtaleTopology S U := by
    refine (mem_smallEtaleTopology_iff_forall_fiber R).2 fun Ω _ _ x u ↦ ?_
    obtain ⟨V, f, v, hv, hf⟩ := ((pointSmallEtale x).toPresheafFiber_eq_iff' (P := F.obj)
      U u s t).1 (h Ω x u)
    exact ⟨V, f, v, hf, hv⟩
  exact (((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose (smallEtaleTopology S)
    (CategoryTheory.forget A)).obj F).property).isSeparated _ hR).ext fun V f hf ↦ hf

end AlgebraicGeometry.Scheme
