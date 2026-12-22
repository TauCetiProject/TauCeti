/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# Testing coverings and sections of étale sheaves at geometric points

Let `S` be a scheme. The points `AlgebraicGeometry.Scheme.pointSmallEtale x` of the small étale
site of `S` attached to geometric points `x : Spec Ω ⟶ S` form a conservative family (Mathlib's
`AlgebraicGeometry.Scheme.isConservativeFamilyOfPoints_pointSmallEtale'`). This file records two
consequences in terms of elements: a sieve on an étale `S`-scheme `U` is covering exactly when
every lift of a geometric point to `U` factors through a member of the sieve
(`AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff_forall_fiber`, a restatement of Mathlib's
`CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.jointly_reflect_ofArrows_mem_of_small`
for arbitrary sieves and geometric points), and two sections of an étale
sheaf, of sets or of modules for instance, with the same germs at all geometric points are equal
(`AlgebraicGeometry.Scheme.eq_of_forall_toPresheafFiber_eq`). For an étale `j : X ⟶ S`, a sieve on
an étale `X`-scheme `W` covers as soon as, around every lift of a geometric point of `S` to `W`, it
contains the factorizations through a neighbourhood of étale `S`-schemes
(`AlgebraicGeometry.Scheme.mem_smallEtaleTopology_of_forall_fiber_smallEtaleMap`).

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
    rw [(isConservativeFamilyOfPoints_pointSmallEtale' S).jointly_reflect_ofArrows_mem_of_small]
    rintro ⟨_, ⟨s⟩⟩ u
    obtain ⟨W, g, w, ⟨_, p, _, ⟨i⟩, rfl⟩, rfl⟩ := h _ _ u
    exact ⟨i, (pointSmallEtale _).fiber.map p w, by simp⟩

/-- A sieve `R` on an étale `X`-scheme `W`, for étale `j : X ⟶ S`, covers if every lift to
`j.smallEtaleMap.obj W` of a geometric point of `S` lifts along a morphism `f` of étale `S`-schemes
such that every morphism `g` of étale `X`-schemes whose image under `j.smallEtaleMap` factors
through `f` lies in `R`. -/
theorem mem_smallEtaleTopology_of_forall_fiber_smallEtaleMap {X : Scheme.{u}} (j : X ⟶ S)
    [Etale j] {W : X.Etale} (R : Sieve W)
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ S)
      (w : (pointSmallEtale y).fiber.obj (j.smallEtaleMap.obj W)), ∃ (V : S.Etale)
        (f : V ⟶ j.smallEtaleMap.obj W) (v : (pointSmallEtale y).fiber.obj V),
        (pointSmallEtale y).fiber.map f v = w ∧
        ∀ (V' : X.Etale) (g : V' ⟶ W) (k : j.smallEtaleMap.obj V' ⟶ V),
          k ≫ f = j.smallEtaleMap.map g → R g) : R ∈ smallEtaleTopology X W := by
  let Q : Sieve (j.smallEtaleMap.obj W) :=
    { arrows V f := ∀ (V' : X.Etale) (g : V' ⟶ W) (k : j.smallEtaleMap.obj V' ⟶ V),
          k ≫ f = j.smallEtaleMap.map g → R g
      downward_closed := fun {V V₁ f} hf a V' g k hk ↦
        hf V' g (k ≫ a) (by rw [Category.assoc, hk]) }
  have hQ : Q ∈ smallEtaleTopology S _ := (mem_smallEtaleTopology_iff_forall_fiber Q).2
    fun Ω _ _ y w ↦ by
      obtain ⟨V, f, v, hv, hf⟩ := h Ω y w
      exact ⟨V, f, v, hf, hv⟩
  rw [mem_smallEtaleTopology_iff] at hQ ⊢
  intro q
  obtain ⟨V, f, v, hf, hv⟩ := hQ q
  have hV : V.hom = (f.left ≫ W.hom) ≫ j :=
    ((MorphismProperty.Over.w f).symm.trans (Category.assoc _ _ _).symm)
  have : Etale (f.left ≫ W.hom) := by
    have : Etale ((f.left ≫ W.hom) ≫ j) := hV ▸ V.prop
    exact MorphismProperty.of_postcomp @Etale _ j ‹_› this
  let V' : X.Etale := Etale.mk (f.left ≫ W.hom)
  let g : V' ⟶ W := MorphismProperty.Over.homMk f.left
  exact ⟨V', g, v, hf V' g (MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans hV))
    (MorphismProperty.Over.Hom.ext (Category.id_comp _)), hv⟩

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
