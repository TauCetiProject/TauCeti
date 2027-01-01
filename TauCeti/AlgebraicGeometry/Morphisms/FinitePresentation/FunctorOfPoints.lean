/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Opposites
import TauCeti.Algebra.Category.Ring.Approximation
import TauCeti.AlgebraicGeometry.Descent.Fppf.Basic
import TauCeti.CategoryTheory.Adjunction.Representable
import TauCeti.RingTheory.FinitePresentation.Retract

/-!
# Local finite presentation from the functor of points

A morphism `f : X ⟶ S` is locally of finite presentation if and only if every morphism over `S`
from a cofiltered limit `lim Tᵢ` of affine schemes over `S` to `X` factors through some `Tᵢ`
(`AlgebraicGeometry.locallyOfFinitePresentation_iff_exists_π_app_comp_eq`). Mathlib has the
forward implication, `AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`.

For the converse, let `Spec A ⊆ X` lie over an affine open `Spec R ⊆ S`. The `R`-algebra `A` is a
filtered colimit of finitely presented `R`-algebras `Aᵢ`, so the inclusion `Spec A ⟶ X` factors
through some `Spec Aᵢ ⟶ X`. After enlarging `i` this morphism lands in `Spec A`, and then `A` is a
retract of `Aᵢ` as an `R`-algebra.

In terms of a functor `F` represented by a scheme `P` over `S`, the condition is that every section
of `F` over `lim Tᵢ` comes from some `Tᵢ`
(`AlgebraicGeometry.locallyOfFinitePresentation_of_representableBy`). This proves local finite
presentation of a moduli scheme from its moduli functor. Since local finite presentation descends
along fppf coverings, it is enough to test limits whose limit point lies over a flat surjection
`X ⟶ S` locally of finite presentation
(`AlgebraicGeometry.locallyOfFinitePresentation_of_representableBy_of_flat_of_surjective`).

## References

* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
-/

public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe w u

variable {X S : Scheme.{u}}

/-- The ring-theoretic part of the converse: if the inclusion of an affine open `V` of `X` factors
through a finitely presented stage mapping into `V`, then `Γ(X, V)` is finitely presented. -/
private theorem finitePresentation_of_specMap_comp_eq {R A B : CommRingCat.{u}} {φ : R ⟶ A}
    {p : R ⟶ B} (s : B ⟶ A) (hp : p.hom.FinitePresentation)
    {j : Spec A ⟶ X} [Mono j] {q : X ⟶ S} {i : Spec R ⟶ S} [Mono i]
    (hj : j ≫ q = Spec.map φ ≫ i) (g : Spec B ⟶ Spec A) (hg : g ≫ j ≫ q = Spec.map p ≫ i)
    (hsg : Spec.map s ≫ g ≫ j = j) : φ.hom.FinitePresentation := by
  obtain ⟨g, rfl⟩ := Spec.map_surjective g
  have hgs : g ≫ s = 𝟙 A := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_id, ← cancel_mono j, Category.assoc, hsg, Category.id_comp])
  have hpg : φ ≫ g = p := Spec.map_injective (by
    rw [Spec.map_comp, ← cancel_mono i, Category.assoc, ← hj, hg])
  exact hp.of_retract g.hom s.hom (by rw [← CommRingCat.hom_comp, hpg])
    (by rw [← CommRingCat.hom_comp, hgs, CommRingCat.hom_id])

/-- A morphism `f : X ⟶ S` is locally of finite presentation if every morphism over `S` from a
cofiltered limit of affine schemes over `S` to `X` factors through a member of the diagram. -/
theorem locallyOfFinitePresentation_of_exists_π_app_comp_eq (f : X ⟶ S)
    (h : ∀ (I : Type u) [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S) (c : Cone D),
      IsLimit c → (∀ i, IsAffine (D.obj i).left) → ∀ a : c.pt ⟶ Over.mk f,
        ∃ (i : I) (b : D.obj i ⟶ Over.mk f), c.π.app i ≫ b = a) :
    LocallyOfFinitePresentation f where
  finitePresentation_appLE {U} hU {V} hV e := by
    obtain ⟨I, _, _, D, p, s, hs, hp⟩ := CommRingCat.ind_finitePresentation (f.appLE U V e)
    have : Nonempty Iᵒᵖ := IsFiltered.nonempty.map op
    -- The cofiltered limit `Spec Γ(X, V) = lim Spec Dᵢ` over `S`.
    let c : Cone (D.op ⋙ Scheme.Spec) := Scheme.Spec.mapCone (Cocone.mk _ s).op
    have hc : IsLimit c := isLimitOfPreserves Scheme.Spec hs.op
    let t : D.op ⋙ Scheme.Spec ⟶ (Functor.const Iᵒᵖ).obj S :=
      (Scheme.Spec.mapCocone (Cone.mk _ p).op).ι ≫ (Functor.const Iᵒᵖ).map hU.fromSpec
    -- By definition `c.π.app i` and `t.app i` are `Spec.map (s.app i.unop)` and
    -- `Spec.map (p.app i.unop) ≫ hU.fromSpec`.
    have fac (i : Iᵒᵖ) : c.π.app i ≫ t.app i = Spec.map (f.appLE U V e) ≫ hU.fromSpec :=
      (Spec.map_comp_assoc _ _ _).symm.trans
        (congrArg (Spec.map · ≫ hU.fromSpec) (hp i.unop).2)
    obtain ⟨i, b, hb⟩ := h Iᵒᵖ (Over.lift (D.op ⋙ Scheme.Spec) t) (Over.liftCone _ t c _ fac)
      (Over.isLimitLiftCone _ t c _ fac hc) (fun i ↦ inferInstanceAs (IsAffine (Spec _)))
      (Over.homMk hV.fromSpec (hU.SpecMap_appLE_fromSpec f hV e).symm)
    have hb : c.π.app i ≫ b.left = hV.fromSpec := congrArg CommaMorphism.left hb
    have hbf : b.left ≫ f = Spec.map (p.app i.unop) ≫ hU.fromSpec := Over.w b
    -- Enlarge the stage until it maps into `V`.
    have (i : Iᵒᵖ) : CompactSpace ((D.op ⋙ Scheme.Spec).obj i) :=
      inferInstanceAs (CompactSpace (Spec _))
    have {i j : Iᵒᵖ} (a : i ⟶ j) : IsAffineHom ((D.op ⋙ Scheme.Spec).map a) :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    obtain ⟨j, a, ha⟩ := exists_map_eq_top (D.op ⋙ Scheme.Spec) c hc (i := i) (b.left ⁻¹ᵁ V) (by
      rw [← Scheme.Hom.comp_preimage, hb]
      exact hV.fromSpec_preimage_self)
    let b' : Spec (D.obj j.unop) ⟶ X := Spec.map (D.map a.unop) ≫ b.left
    have hb' : Set.range b' ⊆ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]
      rintro _ ⟨x, rfl⟩
      exact ha.ge (Set.mem_univ x)
    refine finitePresentation_of_specMap_comp_eq (s.app j.unop) (hp j.unop).1
      (hU.SpecMap_appLE_fromSpec f hV e).symm (IsOpenImmersion.lift hV.fromSpec b' hb') ?_ ?_
    · rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, hbf]
      exact t.naturality a |>.trans (Category.comp_id _)
    · rw [IsOpenImmersion.lift_fac, ← hb]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.left) (c.w a))

/-- **Local finite presentation is a property of the functor of points.** A morphism `f : X ⟶ S`
is locally of finite presentation if and only if every morphism over `S` from a cofiltered limit
of affine schemes over `S` to `X` factors through a member of the diagram. -/
theorem locallyOfFinitePresentation_iff_exists_π_app_comp_eq (f : X ⟶ S) :
    LocallyOfFinitePresentation f ↔
      ∀ (I : Type u) [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S) (c : Cone D),
        IsLimit c → (∀ i, IsAffine (D.obj i).left) → ∀ a : c.pt ⟶ Over.mk f,
          ∃ (i : I) (b : D.obj i ⟶ Over.mk f), c.π.app i ≫ b = a := by
  refine ⟨fun _ I _ _ D c hc hD a ↦ ?_, locallyOfFinitePresentation_of_exists_π_app_comp_eq f⟩
  have : IsConnected I := IsCofiltered.isConnected I
  have (i : I) : IsAffine ((D ⋙ Over.forget S).obj i) := hD i
  have {i j : I} (g : i ⟶ j) : IsAffineHom ((D ⋙ Over.forget S).map g) := inferInstance
  obtain ⟨i, b, hb, hbf⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (D ⋙ Over.forget S) { app i := (D.obj i).hom } f ((Over.forget S).mapCone c)
    (isLimitOfPreserves (Over.forget S) hc) a.left (by
      ext i
      exact (Over.w (c.π.app i)).trans (Over.w a).symm)
  exact ⟨i, Over.homMk b hbf, Over.OverMorphism.ext hb⟩

/-- A scheme `P` over `S` representing a functor `F` is locally of finite presentation if every
section of `F` over a cofiltered limit of affine schemes over `S` comes from a member of the
diagram. -/
theorem locallyOfFinitePresentation_of_representableBy {F : (Over S)ᵒᵖ ⥤ Type w} {P : Over S}
    (r : F.RepresentableBy P)
    (h : ∀ (I : Type u) [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S) (c : Cone D),
      IsLimit c → (∀ i, IsAffine (D.obj i).left) → ∀ x : F.obj (op c.pt),
        ∃ (i : I) (y : F.obj (op (D.obj i))), F.map (c.π.app i).op y = x) :
    LocallyOfFinitePresentation P.hom :=
  locallyOfFinitePresentation_of_exists_π_app_comp_eq P.hom fun I _ _ D c hc hD a ↦ by
    obtain ⟨i, y, hy⟩ := h I D c hc hD (r.homEquiv a)
    refine ⟨i, r.homEquiv.symm y, r.homEquiv.injective ?_⟩
    rw [r.homEquiv_comp, Equiv.apply_symm_apply, hy]

/-- A scheme representing a functor `F` over `S` is locally of finite presentation if, for every
cofiltered limit `c.pt = lim Tᵢ` of affine schemes over `S` whose limit point factors through the
flat surjection `f : X ⟶ S` locally of finite presentation, every section of `F` over `c.pt` comes
from some `Tᵢ`. -/
theorem locallyOfFinitePresentation_of_representableBy_of_flat_of_surjective (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] [Surjective f] {F : (Over S)ᵒᵖ ⥤ Type w} {P : Over S}
    (r : F.RepresentableBy P)
    (h : ∀ (I : Type u) [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S) (c : Cone D),
      IsLimit c → (∀ i, IsAffine (D.obj i).left) →
        (∃ g : c.pt.left ⟶ X, g ≫ f = c.pt.hom) → ∀ x : F.obj (op c.pt),
          ∃ (i : I) (y : F.obj (op (D.obj i))), F.map (c.π.app i).op y = x) :
    LocallyOfFinitePresentation P.hom := by
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @LocallyOfFinitePresentation) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := P.hom) (g := f) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ?_
  refine locallyOfFinitePresentation_of_representableBy
    ((Over.mapPullbackAdj f).representableByComp r) fun I _ _ D c hc hD x ↦ ?_
  have : IsConnected I := IsCofiltered.isConnected I
  have hc' : IsLimit ((Over.map f).mapCone c) :=
    isLimitOfReflects (Over.forget S) (isLimitOfPreserves (Over.forget X) hc)
  exact h I (D ⋙ Over.map f) _ hc' hD ⟨c.pt.hom, (Over.map_obj_hom ..).symm⟩ x

end AlgebraicGeometry
