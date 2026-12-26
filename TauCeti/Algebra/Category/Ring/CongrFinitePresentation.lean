/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.RingTheory.FinitePresentation.Congruence

import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Category.Ring.Colimits
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Finitely presentable algebras over commutative semirings

For a commutative semiring `R`, the finitely presentable objects of the category of commutative
`R`-algebras are the quotients of polynomial algebras in finitely many variables by finitely
generated congruences: `Algebra.congrFinitePresentation_iff_isFinitelyPresentable`.

That such algebras are finitely presentable is Mathlib's
`CommRingCat.isFinitelyPresentable_under`, whose proof is followed here with congruences in place
of ideals. Conversely, every algebra `A` is the filtered colimit of its finitely generated
subalgebras, and every quotient `P ⧸ c` is the filtered colimit of the quotients of `P` by the
finitely generated congruences below `c`. If `A` is finitely presentable, then its identity factors
through a stage of each colimit, so `A` is of finite type and a retract of a congruence-finitely
presented algebra.

## Main results

* `CommSemiRingCat.preservesColimit_coyoneda_of_congrFinitePresentation`: maps out of a
  congruence-finitely presented algebra commute with filtered colimits.
* `Algebra.congrFinitePresentation_iff_isFinitelyPresentable`,
  `CommSemiRingCat.congrFinitePresentation_iff_isFinitelyPresentable`: the comparison, for
  algebras and for morphisms of `CommSemiRingCat`.

## References

* B. Toën, M. Vaquié, *Au-dessous de Spec ℤ*, J. K-Theory 3 (2009), Definition 2.9.
-/

public section

open CategoryTheory Limits

universe vJ uJ u

namespace CommSemiRingCat

section FilteredColimit

variable {J : Type uJ} [Category.{vJ} J] [IsFiltered J] {R S : CommSemiRingCat.{u}}
  {F : J ⥤ CommSemiRingCat.{u}} [PreservesColimit F (forget CommSemiRingCat)]
  {c : Cocone F} (hc : IsColimit c)

include hc

/-- Two maps from an `R`-algebra of finite type to stages of a filtered diagram of `R`-algebras
that agree in the colimit agree at a later stage. -/
theorem exists_comp_map_eq_of_isColimit (α : (Functor.const J).obj R ⟶ F) {f : R ⟶ S}
    (hf : @Algebra.FiniteType R S _ _ f.hom.toAlgebra) {i j : J} {a : S ⟶ F.obj i}
    {b : S ⟶ F.obj j} (ha : f ≫ a = α.app i) (hb : f ≫ b = α.app j)
    (hab : a ≫ c.ι.app i = b ≫ c.ι.app j) :
    ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), a ≫ F.map u = b ≫ F.map v := by
  let := f.hom.toAlgebra
  obtain ⟨t, ht⟩ := hf
  let m := IsFiltered.max i j
  let a' : S ⟶ F.obj m := a ≫ F.map (IsFiltered.leftToMax i j)
  let b' : S ⟶ F.obj m := b ≫ F.map (IsFiltered.rightToMax i j)
  have hab' : a' ≫ c.ι.app m = b' ≫ c.ι.app m := by simpa [a', b'] using hab
  have ha' : f ≫ a' = α.app m := by simp [a', reassoc_of% ha, ← α.naturality]
  have hb' : f ≫ b' = α.app m := by simp [b', reassoc_of% hb, ← α.naturality]
  obtain ⟨k, g, hg⟩ := Concrete.isColimit_exists_of_rep_eq_fin F hc
    (x := fun s : t ↦ a' s) (y := fun s ↦ b' s) fun s ↦ ConcreteCategory.congr_hom hab' s
  suffices a' ≫ F.map g = b' ≫ F.map g from
    ⟨k, IsFiltered.leftToMax i j ≫ g, IsFiltered.rightToMax i j ≫ g, by simpa [a', b'] using this⟩
  -- Both composites are maps of `R`-algebras, so it suffices to compare them on generators.
  let : Algebra R (F.obj k) := (α.app m ≫ F.map g).hom.toAlgebra
  let φ : S →ₐ[R] F.obj k :=
    { (a' ≫ F.map g).hom with commutes' := ConcreteCategory.congr_hom ((reassoc_of% ha') _) }
  let ψ : S →ₐ[R] F.obj k :=
    { (b' ≫ F.map g).hom with commutes' := ConcreteCategory.congr_hom ((reassoc_of% hb') _) }
  have h : φ = ψ := AlgHom.ext_of_adjoin_eq_top ht fun s hs ↦ hg ⟨s, hs⟩
  exact hom_ext congr(($h).toRingHom)

/-- A map from a congruence-finitely presented `R`-algebra to a filtered colimit of `R`-algebras
factors through a stage. -/
theorem exists_eq_comp_ι_app_of_isColimit (α : (Functor.const J).obj R ⟶ F) {f : R ⟶ S}
    (hf : f.hom.CongrFinitePresentation) (g : S ⟶ c.pt)
    (hg : ∀ i, f ≫ g = α.app i ≫ c.ι.app i) :
    ∃ (i : J) (g' : S ⟶ F.obj i), f ≫ g' = α.app i ∧ g = g' ≫ c.ι.app i := by
  let := f.hom.toAlgebra
  let (i : J) : Algebra R (F.obj i) := (α.app i).hom.toAlgebra
  obtain ⟨n, π, hπ, hker⟩ := hf.toAlgebra
  obtain ⟨s, hs⟩ := RingCon.fg_def.mp hker
  -- Lift the images of the generators to a stage `i`.
  obtain ⟨i, x, hx⟩ := Concrete.isColimit_exists_rep_fin F hc fun a ↦ g (π (.X a))
  let φ : MvPolynomial (Fin n) R →ₐ[R] F.obj i := MvPolynomial.aeval x
  have hφ : (c.ι.app i).hom.comp φ.toRingHom = g.hom.comp π.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun a ↦ ?_
    · -- The algebra structures on `S` and `F.obj i` are defined by `f` and `α.app i`.
      have h : f.hom r = algebraMap R S r := rfl
      have h' : (α.app i).hom r = algebraMap R (F.obj i) r := rfl
      simpa [φ, ← h, ← h'] using (ConcreteCategory.congr_hom (hg i) r).symm
    · simpa [φ] using hx a
  -- The finitely many relations hold at a later stage `j`.
  obtain ⟨j, l, hl⟩ := Concrete.isColimit_exists_of_rep_eq_fin F hc
    (x := fun p : s ↦ φ p.val.1) (y := fun p ↦ φ p.val.2) fun p ↦ by
    have h : π p.val.1 = π p.val.2 := hs.le (RingCon.le_ringConGen _ _ p.property)
    exact (RingHom.congr_fun hφ _).trans ((congrArg g h).trans (RingHom.congr_fun hφ _).symm)
  let ψ : MvPolynomial (Fin n) R →ₐ[R] F.obj j :=
    { (F.map l).hom.comp φ.toRingHom with
      commutes' r := (congrArg (F.map l) (φ.commutes r)).trans
        (ConcreteCategory.congr_hom (α.naturality l) r).symm }
  have hψ : RingCon.ker π.toRingHom ≤ RingCon.ker ψ.toRingHom :=
    hs.symm.le.trans (RingCon.ringConGen_le.mpr fun a b h ↦ hl ⟨(a, b), h⟩)
  let k := π.descend hπ ψ fun _ _ h ↦ hψ h
  refine ⟨j, ofHom k.toRingHom, hom_ext k.comp_algebraMap, Eq.symm <| hom_ext <|
    (RingHom.cancel_right hπ).mp ?_⟩
  refine Eq.trans (RingHom.ext fun p ↦ ?_) hφ
  exact (congrArg (c.ι.app j) (π.descend_apply hπ ψ _ p)).trans
    (ConcreteCategory.congr_hom (c.w l) (φ p))

end FilteredColimit

variable {R : CommSemiRingCat.{u}}

/-- Maps out of a congruence-finitely presented `R`-algebra commute with filtered colimits of
`R`-algebras. -/
theorem preservesColimit_coyoneda_of_congrFinitePresentation {J : Type uJ} [Category.{vJ} J]
    [IsFiltered J] {S : Under R} (hS : S.hom.hom.CongrFinitePresentation) (F : J ⥤ Under R)
    [PreservesColimit (F ⋙ Under.forget R) (forget CommSemiRingCat)] :
    PreservesColimit F (coyoneda.obj (.op S)) := by
  refine ⟨fun {c} hc ↦ ⟨Types.FilteredColimit.isColimitOf _ _ (fun f ↦ ?_) fun i j f₁ f₂ e ↦ ?_⟩⟩
  · obtain ⟨i, g, h₁, h₂⟩ := exists_eq_comp_ι_app_of_isColimit
      (isColimitOfPreserves (Under.forget R) hc) { app i := (F.obj i).hom } hS f.right (by simp)
    exact ⟨i, Under.homMk g h₁, Under.UnderMorphism.ext h₂⟩
  · obtain ⟨k, u, v, h⟩ := exists_comp_map_eq_of_isColimit
      (isColimitOfPreserves (Under.forget R) hc) { app i := (F.obj i).hom }
      hS.finiteType (Under.w f₁) (Under.w f₂) congr($(e).right)
    exact ⟨k, u, v, Under.UnderMorphism.ext h⟩

/-- A congruence-finitely presented `R`-algebra is a finitely presentable object of `Under R`. -/
theorem isFinitelyPresentable_under_of_congrFinitePresentation {S : Under R}
    (hS : S.hom.hom.CongrFinitePresentation) : IsFinitelyPresentable.{u} S :=
  isFinitelyPresentable_iff_preservesFilteredColimits.mpr
    ⟨fun _ _ _ ↦ ⟨fun {F} ↦ preservesColimit_coyoneda_of_congrFinitePresentation hS F⟩⟩

end CommSemiRingCat

namespace Algebra

variable {R A : Type u} [CommSemiring R] [CommSemiring A] [Algebra R A]

open CommSemiRingCat in
/-- An algebra that is finitely presentable in the category of commutative `R`-algebras is of
finite type. -/
theorem FiniteType.of_isFinitelyPresentable
    [IsFinitelyPresentable.{u} (Under.mk (ofHom (algebraMap R A)))] : FiniteType R A := by
  let F : Finset A ⥤ CommSemiRingCat.{u} :=
    { obj s := of (adjoin R (s : Set A))
      map h := ofHom (Subalgebra.inclusion (adjoin_mono (Finset.coe_subset.mpr h.le))).toRingHom }
  let c : Cocone F := { pt := of A, ι := { app s := ofHom (adjoin R (s : Set A)).val.toRingHom } }
  have : ReflectsColimit F (forget CommSemiRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms ..
  have hc : IsColimit c := isColimitOfReflects (forget _) <|
    Types.FilteredColimit.isColimitOf' _ ((forget CommSemiRingCat).mapCocone c)
      (fun (x : A) ↦
        ⟨{x}, (⟨x, subset_adjoin (by simp)⟩ : adjoin R (({x} : Finset A) : Set A)), rfl⟩)
      fun s x y h ↦ ⟨s, 𝟙 s, congrArg (F.map (𝟙 s)) (Subtype.ext h)⟩
  obtain ⟨s, q, -, hq⟩ := IsFinitelyPresentable.exists_hom_of_isColimit_under hc
    (ofHom (algebraMap R A)) { app s := ofHom (algebraMap R (adjoin R (s : Set A))) } (𝟙 _)
    fun _ ↦ rfl
  refine ⟨s, eq_top_iff.mpr fun x ↦ ?_⟩
  have h : ((q x : adjoin R (s : Set A)) : A) = x := (ConcreteCategory.congr_hom hq x :)
  exact h ▸ (q x : adjoin R (s : Set A)).property

open CommSemiRingCat in
/-- If `f : P → A` is surjective and `A` is finitely presentable in the category of commutative
`R`-algebras, then `f` has a section up to a finitely generated congruence contained in its kernel
congruence. -/
private theorem exists_fg_le_ker_section
    [IsFinitelyPresentable.{u} (Under.mk (ofHom (algebraMap R A)))] {P : Type u} [CommSemiring P]
    [Algebra R P] {f : P →ₐ[R] A} (hf : Function.Surjective f) :
    ∃ (d : RingCon P) (_ : d.FG) (h : d ≤ RingCon.ker f.toRingHom) (i : A →ₐ[R] d.Quotient),
      (d.liftₐ f h).comp i = .id R A := by
  -- `A` is the filtered colimit of the quotients of `P` by such congruences.
  let J := {d : RingCon P // d.FG ∧ d ≤ RingCon.ker f.toRingHom}
  let : SemilatticeSup J := Subtype.semilatticeSup fun _ _ h h' ↦ ⟨h.1.sup h'.1, sup_le h.2 h'.2⟩
  have : Nonempty J := ⟨⟨⊥, RingCon.fg_bot, bot_le⟩⟩
  let F : J ⥤ CommSemiRingCat.{u} :=
    { obj d := of d.val.Quotient
      map h := ofHom (RingCon.factorₐ R h.le).toRingHom
      map_id _ := hom_ext (RingCon.Quotient.hom_ext rfl)
      map_comp _ _ := hom_ext (RingCon.Quotient.hom_ext rfl) }
  let c : Cocone F :=
    { pt := of A
      ι :=
        { app d := ofHom (d.val.liftₐ f d.property.2).toRingHom
          naturality _ _ _ := hom_ext (RingCon.Quotient.hom_ext rfl) } }
  have : ReflectsColimit F (forget CommSemiRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms ..
  have hc : IsColimit c := by
    refine isColimitOfReflects (forget _) <| Types.FilteredColimit.isColimitOf' _
      ((forget CommSemiRingCat).mapCocone c) (fun (x : A) ↦ ?_)
      fun d (x y : d.val.Quotient) h ↦ ?_
    · obtain ⟨p, rfl⟩ := hf x
      exact ⟨Classical.arbitrary J, (p : (Classical.arbitrary J).val.Quotient), rfl⟩
    · obtain ⟨x, rfl⟩ := d.val.mk'_surjective x
      obtain ⟨y, rfl⟩ := d.val.mk'_surjective y
      -- Two elements with the same image are identified by adding one pair to the relations.
      let e : J := ⟨ringConGen fun a b ↦ a = x ∧ b = y, RingCon.fg_ringConGen_pair x y,
        RingCon.ringConGen_le.mpr <| by rintro _ _ ⟨rfl, rfl⟩; exact h⟩
      exact ⟨d ⊔ e, homOfLE le_sup_left, (d ⊔ e).val.eq.mpr
        ((le_sup_right : e ≤ d ⊔ e) (RingCon.le_ringConGen _ _ ⟨rfl, rfl⟩))⟩
  obtain ⟨d, q, hq, hq'⟩ := IsFinitelyPresentable.exists_hom_of_isColimit_under hc
    (ofHom (algebraMap R A)) { app d := ofHom (algebraMap R d.val.Quotient) } (𝟙 _)
    fun d ↦ hom_ext (d.val.liftₐ f d.property.2).comp_algebraMap
  exact ⟨d.val, d.property.1, d.property.2,
    { q.hom with commutes' := ConcreteCategory.congr_hom hq },
    AlgHom.ext (ConcreteCategory.congr_hom hq')⟩

/-- An algebra over a commutative semiring is congruence-finitely presented exactly when it is a
finitely presentable object of the category of commutative `R`-algebras. -/
theorem congrFinitePresentation_iff_isFinitelyPresentable :
    CongrFinitePresentation R A ↔
      IsFinitelyPresentable.{u} (Under.mk (CommSemiRingCat.ofHom (algebraMap R A))) := by
  refine ⟨fun h ↦ CommSemiRingCat.isFinitelyPresentable_under_of_congrFinitePresentation
    (S := Under.mk (CommSemiRingCat.ofHom (algebraMap R A)))
    (RingHom.congrFinitePresentation_algebraMap (A := R) (B := A) |>.mpr h), fun _ ↦ ?_⟩
  obtain ⟨n, f, hf⟩ := FiniteType.iff_quotient_mvPolynomial''.mp
    (FiniteType.of_isFinitelyPresentable (R := R) (A := A))
  obtain ⟨d, hd, h, i, hi⟩ := exists_fg_le_ker_section hf
  have := CongrFinitePresentation.quotient (R := R) hd
  exact .of_retract i _ hi

end Algebra

/-- A morphism of commutative semirings is congruence-finitely presented exactly when it is a
finitely presentable morphism of `CommSemiRingCat`. -/
theorem CommSemiRingCat.congrFinitePresentation_iff_isFinitelyPresentable
    {R S : CommSemiRingCat.{u}} (f : R ⟶ S) :
    f.hom.CongrFinitePresentation ↔ MorphismProperty.isFinitelyPresentable.{u} _ f :=
  letI := f.hom.toAlgebra
  RingHom.congrFinitePresentation_def.trans
    (Algebra.congrFinitePresentation_iff_isFinitelyPresentable (R := R) (A := S))
