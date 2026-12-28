/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.RelativeDivisor
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fibre
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonvanishing
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Invertible
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.LineQuotient

/-!
# Complete linear systems and Abel fibres

A relative effective Cartier divisor in the relative Abel class of an invertible sheaf
comes from a line in the pulled-back bundle of sections if the sections comparison is a
split epimorphism and the residue-field fibres are nonempty. Its dual quotient classifies the
divisor.
Conversely, a relative effective Cartier divisor cut out by pullback of the universal
evaluation along a map of families over a test parameter represents the given bundle
class on that test scheme. This applies in particular to the universal degree divisor
for curves.

## References

* S. L. Kleiman, *The Picard scheme*, Theorem 3.13 and Exercise 3.14.
* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA).
* [Jacobian Challenge, evaluation divisor in a rank-one chart][ChartRepresentability].

[ChartRepresentability]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ChartRepresentability.lean
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

universe u

section

open FiniteLocallyFreeSheaf

variable {S X : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
variable (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj)
variable (T : Over S)

local notation "q" => pullback.fst T.hom f
local notation "p" => pullback.snd T.hom f
local notation "B" => Functor.obj (InvertibleSheaf.pullback p) L
local notation "F" => Functor.obj (FiniteLocallyFreeSheaf.pullback T.hom) E
local notation "w" => IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback T.hom f))
local notation "C" => NatTrans.app (pushforwardBaseChange w) L.obj

/-- If the sections comparison on `T` is a split epimorphism and every residue-field fibre of the
test family is nonempty, a relative effective Cartier divisor in the Abel class of `L`
comes from a line in the pulled-back sections bundle. The line is nonzero on every
residue-field fibre. -/
theorem exists_line_of_abelMap_app_eq_mk [hC : IsSplitEpi C]
    (hnonempty : ∀ t : T.left, Nonempty ((q).fiber t))
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T))
    (hD : (abelMap f).app (op T) (ULift.up D) =
      (QuotientGroup.mk (LineBundleClass.mk B) : (relativePicardPresheaf f).obj (op T))) :
    ∃ (N : InvertibleSheaf T.left) (a : N.obj ⟶ (F).obj)
      (ψ : (Scheme.Modules.pullback q).obj N.obj ⟶ (B).obj),
      ((pullbackPushforwardAdjunction q).homEquiv _ _ ψ) =
        a ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj T.hom E) ≫
          (Scheme.Modules.pullback T.hom).map e.hom ≫ C ∧
      (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback q).obj N) B ψ).imageIdealSheaf =
        D.val ∧ (∀ t : T.left,
          (Scheme.Modules.pullback (T.left.fromSpecResidueField t)).map a ≠ 0) := by
  obtain ⟨N, ψ', hψ⟩ := (abelMap_app_eq_mk_iff_exists_imageIdealSheaf_twistedToUnit_eq B D).mp hD
  -- The line-bundle pullback has the same underlying module as the module-sheaf pullback.
  let ψ : (Scheme.Modules.pullback q).obj N.obj ⟶ (B).obj := ψ'
  let u : (F).obj ≅ (Scheme.Modules.pullback T.hom).obj ((pushforward f).obj L.obj) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj T.hom E) ≪≫
      (Scheme.Modules.pullback T.hom).mapIso e
  let c : _ ⟶ (pushforward q).obj (B).obj := C
  let s : (pushforward q).obj (B).obj ⟶ _ := @section_ _ _ _ _ C hC
  have hs : s ≫ c = 𝟙 _ := @IsSplitEpi.id _ _ _ _ C hC
  let a := (pullbackPushforwardAdjunction q).homEquiv _ _ ψ ≫ s ≫ u.inv
  have ha : (pullbackPushforwardAdjunction q).homEquiv _ _ ψ = a ≫ u.hom ≫ c := by
    simp only [a, Category.assoc, Iso.inv_hom_id_assoc, hs, Category.comp_id]
  refine ⟨N, a, ψ, ?_, hψ, ?_⟩
  · change _ = a ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj T.hom E) ≫
      (Scheme.Modules.pullback T.hom).map e.hom ≫ c
    simpa only [u, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc] using ha
  have hI : (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback q).obj N) B ψ
      ).imageIdealSheaf.IsRelativeEffectiveCartier q :=
    hψ ▸ ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property)
  intro t ht
  have := hnonempty t
  apply N.pullback_map_homEquiv_ne_zero_of_isRelativeEffectiveCartier q B ψ hI t
  rw [ha, Functor.map_comp, ht, zero_comp]

end

end TauCeti.AlgebraicGeometry

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

universe u
section

open FiniteLocallyFreeSheaf ProjectiveBundles

variable {S X : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
variable (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj)
variable (T : Over S)

local notation "π" => projectiveBundle.projection S (ObjectProperty.FullSubcategory.obj (dual E))
local notation "q" => pullback.fst T.hom f
local notation "p" => pullback.snd T.hom f
local notation "q₀" => pullback.snd f π
local notation "p₀" => pullback.fst f π
local notation "𝒯" =>
  projectiveBundle.twistingSheaf S (ObjectProperty.FullSubcategory.obj (dual E)) 1
local notation "B" => Functor.obj (InvertibleSheaf.pullback p) L
local notation "BC" => NatTrans.app (pushforwardBaseChange
  (IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback T.hom f)))) L.obj

/-- A relative effective Cartier divisor representing the class of the given bundle is the
pullback of the tautological zero ideal when the sections comparison is a split epimorphism on
the test scheme and its family has nonempty residue-field fibres. -/
theorem exists_comap_completeLinearSystemZeroIdealSheaf_eq_of_abelMap_app_eq_mk [IsSplitEpi BC]
    (hnonempty : ∀ t : T.left, Nonempty ((q).fiber t))
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T))
    (hD : (abelMap f).app (op T) (ULift.up D) =
      (QuotientGroup.mk (LineBundleClass.mk B) : (relativePicardPresheaf f).obj (op T))) :
    ∃ (g : T.left ⟶ projectiveBundle S (dual E).obj)
      (i : Limits.pullback T.hom f ⟶ Limits.pullback f π),
      g ≫ π = T.hom ∧ i ≫ q₀ = q ≫ g ∧ i ≫ p₀ = p ∧
        (completeLinearSystemZeroIdealSheaf E f L e).comap i = D.val := by
  obtain ⟨N, a, ψ, hψ, hI, hn⟩ := exists_line_of_abelMap_app_eq_mk E f L e T hnonempty D hD
  let l := a ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj T.hom E)
  have hl : ∀ t : T.left, (Scheme.Modules.pullback (T.left.fromSpecResidueField t)).map l ≠ 0 := by
    intro t hz
    apply hn t
    dsimp only [l] at hz
    rwa [Functor.map_comp, comp_eq_zero_iff_of_mono] at hz
  obtain ⟨r, hr, h, hquot⟩ :=
    exists_epi_pullback_dual_of_forall_pullback_map_fromSpecResidueField_ne_zero E T.hom N l hl
  let g := projectiveBundle.classifyingMap T.hom ((toQuasicoherent S).obj (dual E)) N.dual r
  have hg : g ≫ π = T.hom := projectiveBundle.classifyingMap_projection T.hom _ _ r
  let i : Limits.pullback T.hom f ⟶ Limits.pullback f π := pullback.lift p (q ≫ g) (by
    rw [Category.assoc, hg, pullback.condition])
  have hi : i ≫ p₀ = p := pullback.lift_fst _ _ _
  have hw : CommSq i q q₀ g := ⟨pullback.lift_snd _ _ _⟩
  let t := projectiveBundle.classifyingMapDualTwistIso (dual E) T.hom N.dual r
  let Q := Scheme.Modules.pullback q
  let J := Scheme.Modules.pullback i
  let A₀ := (InvertibleSheaf.pullback q₀).obj (InvertibleSheaf.dual 𝒯)
  let B₀ := (InvertibleSheaf.pullback p₀).obj L
  let A' := (InvertibleSheaf.pullback i).obj A₀
  let B' := (InvertibleSheaf.pullback i).obj B₀
  let s : Q.obj N.obj ≅ A'.obj := Q.mapIso (h ≪≫ t.symm) ≪≫
    (Scheme.Modules.pullbackCompIsoOfCommSq hw.flip).app (InvertibleSheaf.dual 𝒯).obj
  let v : B'.obj ≅ (B).obj := (Scheme.Modules.pullbackComp i p₀).app L.obj ≪≫
    (Scheme.Modules.pullbackCongr hi).app L.obj
  let β : A₀.obj ⟶ B₀.obj := completeLinearSystemEvaluation E f L e
  let z : A'.obj ⟶ B'.obj := J.map β
  have hsection : s.hom ≫ z ≫ v.hom = ψ :=
    pullback_map_completeLinearSystemEvaluation_classifyingMap_eq
      E f L e T.hom N l ψ hψ r h hquot hi hw
  refine ⟨g, i, hg, hw.w, hi, ?_⟩
  rw [comap_completeLinearSystemZeroIdealSheaf]
  have hz : z ≫ v.hom = s.inv ≫ ψ := by
    rw [← cancel_epi s.hom, Iso.hom_inv_id_assoc]
    exact hsection
  exact (InvertibleSheaf.imageIdealSheaf_twistedToUnit_congr
    A' B' ((InvertibleSheaf.pullback q).obj N) B z ψ s.symm v hz).trans hI

end

end TauCeti.AlgebraicGeometry

open CategoryTheory Limits MonoidalCategory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Modules FiniteLocallyFreeSheaf ProjectiveBundles

universe u

noncomputable section

variable {S X : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
variable (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj)

local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (dual E)
local notation "π" => projectiveBundle.projection S Eᵛ
local notation "𝒯" => projectiveBundle.twistingSheaf S Eᵛ 1
local notation "q₀" => pullback.snd f π
local notation "p₀" => pullback.fst f π
local notation "σ" => Iso.hom (pullbackSymmetry π f)

/-- A relative effective Cartier divisor cut out by the pulled-back universal evaluation
represents the pullback of the given line bundle in the relative Picard presheaf. -/
theorem abelMap_app_eq_of_val_eq_comap_completeLinearSystemZeroIdealSheaf
    (T : Over S) (g : T.left ⟶ projectiveBundle S Eᵛ)
    (i : pullback T.hom f ⟶ pullback f π)
    (hq : i ≫ q₀ = pullback.fst T.hom f ≫ g) (hp : i ≫ p₀ = pullback.snd T.hom f)
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T))
    (hcomap : D.val = (completeLinearSystemZeroIdealSheaf E f L e).comap i) :
    (abelMap f).app (op T) (ULift.up D) =
    (QuotientGroup.mk (LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.snd T.hom f)).obj L)) :
      (relativePicardPresheaf f).obj (op T)) := by
  let M := InvertibleSheaf.dual 𝒯
  let N := (InvertibleSheaf.pullback g).obj M
  let A₀ := (InvertibleSheaf.pullback q₀).obj M
  let B₀ := (InvertibleSheaf.pullback p₀).obj L
  let A' := (InvertibleSheaf.pullback i).obj A₀
  let B' := (InvertibleSheaf.pullback i).obj B₀
  let q := pullback.fst T.hom f
  let A := (InvertibleSheaf.pullback q).obj N
  let B := (InvertibleSheaf.pullback (pullback.snd T.hom f)).obj L
  let s : A' ≅ A := (InvertibleSheaf.pullbackCompIsoOfEq hq).app M ≪≫
    ((InvertibleSheaf.pullbackComp q g).app M).symm
  let t : B' ≅ B := (InvertibleSheaf.pullbackCompIsoOfEq hp).app L
  let β : A₀.obj ⟶ B₀.obj := completeLinearSystemEvaluation E f L e
  let z : A'.obj ⟶ B'.obj := (Scheme.Modules.pullback i).map β
  let s' : A'.obj ≅ A.obj := (ObjectProperty.ι _).mapIso s
  let t' : B'.obj ≅ B.obj := (ObjectProperty.ι _).mapIso t
  let ψ : A.obj ⟶ B.obj := s'.inv ≫ z ≫ t'.hom
  refine (abelMap_app_eq_mk_iff_exists_imageIdealSheaf_twistedToUnit_eq B D).mpr ⟨N, ψ, ?_⟩
  have hs : z ≫ t'.hom = s'.hom ≫ ψ := (s'.hom_inv_id_assoc _).symm
  rw [hcomap, comap_completeLinearSystemZeroIdealSheaf]
  exact (InvertibleSheaf.imageIdealSheaf_twistedToUnit_congr A' B' A B z ψ s' t' hs).symm

/-- The universal degree divisor of a complete linear system represents the pullback
of the given line bundle in the relative Picard presheaf. -/
theorem abelMap_app_relativeEffectiveCartierDegreeOfCompleteLinearSystem
    [IsProper f] [SmoothOfRelativeDimension 1 f] (d : ℕ)
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q₀).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ,
      completeLinearSystemSectionMap E f L e (CommSq.mk ((q₀).fiber_fac s)) ≠ 0)
    (hdeg : ∀ s : projectiveBundle S Eᵛ, letI := f.fiberOverSpecResidueField (π s)
      InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) = (d : ℤ)) :
    (abelMap f).app (op (Over.mk π))
      (ULift.up
        (relativeEffectiveCartierDegreeOfCompleteLinearSystem E f L e d hInt hne hdeg).val) =
    (QuotientGroup.mk (LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.snd π f)).obj L)) :
      (relativePicardPresheaf f).obj (op (Over.mk π))) :=
  abelMap_app_eq_of_val_eq_comap_completeLinearSystemZeroIdealSheaf E f L e
    (Over.mk π) (𝟙 _) σ
    (by simpa only [Category.comp_id, Over.mk_hom] using pullbackSymmetry_hom_comp_snd π f)
    (by simpa only [Over.mk_hom] using pullbackSymmetry_hom_comp_fst π f) _
    (relativeEffectiveCartierDegreeOfCompleteLinearSystem_val E f L e d hInt hne hdeg)

end

end TauCeti.AlgebraicGeometry
