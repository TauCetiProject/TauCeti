/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import TauCeti.AlgebraicGeometry.Birational.RationalMap.IsoOfOpenImmersion
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Rigidity.Relative
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Rational curves in abelian varieties

Every morphism from the native projective line over a field to an abelian variety is
constant, and so is every morphism from the torus `Spec k[t, t⁻¹]`, which extends to the
projective line by the valuative criterion of properness. Consequently, every pointed morphism
from the projective line is the identity section, and the trivial abelian variety has the Albanese
property for the projective line with any rational base point.

For scaling `s`, rigidity makes the defect `(s ≫ f) * (pr₁ ≫ f)⁻¹` depend only on the Laurent
parameter. The fixed section `[0 : 1]` makes that defect trivial. The dense orbit of `[1 : 1]`
then determines `f` globally. The native rigidity theorem works over arbitrary fields, so
no algebraic-closure descent is needed.

## Main declarations

* `projectiveLine.eq_toUnit_comp`: a morphism equals its constant value at any rational point.
* `projectiveLine.eq_toUnit_comp_torus`: the same for morphisms from the torus `Spec k[t, t⁻¹]`.
* `projectiveLine.existsUnique_constant`: the unique constant through which a morphism factors.
* `projectiveLine.eq_one_of_comp_eq_one`: a pointed morphism is trivial.
* `projectiveLine.homEquiv_symm_map_comp_eq`: rational evaluations of a represented family over
  the projective line have equal images in an abelian variety.
* `AbelianVariety.isAlbanese_projectiveLine`: the trivial abelian variety is an Albanese variety.

## References

* J. S. Milne, *Abelian Varieties* (course notes), Theorem 1.1 (the rigidity theorem) and
  Proposition 3.9 (every rational map from `𝔸¹` or `ℙ¹` to an abelian variety is constant).
* J. S. Milne, *Jacobian varieties*, Section 6 (the Albanese universal property).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

namespace projectiveLine

section Ring

variable {k : Type u} [CommRing k]

/-- The Laurent-parameter scheme as an object over the coefficient scheme. -/
noncomputable abbrev torusOver (k : Type u) [CommRing k] : Over (Spec (.of k)) :=
  Over.mk (scalingToBase k)

/-- The section `[1 : 1]` as a morphism in the over category. -/
private noncomputable def oneOver (k : Type u) [CommRing k] :
    𝟙_ (Over (Spec (.of k))) ⟶ toOver k :=
  Over.homMk (polynomialPoint k (RingHom.id k) 1 1) (by simp)

/-- The parameter section at one as a morphism in the over category. -/
noncomputable def unitOver (k : Type u) [CommRing k] :
    𝟙_ (Over (Spec (.of k))) ⟶ torusOver k :=
  Over.homMk (scalingUnit k) (scalingUnit_over k)

/-- The underlying scheme morphism of `unitOver` is the parameter section `t = 1`. -/
@[simp]
lemma unitOver_left (k : Type u) [CommRing k] : (unitOver k).left = scalingUnit k := by
  simp [unitOver]

/-- The torus chart as a morphism in the over category. -/
private noncomputable def torusInclusionOver (k : Type u) [CommRing k] :
    torusOver k ⟶ toOver k :=
  Over.homMk (torusInclusion k) (torusInclusion_over k)

/-- The scaling family as a morphism in the over category. -/
private noncomputable def scalingOver (k : Type u) [CommRing k] :
    toOver k ⊗ torusOver k ⟶ toOver k :=
  Over.homMk (scaling k) (scaling_over k)

private lemma scalingOver_at_unit :
    lift (𝟙 (toOver k)) (toUnit (toOver k) ≫ unitOver k) ≫ scalingOver k =
      𝟙 (toOver k) := by
  apply Over.OverMorphism.ext
  exact scaling_at_unit k

private lemma scalingOver_fixes_infinity :
    lift (toUnit (torusOver k) ≫ chartOrigin k 1) (𝟙 (torusOver k)) ≫ scalingOver k =
      toUnit (torusOver k) ≫ chartOrigin k 1 := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.lift_left, Over.toUnit_left, Over.id_left,
    chartOrigin_left, polynomialPoint_zero, scalingOver, Over.homMk_left]
  exact scaling_fixes_infinity k

private lemma scalingOver_at_one :
    lift (toUnit (torusOver k) ≫ oneOver k) (𝟙 (torusOver k)) ≫ scalingOver k =
      torusInclusionOver k := by
  apply Over.OverMorphism.ext
  exact scaling_at_one k

end Ring

variable {k : Type u} [Field k]

private lemma scalingOver_comp (A : AbelianVariety k) (f : toOver k ⟶ A.toOver) :
    scalingOver k ≫ f = fst (toOver k) (torusOver k) ≫ f := by
  have : IsProper (toOver k).hom :=
    SymmetricAlgebra.instIsProperOver k (Fin 2 → k)
  have : GeometricallyIntegral (toOver k).hom := geometricallyIntegral k
  have : LocallyOfFiniteType (torusOver k).hom := scalingToBase_locallyOfFiniteType k
  have : GeometricallyIntegral (torusOver k).hom := scalingToBase_geometricallyIntegral k
  let d : toOver k ⊗ torusOver k ⟶ A.toOver :=
    (scalingOver k ≫ f) * (fst (toOver k) (torusOver k) ≫ f)⁻¹
  have hd : lift (𝟙 (toOver k)) (toUnit (toOver k) ≫ unitOver k) ≫ d =
      toUnit (toOver k) ≫ η[A.toOver] := by
    simp only [d, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
      scalingOver_at_unit, lift_fst, Category.id_comp, mul_inv_cancel, Hom.one_def]
  have h := eq_snd_comp_lift_comp d (chartOrigin k 1) (unitOver k) η[A.toOver] hd
  have hf : lift (toUnit (torusOver k) ≫ chartOrigin k 1) (𝟙 (torusOver k)) ≫ d = 1 := by
    simp only [d, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
      scalingOver_fixes_infinity, lift_fst, mul_inv_cancel]
  have hd1 : d = 1 := by rw [h, hf, MonObj.comp_one]
  exact mul_inv_eq_one.mp hd1

/-- Every morphism from the native projective line to an abelian variety is its constant value at
any rational point. -/
lemma eq_toUnit_comp (A : AbelianVariety k) (f : toOver k ⟶ A.toOver)
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ toOver k) :
    f = toUnit (toOver k) ≫ p ≫ f := by
  have hinv := scalingOver_comp A f
  have ht : torusInclusionOver k ≫ f = toUnit (torusOver k) ≫ oneOver k ≫ f := by
    have h := congrArg (fun g ↦
      lift (toUnit (torusOver k) ≫ oneOver k) (𝟙 (torusOver k)) ≫ g) hinv
    simpa only [← Category.assoc, scalingOver_at_one, lift_fst] using h
  have hc : f = toUnit (toOver k) ≫ oneOver k ≫ f := by
    apply Over.OverMorphism.ext
    apply ext_of_isSchemeTheoreticallyDominant (torusInclusion k) A.toOver.hom
    · exact (Over.w f).trans (Over.w (toUnit (toOver k) ≫ oneOver k ≫ f)).symm
    · have he := congrArg Over.Hom.left ht
      simp only [Over.comp_left, Over.toUnit_left, toOver_hom] at he ⊢
      simp only [torusInclusionOver, torusOver, Over.homMk_left] at he
      rw [torusInclusion_over_assoc]
      exact he
  have hp : p ≫ f = oneOver k ≫ f := by
    have h := congrArg (fun g ↦ p ≫ g) hc
    simpa only [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp] using h
  rw [hp]
  exact hc

/-- **Morphisms from the torus to an abelian variety are constant.** Every morphism over `k` from
the torus `Spec k[t, t⁻¹]` to an abelian variety is its constant value at any rational point. -/
lemma eq_toUnit_comp_torus (A : AbelianVariety k) (f : torusOver k ⟶ A.toOver)
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ torusOver k) :
    f = toUnit (torusOver k) ≫ p ≫ f := by
  -- `f` extends along the torus chart, since the local rings of the projective line are valuation
  -- rings and `A` is proper
  let : (scalingBase k).Over (Spec (.of k)) := ⟨scalingToBase k⟩
  let : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  have : (torusInclusion k).IsOver (Spec (.of k)) := ⟨torusInclusion_over k⟩
  have : f.left.IsOver (Spec (.of k)) := ⟨Over.w f⟩
  have hY := Scheme.IsCurveOver.valuationRing_stalk k (projectiveLine k)
  obtain ⟨g, hg, hfg⟩ := Scheme.exists_isOver_and_comp_eq_of_isOpenImmersion
    (S := Spec (.of k)) hY (torusInclusion k) f.left
  let g' : toOver k ⟶ A.toOver := Over.homMk g hg.comp_over
  have hf : f = torusInclusionOver k ≫ g' := Over.OverMorphism.ext hfg.symm
  rw [hf, eq_toUnit_comp A g' (p ≫ torusInclusionOver k)]
  simp

/-- Every morphism from the native projective line to an abelian variety factors through a unique
constant. -/
lemma existsUnique_constant (A : AbelianVariety k) (f : toOver k ⟶ A.toOver) :
    ∃! c : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver, f = toUnit (toOver k) ≫ c := by
  refine ⟨chartOrigin k 1 ≫ f, eq_toUnit_comp A f (chartOrigin k 1), ?_⟩
  intro c hc
  have h := congrArg (fun g ↦ chartOrigin k 1 ≫ g) hc
  simpa only [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp] using h.symm

/-- Every pointed morphism from the native projective line to an abelian variety is trivial. -/
lemma eq_one_of_comp_eq_one (A : AbelianVariety k)
    {p : 𝟙_ (Over (Spec (.of k))) ⟶ toOver k} (f : toOver k ⟶ A.toOver)
    (hf : p ≫ f = η[A.toOver]) : f = 1 :=
  AbelianVariety.eq_one_of_toUnit_comp_eq hf (p ≫ f) (eq_toUnit_comp A f p).symm

/-- Two evaluations of a represented family on the projective line agree after composing
with a morphism from its representing scheme to an abelian variety. -/
theorem homEquiv_symm_map_comp_eq
    {F : (Over (Spec (.of k)))ᵒᵖ ⥤ Type*} {H : Over (Spec (.of k))}
    (e : F.RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    (D : F.obj (op (projectiveLine.toOver k)))
    (x y : 𝟙_ (Over (Spec (.of k))) ⟶ projectiveLine.toOver k) :
    e.homEquiv.symm (F.map x.op D) ≫ a =
      e.homEquiv.symm (F.map y.op D) ≫ a := by
  rw [← Functor.RepresentableBy.comp_homEquiv_symm e D x,
    ← Functor.RepresentableBy.comp_homEquiv_symm e D y, Category.assoc, Category.assoc]
  obtain ⟨c, hc, _⟩ := projectiveLine.existsUnique_constant A (e.homEquiv.symm D ≫ a)
  rw [hc]
  simp only [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp]

end projectiveLine

namespace AbelianVariety

variable {k : Type u} [Field k]

open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

/-- The trivial abelian variety has the Albanese property for the native projective line with any
rational base point. -/
lemma isAlbanese_projectiveLine (p : 𝟙_ (Over (Spec (.of k))) ⟶ projectiveLine.toOver k) :
    IsAlbanese p (1 : projectiveLine.toOver k ⟶ (trivial k).toOver) :=
  isAlbanese_one_of_forall_eq_one fun A f ↦ projectiveLine.eq_one_of_comp_eq_one A f

end AbelianVariety

end TauCeti.AlgebraicGeometry
