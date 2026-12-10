/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveCone
public import TauCeti.AlgebraicGeometry.ResidueDegree
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Functoriality
import TauCeti.AlgebraicGeometry.Curves.Image
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback

/-!
# Pullback of numerical classes and pushforward of curve classes

Let `f : X ⟶ S` and `f' : X' ⟶ S` be proper morphisms and `g : X' ⟶ X` a morphism over `S`, that
is `g ≫ f = f'`. Pullback of line bundles along `g` preserves relative numerical triviality, so
it induces a homomorphism `g^* : Num(X/S) ⟶ Num(X'/S)` of relative numerical groups and its real
scalar extension `g^* : N¹(X/S) ⟶ N¹(X'/S)`. The homomorphism is contravariantly functorial, and
it is injective when `g` is surjective, since surjective pullback detects numerical triviality.

In the other direction, let `C` be a curve over `S` in the fibre `X'_s` over a closed point `s`.
Through `g` it maps to the fibre `X_s`. Either `g` contracts `C` to a point, or the
scheme-theoretic image `g(C)` is again a curve over `S`, and `C ⟶ g(C)` is finite of degree
`[κ(C) : κ(g(C))]`, the residue degree at the generic point of `C`. The **pushforward**

`g_* C = 0` or `g_* C = [κ(C) : κ(g(C))] · g(C)`

extends linearly to real 1-cycles and satisfies the **projection formula**
`(α · g_* z) = (g^* α · z)` for `α ∈ N¹(X/S)`. It therefore sends numerically trivial cycles to
numerically trivial cycles and descends to a linear map `g_* : N₁(X'/S) ⟶ N₁(X/S)` adjoint to
`g^*`, which carries the cone of curves `NE(X'/S)` into `NE(X/S)`. This is the relative analogue,
for curves over closed points of the base, of `LineBundleClass.cycleIntersectionNumber_cyclesMap`
over a field.

## Main declarations

* `LineBundleClass.relNumericalPullback`: the pullback `g^* : Num(X/S) ⟶ Num(X'/S)`, with its
  identity and composition laws and `LineBundleClass.relNumericalPullback_injective` for
  surjective `g`;
* `LineBundleClass.relRealNumericalPullback`: the real-linear pullback `N¹(X/S) ⟶ N¹(X'/S)`;
* `LineBundleClass.RelCurve.map`: the image `g(C)` of a curve over `S` not contracted by `g`;
* `LineBundleClass.RelCurve.pushforward`: the 1-cycle `g_* C`;
* `LineBundleClass.relCyclePushforward`: the pushforward `Z₁(X'/S)_ℝ ⟶ Z₁(X/S)_ℝ` of real
  1-cycles, with the projection formula
  `LineBundleClass.relCyclePairing_relCyclePushforward`;
* `LineBundleClass.relCurvePushforward`: the induced map `g_* : N₁(X'/S) ⟶ N₁(X/S)`, with the
  projection formula `LineBundleClass.relCurvePairing_relCurvePushforward` and
  `LineBundleClass.relCurvePushforward_mem_relCurveCone`: `g_* NE(X'/S) ⊆ NE(X/S)`.

## References

* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), §2.5, before Remark 2.22: the spaces
  `N¹(X/S)`, `N₁(X/S)` and the cone `NE(X/S)`.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Section 1.4.C: numerical classes of curves, the cone of curves and pushforward of curves.
* W. Fulton, *Intersection Theory*, Proposition 2.5 (c), the projection formula.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable {X X' X'' S : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S} {f'' : X'' ⟶ S}

section Pullback

variable [IsProper f] [IsProper f']

variable (f f') in
/-- The **pullback** `g^* : Num(X/S) ⟶ Num(X'/S)` of relative numerical classes along a morphism
`g : X' ⟶ X` over `S`, induced by pullback of line-bundle classes. -/
def relNumericalPullback (g : X' ⟶ X) (hg : g ≫ f = f') :
    LineBundleClass X ⧸ relNumericallyTrivialClasses f →*
      LineBundleClass X' ⧸ relNumericallyTrivialClasses f' :=
  QuotientGroup.map _ _ (pullbackHom g) fun a ha ↦ by
    subst hg
    rw [Subgroup.mem_comap, pullbackHom_apply, mem_relNumericallyTrivialClasses]
    exact (mem_relNumericallyTrivialClasses.mp ha).pullback g

/-- The pullback of the numerical class of `a` is the numerical class of `g^* a`. -/
@[simp]
theorem relNumericalPullback_mk (g : X' ⟶ X) (hg : g ≫ f = f') (a : LineBundleClass X) :
    relNumericalPullback f f' g hg a =
      (pullback g a : LineBundleClass X' ⧸ relNumericallyTrivialClasses f') := by
  rw [relNumericalPullback, QuotientGroup.map_mk, pullbackHom_apply]

variable (f) in
/-- Pullback along the identity is the identity of `Num(X/S)`. -/
@[simp]
theorem relNumericalPullback_id :
    relNumericalPullback f f (𝟙 X) (Category.id_comp f) = MonoidHom.id _ := by
  ext a
  simp [pullback_id]

/-- Pullback of numerical classes is contravariantly functorial: `(h ≫ g)^* = h^* ∘ g^*`. -/
theorem relNumericalPullback_comp [IsProper f''] (g : X' ⟶ X) (h : X'' ⟶ X')
    (hg : g ≫ f = f') (hh : h ≫ f' = f'') :
    relNumericalPullback f f'' (h ≫ g) (by rw [Category.assoc, hg, hh]) =
      (relNumericalPullback f' f'' h hh).comp (relNumericalPullback f f' g hg) := by
  ext a
  simp

/-- Pullback of numerical classes along a surjective morphism over `S` is injective, since a
surjective pullback detects relative numerical triviality. -/
theorem relNumericalPullback_injective (g : X' ⟶ X) [Surjective g] (hg : g ≫ f = f') :
    Function.Injective (relNumericalPullback f f' g hg) := by
  subst hg
  refine (injective_iff_map_eq_one _).mpr fun α hα ↦ ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective α
  rw [relNumericalPullback_mk, QuotientGroup.eq_one_iff, mem_relNumericallyTrivialClasses]
    at hα
  rw [QuotientGroup.eq_one_iff, mem_relNumericallyTrivialClasses]
  exact (relNumericallyTrivial_pullback_iff_of_surjective g).mp hα

variable (f f') in
/-- The real-linear **pullback** `g^* : N¹(X/S) ⟶ N¹(X'/S)` along a morphism `g : X' ⟶ X` over
`S`, the real scalar extension of `LineBundleClass.relNumericalPullback`. -/
def relRealNumericalPullback (g : X' ⟶ X) (hg : g ≫ f = f') :
    RelRealNumericalClasses f →ₗ[ℝ] RelRealNumericalClasses f' :=
  LinearMap.baseChange ℝ (MonoidHom.toAdditive (relNumericalPullback f f' g hg)).toIntLinearMap

/-- The real pullback sends `r ⊗ [a]` to `r ⊗ [g^* a]`. -/
@[simp]
theorem relRealNumericalPullback_tmul (g : X' ⟶ X) (hg : g ≫ f = f') (r : ℝ)
    (a : LineBundleClass X) :
    relRealNumericalPullback f f' g hg
        (r ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) =
      r ⊗ₜ Additive.ofMul
        (pullback g a : LineBundleClass X' ⧸ relNumericallyTrivialClasses f') := by
  simp [relRealNumericalPullback]

end Pullback

namespace RelCurve

variable (g : X' ⟶ X) (hg : g ≫ f = f')

/-- The morphism from a curve `C` over `S` in the fibre `X'_s` to the fibre `X_s` of `f`,
through `g`. For `f' = g ≫ f` it is the inclusion of `C` followed by
`Scheme.Hom.fiberCompMap g f s`. The equation `hg : g ≫ f = f'` is a hypothesis, as for
`LineBundleClass.relNumericalPullback`, whose composition law cannot be stated for literal
composites without transport. -/
def toFiber (γ : RelCurve f') : γ.ideal.subscheme ⟶ f.fiber γ.point :=
  pullback.lift (γ.ideal.subschemeι ≫ f'.fiberι γ.point ≫ g)
    (γ.ideal.subschemeι ≫ f'.fiberToSpecResidueField γ.point)
    (by simp only [Category.assoc, hg, Scheme.Hom.fiber_fac])

/-- The morphism `C ⟶ X_s` lies over `g`. -/
@[reassoc (attr := simp)]
theorem toFiber_fiberι (γ : RelCurve f') :
    γ.toFiber g hg ≫ f.fiberι γ.point = γ.ideal.subschemeι ≫ f'.fiberι γ.point ≫ g :=
  pullback.lift_fst _ _ _

/-- The morphism `C ⟶ X_s` lies over `Spec κ(s)`. -/
theorem toFiber_fiberToSpecResidueField (γ : RelCurve f') :
    γ.toFiber g hg ≫ f.fiberToSpecResidueField γ.point =
      γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point)) :=
  (pullback.lift_snd _ _ _).trans γ.over_eq.symm

variable [IsProper f] [IsProper f']

/-- The image of a curve over `S` that `g` does not contract to a point is a proper integral curve
over the residue field. -/
private theorem isCurveOver_image (γ : RelCurve f')
    (h : ¬ Subsingleton (γ.toFiber g hg).image) :
    letI := f.fiberOverSpecResidueField γ.point
    (γ.toFiber g hg).image.IsCurveOver (S.residueField γ.point) := by
  let := f.fiberOverSpecResidueField γ.point
  have : IsProper (f.fiber γ.point ↘ Spec (.of (S.residueField γ.point))) :=
    Scheme.Hom.isProper_fiberToSpecResidueField f γ.point
  have : (γ.toFiber g hg).IsOver (Spec (.of (S.residueField γ.point))) :=
    ⟨γ.toFiber_fiberToSpecResidueField g hg⟩
  exact Scheme.Hom.isCurveOver_image_of_not_subsingleton _ h

/-- The **image** `g(C)` of a curve `C` over `S` that `g` does not contract to a point: the
scheme-theoretic image of `C` in the fibre `X_s`, a curve over `S`. -/
def map (γ : RelCurve f') (h : ¬ Subsingleton (γ.toFiber g hg).image) : RelCurve f where
  point := γ.point
  isClosed_point := γ.isClosed_point
  ideal := (γ.toFiber g hg).ker
  isIntegral := (γ.isCurveOver_image g hg h).toIsIntegral
  dim_eq := (γ.isCurveOver_image g hg h).topologicalKrullDim_eq_one

/-- The image of a curve lies over the same closed point of `S`. -/
@[simp]
theorem map_point (γ : RelCurve f') (h : ¬ Subsingleton (γ.toFiber g hg).image) :
    (γ.map g hg h).point = γ.point :=
  (rfl)

/-- The degree of `r ⊗ [a]` on the image `g(C)` is `r` times the intersection number of the
pullback of `a` to the fibre `X_s` with the scheme-theoretic image of `C ⟶ X_s`. -/
theorem degree_map_tmul (γ : RelCurve f') (h : ¬ Subsingleton (γ.toFiber g hg).image) (r : ℝ)
    (a : LineBundleClass X) :
    (γ.map g hg h).degree
        (r ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) =
      letI := f.fiberOverSpecResidueField γ.point
      r * intersectionNumber (S.residueField γ.point) (γ.toFiber g hg).imageι
        (pullback (f.fiberι γ.point) a) :=
  -- The point and the ideal sheaf of `γ.map g hg h` are by definition `γ.point` and the kernel
  -- of `γ.toFiber g hg`, whose subscheme inclusion is `Scheme.Hom.imageι`.
  degree_tmul (γ.map g hg h) r a

open Classical in
/-- The **pushforward** `g_* C` of a curve `C` over `S`, a real 1-cycle on `X` over `S`: zero
when `g` contracts `C` to a point, and `[κ(C) : κ(g(C))] · g(C)` otherwise, the coefficient being
the residue degree of `C ⟶ X_s` at the generic point of `C`. -/
def pushforward (γ : RelCurve f') : RelCurve f →₀ ℝ :=
  if h : Subsingleton (γ.toFiber g hg).image then 0 else
    Finsupp.single (γ.map g hg h)
      ((γ.toFiber g hg).residueDegree (genericPoint γ.ideal.subscheme) : ℝ)

/-- The pushforward of a curve contracted to a point is zero. -/
theorem pushforward_of_subsingleton (γ : RelCurve f')
    (h : Subsingleton (γ.toFiber g hg).image) : γ.pushforward g hg = 0 := by
  simp [pushforward, h]

/-- The pushforward of a curve that is not contracted is its image with multiplicity
`[κ(C) : κ(g(C))]`. -/
theorem pushforward_of_not_subsingleton (γ : RelCurve f')
    (h : ¬ Subsingleton (γ.toFiber g hg).image) :
    γ.pushforward g hg = Finsupp.single (γ.map g hg h)
      ((γ.toFiber g hg).residueDegree (genericPoint γ.ideal.subscheme) : ℝ) := by
  simp [pushforward, h]

/-- The coefficients of the pushforward of a curve are nonnegative. -/
theorem pushforward_nonneg (γ : RelCurve f') (δ : RelCurve f) : 0 ≤ γ.pushforward g hg δ := by
  classical
  by_cases h : Subsingleton (γ.toFiber g hg).image
  · simp [pushforward_of_subsingleton g hg γ h]
  · rw [pushforward_of_not_subsingleton g hg γ h, Finsupp.single_apply]
    split_ifs <;> positivity

/-- **The projection formula for a curve.** The degree of `g^* α` on a curve `C` over `S` is the
pairing of `α` with the pushforward `g_* C`. -/
theorem relCyclePairing_pushforward (γ : RelCurve f') (α : RelRealNumericalClasses f) :
    relCyclePairing f α (γ.pushforward g hg) = γ.degree (relRealNumericalPullback f f' g hg α) := by
  induction α using TensorProduct.inductionOn with
  | add α β hα hβ => simp only [map_add, LinearMap.add_apply, hα, hβ]
  | tmul r x =>
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    rw [← ofMul_toMul x, ← ha, relRealNumericalPullback_tmul, degree_tmul, pullback_comp,
      intersectionNumber_pullback, ← γ.toFiber_fiberι g hg, ← intersectionNumber_pullback]
    let := f.fiberOverSpecResidueField γ.point
    have : IsProper (f.fiber γ.point ↘ Spec (.of (S.residueField γ.point))) :=
      Scheme.Hom.isProper_fiberToSpecResidueField f γ.point
    have : (γ.toFiber g hg).IsOver (Spec (.of (S.residueField γ.point))) :=
      ⟨γ.toFiber_fiberToSpecResidueField g hg⟩
    by_cases h : Subsingleton (γ.toFiber g hg).image
    · rw [pushforward_of_subsingleton g hg γ h, map_zero,
        intersectionNumber_eq_zero_of_subsingleton_image _ _ h]
      simp
    · have := γ.isCurveOver_image g hg h
      -- `C ⟶ X_s` factors as `C ⟶ g(C)` followed by the closed immersion `g(C) ⟶ X_s`, which
      -- has residue degree one.
      have hdeg := Scheme.Hom.residueDegree_comp (γ.toFiber g hg).toImage
        (γ.toFiber g hg).imageι (genericPoint γ.ideal.subscheme)
      rw [Scheme.Hom.toImage_imageι,
        Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (γ.toFiber g hg).imageι, one_mul]
        at hdeg
      rw [pushforward_of_not_subsingleton g hg γ h, relCyclePairing_single, degree_map_tmul,
        intersectionNumber_eq_finrank_mul_of_not_subsingleton_image _ _ h,
        Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree, ← hdeg]
      push_cast
      ring

end RelCurve

section Pushforward

variable [IsProper f] [IsProper f'] (g : X' ⟶ X) (hg : g ≫ f = f')

/-- The **pushforward** `g_* : Z₁(X'/S)_ℝ ⟶ Z₁(X/S)_ℝ` of real 1-cycles on curves over `S` along a
morphism `g : X' ⟶ X` over `S`, the linear extension of `LineBundleClass.RelCurve.pushforward`. -/
def relCyclePushforward : (RelCurve f' →₀ ℝ) →ₗ[ℝ] RelCurve f →₀ ℝ :=
  Finsupp.linearCombination ℝ (RelCurve.pushforward g hg)

/-- The pushforward of the 1-cycle `t C` is `t · g_* C`. -/
@[simp]
theorem relCyclePushforward_single (γ : RelCurve f') (t : ℝ) :
    relCyclePushforward g hg (Finsupp.single γ t) = t • γ.pushforward g hg :=
  Finsupp.linearCombination_single ℝ t γ

/-- The pushforward of an effective 1-cycle is effective. -/
theorem relCyclePushforward_nonneg {c : RelCurve f' →₀ ℝ} (hc : ∀ γ, 0 ≤ c γ) (δ : RelCurve f) :
    0 ≤ relCyclePushforward g hg c δ := by
  rw [relCyclePushforward, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  exact Finset.sum_nonneg fun γ _ ↦ by
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc γ) (γ.pushforward_nonneg g hg δ)

/-- **The projection formula for 1-cycles**: `(α · g_* c) = (g^* α · c)` for every real class
`α ∈ N¹(X/S)` and real 1-cycle `c` on `X'` over `S`. -/
theorem relCyclePairing_relCyclePushforward (α : RelRealNumericalClasses f)
    (c : RelCurve f' →₀ ℝ) :
    relCyclePairing f α (relCyclePushforward g hg c) =
      relCyclePairing f' (relRealNumericalPullback f f' g hg α) c := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext (φ := (relCyclePairing f α).comp
    (relCyclePushforward g hg)) fun γ t ↦ ?_) c
  rw [LinearMap.comp_apply, relCyclePushforward_single, map_smul,
    RelCurve.relCyclePairing_pushforward, relCyclePairing_single, smul_eq_mul]

/-- The pushforward of 1-cycles sends numerically trivial cycles to numerically trivial cycles,
by the projection formula. -/
theorem rightRadical_relCyclePairing_le_comap :
    rightRadical (relCyclePairing f') ≤
      (rightRadical (relCyclePairing f)).comap (relCyclePushforward g hg) := fun c hc ↦
  (mem_rightRadical_iff _ _).mpr fun α ↦ by
    rw [relCyclePairing_relCyclePushforward]
    exact (mem_rightRadical_iff _ c).mp hc _

/-- The **pushforward** `g_* : N₁(X'/S) ⟶ N₁(X/S)` of numerical classes of real 1-cycles along a
morphism `g : X' ⟶ X` over `S`, induced by the pushforward of 1-cycles. -/
def relCurvePushforward : RelRealCurveClasses f' →ₗ[ℝ] RelRealCurveClasses f :=
  rightNumericalMap (relCyclePairing f') (relCyclePairing f) (relCyclePushforward g hg)
    (rightRadical_relCyclePairing_le_comap g hg)

/-- The pushforward of the class of a 1-cycle is the class of its pushforward. -/
@[simp]
theorem relCurvePushforward_relCycleClass (c : RelCurve f' →₀ ℝ) :
    relCurvePushforward g hg (relCycleClass f' c) = relCycleClass f (relCyclePushforward g hg c) :=
  rightNumericalMap_mk _ _ _ _ c

/-- The pushforward of the class of a curve contracted by `g` to a point is zero. -/
theorem relCurvePushforward_relCurveClass_of_subsingleton (γ : RelCurve f')
    (h : Subsingleton (γ.toFiber g hg).image) : relCurvePushforward g hg (relCurveClass γ) = 0 := by
  rw [← one_smul ℝ (relCurveClass γ), ← relCycleClass_single, relCurvePushforward_relCycleClass,
    relCyclePushforward_single, one_smul,
    γ.pushforward_of_subsingleton g hg h, map_zero]

/-- The pushforward of the class of a curve `C` that `g` does not contract is
`[κ(C) : κ(g(C))] · [g(C)]`. -/
theorem relCurvePushforward_relCurveClass_of_not_subsingleton (γ : RelCurve f')
    (h : ¬ Subsingleton (γ.toFiber g hg).image) :
    relCurvePushforward g hg (relCurveClass γ) =
      ((γ.toFiber g hg).residueDegree (genericPoint γ.ideal.subscheme) : ℝ) •
        relCurveClass (γ.map g hg h) := by
  rw [← one_smul ℝ (relCurveClass γ), ← relCycleClass_single, relCurvePushforward_relCycleClass,
    relCyclePushforward_single, one_smul,
    γ.pushforward_of_not_subsingleton g hg h, relCycleClass_single]

/-- **The projection formula**: `(α · g_* z) = (g^* α · z)` for `α ∈ N¹(X/S)` and
`z ∈ N₁(X'/S)`. -/
theorem relCurvePairing_relCurvePushforward (α : RelRealNumericalClasses f)
    (z : RelRealCurveClasses f') :
    relCurvePairing f α (relCurvePushforward g hg z) =
      relCurvePairing f' (relRealNumericalPullback f f' g hg α) z := by
  obtain ⟨c, rfl⟩ := rightNumericalQuotientMk_surjective _ z
  rw [relCurvePushforward_relCycleClass, rightNumericalPairing_mk, rightNumericalPairing_mk,
    relCyclePairing_relCyclePushforward]

/-- **Pushforward preserves the cone of curves**: `g_* NE(X'/S) ⊆ NE(X/S)`. -/
theorem relCurvePushforward_mem_relCurveCone {z : RelRealCurveClasses f'}
    (hz : z ∈ relCurveCone f') : relCurvePushforward g hg z ∈ relCurveCone f := by
  obtain ⟨c, hc, rfl⟩ := mem_relCurveCone_iff.mp hz
  rw [relCurvePushforward_relCycleClass]
  exact mem_relCurveCone_iff.mpr ⟨_, relCyclePushforward_nonneg g hg hc, rfl⟩

end Pushforward

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
