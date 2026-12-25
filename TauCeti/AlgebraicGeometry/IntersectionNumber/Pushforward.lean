/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveCone
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
public import TauCeti.AlgebraicGeometry.ResidueDegree
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Functoriality
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Image.Basic
import TauCeti.AlgebraicGeometry.Curves.Lift
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula

/-!
# Pushforward of curve classes

Let `f : X ⟶ S` and `f' : X' ⟶ S` be proper morphisms and `g : X' ⟶ X` a morphism over `S`, that
is `g ≫ f = f'`. Pullback of line bundles along `g` induces the homomorphism
`g^* : N¹(X/S) ⟶ N¹(X'/S)`, `LineBundleClass.relRealNumericalPullback`. In the other direction,
let `C` be a curve over `S` in the fibre `X'_s` over a closed point `s`.
Through `g` it maps to the fibre `X_s`. Either `g` contracts `C` to a point, or the
scheme-theoretic image `g(C)` is again a curve over `S`, and `C ⟶ g(C)` is finite of degree
`[κ(C) : κ(g(C))]`, the residue degree at the generic point of `C`. The **pushforward**

`g_* C = 0` or `g_* C = [κ(C) : κ(g(C))] · g(C)`

extends linearly to real 1-cycles and satisfies the **projection formula**
`(α · g_* z) = (g^* α · z)` for `α ∈ N¹(X/S)`. It therefore sends numerically trivial cycles to
numerically trivial cycles and descends to a linear map `g_* : N₁(X'/S) ⟶ N₁(X/S)` adjoint to
`g^*`, which carries the cone of curves `NE(X'/S)` into `NE(X/S)`, and onto it when `g` is
surjective, since then every curve over `S` in `X` is dominated by one in `X'`. This is the
relative analogue, for curves over closed points of the base, of
`LineBundleClass.cycleIntersectionNumber_cyclesMap` over a field.

## Main declarations

* `LineBundleClass.RelCurve.map`: the image `g(C)` of a curve over `S` not contracted by `g`;
* `LineBundleClass.RelCurve.pushforward`: the 1-cycle `g_* C`;
* `LineBundleClass.relCyclePushforward`: the pushforward `Z₁(X'/S)_ℝ ⟶ Z₁(X/S)_ℝ` of real
  1-cycles, with the projection formula
  `LineBundleClass.relCyclePairing_relCyclePushforward`;
* `LineBundleClass.relCurvePushforward`: the induced map `g_* : N₁(X'/S) ⟶ N₁(X/S)`, with the
  projection formula `LineBundleClass.relCurvePairing_relCurvePushforward` and
  `LineBundleClass.relCurvePushforward_mem_relCurveCone`: `g_* NE(X'/S) ⊆ NE(X/S)`;
* `LineBundleClass.map_relCurvePushforward_relCurveCone` and
  `LineBundleClass.relCurvePushforward_surjective`: for surjective `g`, `g_* NE(X'/S) = NE(X/S)`
  and `g_*` is surjective.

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

variable {X X' S : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S}

/-- The fibre of a proper morphism over a point is proper over the residue field, for its structure
of a scheme over it. -/
private theorem isProper_fiber_over (f : X ⟶ S) [IsProper f] (s : S) :
    letI := f.fiberOverSpecResidueField s
    IsProper (f.fiber s ↘ Spec (.of (S.residueField s))) :=
  Scheme.Hom.isProper_fiberToSpecResidueField f s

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
@[reassoc (attr := simp)]
theorem toFiber_fiberToSpecResidueField (γ : RelCurve f') :
    γ.toFiber g hg ≫ f.fiberToSpecResidueField γ.point =
      γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point)) :=
  (pullback.lift_snd _ _ _).trans γ.over_eq.symm

/-- The morphism `C ⟶ X_s` is a morphism of schemes over `Spec κ(s)`. -/
theorem isOver_toFiber (γ : RelCurve f') :
    letI := f.fiberOverSpecResidueField γ.point
    (γ.toFiber g hg).IsOver (Spec (.of (S.residueField γ.point))) :=
  letI := f.fiberOverSpecResidueField γ.point
  ⟨γ.toFiber_fiberToSpecResidueField g hg⟩

variable [IsProper f] [IsProper f']

/-- The image of a curve over `S` that `g` does not contract to a point is a proper integral curve
over the residue field. -/
theorem isCurveOver_image (γ : RelCurve f')
    (h : ¬ Subsingleton (γ.toFiber g hg).image) :
    letI := f.fiberOverSpecResidueField γ.point
    (γ.toFiber g hg).image.IsCurveOver (S.residueField γ.point) := by
  let := f.fiberOverSpecResidueField γ.point
  have := isProper_fiber_over f γ.point
  have := γ.isOver_toFiber g hg
  exact Scheme.Hom.isCurveOver_image_of_not_subsingleton _ h

/-- The **image** `g(C)` of a curve `C` over `S` that `g` does not contract to a point: the
scheme-theoretic image of `C` in the fibre `X_s`, a curve over `S`. -/
@[expose] def map (γ : RelCurve f') (h : ¬ Subsingleton (γ.toFiber g hg).image) : RelCurve f where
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

/-- The ideal sheaf of the image of a curve is the kernel of `C ⟶ X_s`. -/
@[simp]
theorem map_ideal (γ : RelCurve f') (h : ¬ Subsingleton (γ.toFiber g hg).image) :
    (γ.map g hg h).ideal = (γ.toFiber g hg).ker :=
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
  -- The point and the ideal sheaf of `γ.map g hg h` are `γ.point` and the kernel of
  -- `γ.toFiber g hg` (`map_point`, `map_ideal`), whose subscheme inclusion is
  -- `Scheme.Hom.imageι`. Rewriting with `map_ideal` is not type correct here, because the
  -- `Over` instance of the subscheme depends on the ideal, so the identification is definitional.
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
    have := isProper_fiber_over f γ.point
    have := γ.isOver_toFiber g hg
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
    simp only [_root_.smul_apply, smul_eq_mul]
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

/-- The pushforward of the class of a curve is the class of its pushforward. -/
@[simp]
theorem relCurvePushforward_relCurveClass (γ : RelCurve f') :
    relCurvePushforward g hg (relCurveClass γ) = relCycleClass f (γ.pushforward g hg) := by
  rw [← one_smul ℝ (relCurveClass γ), ← relCycleClass_single, relCurvePushforward_relCycleClass,
    relCyclePushforward_single, one_smul]

/-- The pushforward of the class of a curve contracted by `g` to a point is zero. -/
theorem relCurvePushforward_relCurveClass_of_subsingleton (γ : RelCurve f')
    (h : Subsingleton (γ.toFiber g hg).image) : relCurvePushforward g hg (relCurveClass γ) = 0 := by
  rw [relCurvePushforward_relCurveClass, γ.pushforward_of_subsingleton g hg h, map_zero]

/-- The pushforward of the class of a curve `C` that `g` does not contract is
`[κ(C) : κ(g(C))] · [g(C)]`. -/
theorem relCurvePushforward_relCurveClass_of_not_subsingleton (γ : RelCurve f')
    (h : ¬ Subsingleton (γ.toFiber g hg).image) :
    relCurvePushforward g hg (relCurveClass γ) =
      ((γ.toFiber g hg).residueDegree (genericPoint γ.ideal.subscheme) : ℝ) •
        relCurveClass (γ.map g hg h) := by
  rw [relCurvePushforward_relCurveClass, γ.pushforward_of_not_subsingleton g hg h,
    relCycleClass_single]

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

/-- **Curves lift along surjections**: if `g : X' ⟶ X` is surjective, then for every curve `C` over
`S` in `X` there is a curve `C'` over `S` in `X'` with `g_* [C'] = n [C]` for some `n > 0`. In the
proof `C'` dominates `C`, and `n` is the degree of `C' ⟶ C`. -/
theorem exists_relCurvePushforward_relCurveClass_eq_nsmul [Surjective g] (γ : RelCurve f) :
    ∃ (γ' : RelCurve f') (n : ℕ), 0 < n ∧
      relCurvePushforward g hg (relCurveClass γ') = n • relCurveClass γ := by
  subst hg
  let := f.fiberOverSpecResidueField γ.point
  have hsq := (g.isPullback_fiberCompMap f γ.point).flip
  have : IsProper g := .of_comp g f
  have : IsProper (g.fiberCompMap f γ.point) := MorphismProperty.of_isPullback hsq ‹_›
  have : Surjective (g.fiberCompMap f γ.point) := MorphismProperty.of_isPullback hsq ‹_›
  have : IsProper (γ.ideal.subschemeι ≫
      f.fiber γ.point ↘ Spec (.of (S.residueField γ.point))) :=
    -- The structure morphism of the curve is this composite, by `RelCurve.over_eq`.
    inferInstanceAs (IsProper (γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point))))
  -- A curve `i : D ⟶ X'_s` with a finite surjection `w` onto the given curve.
  obtain ⟨D, i, w, _, _, hD, _, hw⟩ := (g.fiberCompMap f γ.point).exists_curve_lift_of_surjective
    (k := S.residueField γ.point) γ.ideal.subschemeι γ.dim_eq
  let : D.Over (Spec (.of (S.residueField γ.point))) :=
    ⟨i ≫ (g ≫ f).fiberToSpecResidueField γ.point⟩
  have hi : D ↘ Spec (.of (S.residueField γ.point)) =
      i ≫ (g ≫ f).fiberToSpecResidueField γ.point := rfl
  have : IsProper (D ↘ Spec (.of (S.residueField γ.point))) := hi ▸ inferInstance
  have : D.IsCurveOver (S.residueField γ.point) :=
    Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hD⟩
  have : w.IsOver (Spec (.of (S.residueField γ.point))) := ⟨by
    rw [γ.over_eq, ← reassoc_of% hw, Scheme.Hom.fiberCompMap_fiberToSpecResidueField, hi]⟩
  have : IsFinite w := w.isFinite_of_isDominant_of_isCurveOver (k := S.residueField γ.point)
  have : RelativeDimensionLE 1 (γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point))) :=
    (relativeDimensionLE_iff_of_field _).mpr γ.dim_eq.le
  have hdeg : 0 < w.toRationalMap.topologicalDegree :=
    (Scheme.RationalMap.topologicalDegree_pos_iff (S.residueField γ.point) w.toRationalMap).2
      (hD.trans γ.dim_eq.symm)
  rw [Scheme.Hom.topologicalDegree_toRationalMap] at hdeg
  refine ⟨.ofClosedImmersion γ.isClosed_point i hD, _, hdeg, ?_⟩
  -- Both sides have the same degree against every class, by the projection formula for `w`.
  refine sub_eq_zero.mp (rightNumericalPairing_separatingRight _ _ fun α ↦ ?_)
  rw [map_sub, sub_eq_zero, map_nsmul, relCurvePairing_relCurvePushforward,
    relCurvePairing_relCurveClass, relCurvePairing_relCurveClass]
  induction α using TensorProduct.inductionOn with
  | add α β hα hβ => simp only [map_add, hα, hβ, smul_add]
  | tmul r x =>
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    rw [← ofMul_toMul x, ← ha, relRealNumericalPullback_tmul,
      RelCurve.degree_ofClosedImmersion_tmul _ _ hi, RelCurve.degree_tmul, pullback_comp,
      ← Scheme.Hom.fiberCompMap_fiberι, ← pullback_comp,
      intersectionNumber_pullback_of_isDominant _ w γ.ideal.subschemeι _ hw]
    push_cast
    ring

/-- **Pushforward along a surjection maps the cone of curves onto the cone of curves**:
`g_* NE(X'/S) = NE(X/S)`. -/
theorem map_relCurvePushforward_relCurveCone [Surjective g] :
    (relCurveCone f').map (relCurvePushforward g hg) = relCurveCone f := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun z hz ↦
    relCurvePushforward_mem_relCurveCone g hg hz) fun z hz ↦ ?_
  have hmem (γ : RelCurve f) :
      relCurveClass γ ∈ (relCurveCone f').map (relCurvePushforward g hg) := by
    obtain ⟨γ', n, hn, h⟩ := exists_relCurvePushforward_relCurveClass_eq_nsmul g hg γ
    refine PointedCone.mem_map.mpr ⟨(n : ℝ)⁻¹ • relCurveClass γ',
      (relCurveCone f').smul_mem (inv_nonneg.mpr n.cast_nonneg)
        (relCurveClass_mem_relCurveCone γ'), ?_⟩
    rw [map_smul, h, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by exact_mod_cast hn.ne')]
  obtain ⟨c, hc, rfl⟩ := mem_relCurveCone_iff.mp hz
  rw [relCycleClass_apply]
  exact Submodule.sum_mem _ fun γ _ ↦ PointedCone.smul_mem _ (hc γ) (hmem γ)

/-- Pushforward `g_* : N₁(X'/S) ⟶ N₁(X/S)` along a surjection is surjective. -/
theorem relCurvePushforward_surjective [Surjective g] :
    Function.Surjective (relCurvePushforward g hg) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_relCurveClass f, Submodule.span_le]
  rintro _ ⟨γ, rfl⟩
  obtain ⟨z, -, hz⟩ := PointedCone.mem_map.mp
    ((map_relCurvePushforward_relCurveCone g hg).ge (relCurveClass_mem_relCurveCone γ))
  exact ⟨z, hz⟩

end Pushforward

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
