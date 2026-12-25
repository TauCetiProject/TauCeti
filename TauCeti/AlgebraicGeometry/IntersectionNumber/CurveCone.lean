/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Dual
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Space
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Numerical classes of 1-cycles `N₁(X/S)` and the cone of curves `NE(X/S)`

Let `f : X ⟶ S` be a proper morphism of schemes. A *curve over `S`* is an integral closed curve
`C` in the fibre `X_s` of `f` over a closed point `s` of `S`; it is proper over the residue field
`κ(s)`. Its defining ideal sheaf in the fibre gives a single generator for real 1-cycles. A
line-bundle class `a` on `X` has a degree `(a · C)` on it, the intersection number
over `κ(s)` of the pullback of `a` to `X_s`. This degree depends only on the class of `a` in the
relative numerical group `Num(X/S)`, and its real-linear extension is a linear form
`α ↦ (α · C)` on the real numerical space `N¹(X/S) = ℝ ⊗ Num(X/S)`.

The space `N₁(X/S)` of numerical classes of real 1-cycles is the quotient of the real vector space
of 1-cycles `Σ tᵢ Cᵢ` on curves over `S` by the cycles pairing to zero with every line-bundle
class: it is the right numerical quotient (`TauCeti.RightNumericalQuotient`) of the intersection
pairing between `N¹(X/S)` and 1-cycles. The descended pairing `N¹(X/S) × N₁(X/S) ⟶ ℝ` therefore
separates the points of `N₁(X/S)`, and the class map from 1-cycles onto `N₁(X/S)` has kernel the
right radical of the cycle pairing. The *cone of curves* `NE(X/S) ⊆ N₁(X/S)` is the convex cone
of nonnegative combinations `Σ tᵢ [Cᵢ]` of classes of curves over `S`.

A class is nef on every fibre of `f` over a closed point of `S` exactly when it pairs
nonnegatively with `NE(X/S)`. In particular a relatively nef class pairs nonnegatively with the
cone of curves, and conversely when every point of `S` is closed, for instance when `S` is the
spectrum of a field. For a proper scheme `X` over a field `k`, a class is therefore nef exactly
when it pairs nonnegatively with `NE(X/k)`.

## Main declarations

* `LineBundleClass.RelCurve f`: the curves over `S`, integral closed curves in fibres of `f` over
  closed points, with `LineBundleClass.RelCurve.degree` their degree pairing with `N¹(X/S)`;
* `LineBundleClass.relCyclePairing f`: the pairing of `N¹(X/S)` with real 1-cycles;
* `LineBundleClass.RelRealCurveClasses f`: the space `N₁(X/S)`, its right numerical quotient,
  with the class `LineBundleClass.relCycleClass` of a real 1-cycle and the class
  `LineBundleClass.relCurveClass` of a curve;
* `LineBundleClass.relCurvePairing f`: the descended pairing `N¹(X/S) × N₁(X/S) ⟶ ℝ`;
* `LineBundleClass.span_range_relCurveClass`: the classes of curves span `N₁(X/S)`;
* `LineBundleClass.relCycleClass_eq_zero_iff`: a 1-cycle is numerically trivial exactly when it
  pairs to zero with every line bundle;
* `LineBundleClass.relCurveCone f`: the cone of curves `NE(X/S)`, with
  `LineBundleClass.mem_relCurveCone_iff` describing its elements as nonnegative combinations of
  curve classes;
* `LineBundleClass.forall_isClosed_isNef_iff_forall_relCurvePairing_nonneg`: nefness on the
  fibres over closed points is nonnegativity on `NE(X/S)`, with the consequences
  `LineBundleClass.IsRelNef.relCurvePairing_nonneg` and, when the points of `S` are closed,
  `LineBundleClass.isRelNef_iff_forall_relCurvePairing_nonneg`;
* `LineBundleClass.isNef_iff_forall_relCurvePairing_nonneg`: over a field, the nef classes are
  those nonnegative on the cone of curves;
* `N₁(S/S)` is subsingleton, since `Num(S/S)` is subsingleton.

## References

* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), §2.5, before Remark 2.22: the spaces
  `N₁(X/S)` and the cone `NE(X/S)`.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Section 1.4.C: numerical classes of curves and the cone of curves.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A **curve over `S`** for a morphism `f : X ⟶ S`: an integral closed curve `C` in the
scheme-theoretic fibre `X_s` of `f` over a closed point `s` of `S`, viewed as a scheme over the
residue field `κ(s)` through the fibre. These are the curves whose numerical classes span
`N₁(X/S)`. The closed subscheme is specified by its ideal sheaf in the fibre. -/
@[ext]
structure RelCurve where
  /-- The closed point of `S` under the curve. -/
  point : S
  /-- The point under the curve is closed. -/
  isClosed_point : IsClosed ({point} : Set S)
  /-- The defining ideal sheaf of the curve in the fibre. -/
  ideal : (f.fiber point).IdealSheafData
  [isIntegral : IsIntegral ideal.subscheme]
  /-- The curve has dimension one. -/
  dim_eq : topologicalKrullDim ideal.subscheme = 1

namespace RelCurve

attribute [instance] isIntegral

variable {f}

/-- A closed immersion of an integral curve into a fibre over a closed point determines a
relative curve through the defining ideal sheaf of its image. -/
def ofClosedImmersion {s : S} (hs : IsClosed ({s} : Set S)) {C : Scheme.{u}}
    [IsIntegral C] (i : C ⟶ f.fiber s) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1) : RelCurve f where
  point := s
  isClosed_point := hs
  ideal := i.ker
  isIntegral := IsIntegral.of_isIso i.toImage
  dim_eq := i.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans hC

/-- Two closed immersions into the same fibre give the same curve exactly when their defining
ideal sheaves agree. -/
@[simp]
theorem ofClosedImmersion_eq_iff {s : S} (hs : IsClosed ({s} : Set S)) {C D : Scheme.{u}}
    [IsIntegral C] [IsIntegral D] (i : C ⟶ f.fiber s) (j : D ⟶ f.fiber s)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hC : topologicalKrullDim C = 1) (hD : topologicalKrullDim D = 1) :
    ofClosedImmersion hs i hC = ofClosedImmersion hs j hD ↔ i.ker = j.ker := by
  simp [ofClosedImmersion]

/-- The curve is a scheme over the residue field via its inclusion into the fibre. -/
instance (γ : RelCurve f) : γ.ideal.subscheme.Over (Spec (.of (S.residueField γ.point))) := by
  letI := f.fiberOverSpecResidueField γ.point
  exact γ.ideal.instOverSubscheme

/-- The structure morphism of a curve over `S` to the spectrum of the residue field is its
inclusion into the fibre followed by the fibre's structure morphism. -/
theorem over_eq (γ : RelCurve f) :
    γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point)) =
      γ.ideal.subschemeι ≫ f.fiberToSpecResidueField γ.point :=
  -- Definitionally equal by unfolding the `Over` instance above,
  -- `Scheme.IdealSheafData.instOverSubscheme`, and `Scheme.Hom.fiberOverSpecResidueField`.
  rfl

variable [IsProper f]

/-- A curve over `S` is proper over the residue field of its point, as a closed subscheme of a
fibre of the proper morphism `f`. -/
instance (γ : RelCurve f) :
    IsProper (γ.ideal.subscheme ↘ Spec (.of (S.residueField γ.point))) := by
  rw [γ.over_eq]
  infer_instance

/-- A curve over `S` is a proper integral curve over the residue field of its point. -/
instance (γ : RelCurve f) : γ.ideal.subscheme.IsCurveOver (S.residueField γ.point) :=
  Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, γ.dim_eq⟩

/-- The **degree** `α ↦ (α · C)` of real relative numerical classes on a curve `C` over `S`: the
real-linear extension of the intersection number over `κ(s)` with `C` of the restriction of a
class to the fibre `X_s`. -/
def degree (γ : RelCurve f) : Module.Dual ℝ (RelRealNumericalClasses f) :=
  relNumericalIntersectionNumberBaseChange γ.over_eq γ.dim_eq ℝ

/-- The degree of `r ⊗ [a]` on a curve `C` over `S` is `r` times the intersection number of the
pullback of `a` to the fibre with `C`. -/
@[simp]
theorem degree_tmul (γ : RelCurve f) (r : ℝ) (a : LineBundleClass X) :
    γ.degree (r ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) =
      r * intersectionNumber (S.residueField γ.point) γ.ideal.subschemeι
        (pullback (f.fiberι γ.point) a) := by
  rw [degree, relNumericalIntersectionNumberBaseChange_tmul, relNumericalIntersectionNumberHom_mk]

/-- The degree on the closed subscheme represented by `i` can be computed on its source. -/
theorem degree_ofClosedImmersion_tmul {s : S} (hs : IsClosed ({s} : Set S)) {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))] (i : C ⟶ f.fiber s)
    [IsClosedImmersion i]
    (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
    (hC : topologicalKrullDim C = 1) (r : ℝ) (a : LineBundleClass X) :
    (ofClosedImmersion hs i hC).degree
        (r ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) =
      r * intersectionNumber (S.residueField s) i (pullback (f.fiberι s) a) := by
  rw [degree_tmul]
  let := f.fiberOverSpecResidueField s
  have he : i.toImage ≫ (i.ker.subscheme ↘ Spec (.of (S.residueField s))) =
      C ↘ Spec (.of (S.residueField s)) := by
    have hover : i.ker.subscheme ↘ Spec (.of (S.residueField s)) =
        i.ker.subschemeι ≫ f.fiberToSpecResidueField s :=
      (ofClosedImmersion hs i hC).over_eq
    rw [hover, ← Scheme.Hom.imageι, i.toImage_imageι_assoc, hi]
  have h := intersectionNumber_comp_of_isIso (ι := i.imageι) i.toImage he
    (pullback (f.fiberι s) a)
  rw [i.toImage_imageι] at h
  exact congrArg (fun n : ℤ ↦ r * (n : ℝ)) h.symm

end RelCurve

variable [IsProper f] {f}

section Cycles

variable (f) in
/-- The intersection pairing `N¹(X/S) × Z₁(X/S)_ℝ ⟶ ℝ` of real numerical classes with real
1-cycles `Σ tᵢ Cᵢ` on curves over `S`, written as finitely supported real coefficients on curves:
`(α, Σ tᵢ Cᵢ) ↦ Σ tᵢ (α · Cᵢ)`. -/
def relCyclePairing : RelRealNumericalClasses f →ₗ[ℝ] (RelCurve f →₀ ℝ) →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (RelCurve.degree (f := f))).flip

/-- The pairing of `α` with the 1-cycle `t C` is `t (α · C)`. -/
@[simp]
theorem relCyclePairing_single (α : RelRealNumericalClasses f) (γ : RelCurve f) (t : ℝ) :
    relCyclePairing f α (Finsupp.single γ t) = t * γ.degree α := by
  simp [relCyclePairing]

/-- The pairing of `α` with a 1-cycle `Σ tᵢ Cᵢ` is `Σ tᵢ (α · Cᵢ)`. -/
theorem relCyclePairing_eq_sum (α : RelRealNumericalClasses f) (c : RelCurve f →₀ ℝ) :
    relCyclePairing f α c = c.sum fun γ t ↦ t * γ.degree α := by
  simp [relCyclePairing, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]

end Cycles

variable (f) in
/-- The space **`N₁(X/S)`** of numerical classes of real 1-cycles over `S`: the quotient of the
real 1-cycles by the cycles pairing to zero with every class of `N¹(X/S) = ℝ ⊗ Num(X/S)`, that
is, the right numerical quotient of `LineBundleClass.relCyclePairing`. -/
abbrev RelRealCurveClasses :=
  RightNumericalQuotient (relCyclePairing f)

variable (f) in
/-- The class map `Z₁(X/S)_ℝ ⟶ N₁(X/S)` from real 1-cycles `Σ tᵢ Cᵢ` to their numerical classes.
It is surjective (`TauCeti.rightNumericalQuotientMk_surjective`) with kernel the right radical
of the cycle pairing (`TauCeti.ker_rightNumericalQuotientMk`). -/
abbrev relCycleClass : (RelCurve f →₀ ℝ) →ₗ[ℝ] RelRealCurveClasses f :=
  rightNumericalQuotientMk (relCyclePairing f)

variable (f) in
/-- The intersection pairing `N¹(X/S) × N₁(X/S) ⟶ ℝ`, `(α, z) ↦ α · z`, descended from the cycle
pairing. It separates the points of `N₁(X/S)`
(`TauCeti.rightNumericalPairing_separatingRight`). -/
abbrev relCurvePairing : RelRealNumericalClasses f →ₗ[ℝ] RelRealCurveClasses f →ₗ[ℝ] ℝ :=
  rightNumericalPairing (relCyclePairing f)

/-- The numerical class `[C] ∈ N₁(X/S)` of a curve `C` over `S`. -/
def relCurveClass (γ : RelCurve f) : RelRealCurveClasses f :=
  relCycleClass f (Finsupp.single γ 1)

/-- The class of the 1-cycle `t C` is `t [C]`. -/
@[simp]
theorem relCycleClass_single (γ : RelCurve f) (t : ℝ) :
    relCycleClass f (Finsupp.single γ t) = t • relCurveClass γ := by
  rw [relCurveClass, ← map_smul, Finsupp.smul_single_one]

variable (f) in
/-- The class map on 1-cycles is the linear extension of the classes of curves. -/
theorem linearCombination_relCurveClass :
    Finsupp.linearCombination ℝ (relCurveClass (f := f)) = relCycleClass f :=
  Finsupp.lhom_ext fun γ t ↦ by rw [Finsupp.linearCombination_single, relCycleClass_single]

/-- The class of a 1-cycle `Σ tᵢ Cᵢ` is `Σ tᵢ [Cᵢ]`. -/
theorem relCycleClass_apply (c : RelCurve f →₀ ℝ) :
    relCycleClass f c = c.sum fun γ t ↦ t • relCurveClass γ := by
  rw [← linearCombination_relCurveClass, Finsupp.linearCombination_apply]

/-- The pairing of `α` with the class of a curve `C` is the degree `(α · C)`. -/
@[simp]
theorem relCurvePairing_relCurveClass (α : RelRealNumericalClasses f) (γ : RelCurve f) :
    relCurvePairing f α (relCurveClass γ) = γ.degree α := by
  rw [relCurveClass, rightNumericalPairing_mk, relCyclePairing_single, one_mul]

variable (f) in
/-- **The classes of curves span `N₁(X/S)`.** -/
theorem span_range_relCurveClass :
    Submodule.span ℝ (Set.range (relCurveClass (f := f))) = ⊤ := by
  rw [span_range_eq_top_iff_surjective_finsuppLinearCombination, linearCombination_relCurveClass]
  exact rightNumericalQuotientMk_surjective _

/-- A real 1-cycle has class zero in `N₁(X/S)` exactly when it pairs to zero with the class of
every line bundle on `X`, as these classes span `N¹(X/S)`. -/
theorem relCycleClass_eq_zero_iff (c : RelCurve f →₀ ℝ) :
    relCycleClass f c = 0 ↔ ∀ a : LineBundleClass X, relCyclePairing f
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) c =
        0 := by
  rw [rightNumericalQuotientMk_eq_zero_iff, mem_rightRadical_iff]
  refine ⟨fun h a ↦ h _, fun h ↦ ?_⟩
  have he : (relCyclePairing f).flip c = 0 := by
    apply LinearMap.ext_one_tmul
    intro x
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    rw [← ofMul_toMul x, ← ha]
    exact h a
  exact LinearMap.congr_fun he

/-- `N₁(S/S)` is trivial: the pairing separates `N₁(S/S)`, and `N¹(S/S)` is trivial. -/
instance : Subsingleton (RelRealCurveClasses (𝟙 S)) :=
  ⟨fun z w ↦ sub_eq_zero.mp <| rightNumericalPairing_separatingRight _ _ fun α ↦ by
    rw [Subsingleton.elim α 0, map_zero, LinearMap.zero_apply]⟩

section Cone

variable (f) in
/-- The **cone of curves** `NE(X/S) ⊆ N₁(X/S)`: the convex cone of nonnegative real combinations
`Σ tᵢ [Cᵢ]` of classes of curves over `S`. -/
def relCurveCone : PointedCone ℝ (RelRealCurveClasses f) :=
  PointedCone.hull ℝ (Set.range relCurveClass)

/-- The class of a curve over `S` lies in the cone of curves. -/
theorem relCurveClass_mem_relCurveCone (γ : RelCurve f) : relCurveClass γ ∈ relCurveCone f :=
  PointedCone.subset_hull ⟨γ, rfl⟩

/-- The elements of the cone of curves are the classes of the effective real 1-cycles
`Σ tᵢ Cᵢ`, `tᵢ ≥ 0`. -/
theorem mem_relCurveCone_iff {z : RelRealCurveClasses f} :
    z ∈ relCurveCone f ↔ ∃ c : RelCurve f →₀ ℝ, (∀ γ, 0 ≤ c γ) ∧ relCycleClass f c = z := by
  rw [relCurveCone, ← Set.image_univ, PointedCone.mem_hull_image_iff_linearCombination,
    linearCombination_relCurveClass]
  simp only [Finsupp.supported_univ, Submodule.mem_top, true_and]

/-- A class of `N¹(X/S)` is nonnegative on the cone of curves exactly when it has nonnegative
degree on every curve over `S`. -/
theorem forall_relCurvePairing_nonneg_iff (α : RelRealNumericalClasses f) :
    (∀ z ∈ relCurveCone f, 0 ≤ relCurvePairing f α z) ↔ ∀ γ : RelCurve f, 0 ≤ γ.degree α := by
  have h := PointedCone.dual_hull (p := (relCurvePairing f).flip)
    (s := Set.range (relCurveClass (f := f)))
  rw [← relCurveCone, SetLike.ext_iff] at h
  simpa only [PointedCone.mem_dual, SetLike.mem_coe, LinearMap.flip_apply, Set.forall_mem_range,
    relCurvePairing_relCurveClass] using h α

end Cone

section Nef

variable (f) in
/-- **Nefness on the fibres over closed points is nonnegativity on the cone of curves**: a class
is nef on every fibre `X_s` over a closed point `s` of `S` exactly when it pairs nonnegatively
with `NE(X/S)`, since every integral curve in such a fibre is a curve over `S`. -/
theorem forall_isClosed_isNef_iff_forall_relCurvePairing_nonneg (a : LineBundleClass X) :
    (∀ s : S, IsClosed ({s} : Set S) →
      IsNef (S.residueField s) (f.fiberToSpecResidueField s) (pullback (f.fiberι s) a)) ↔
    ∀ z ∈ relCurveCone f, 0 ≤ relCurvePairing f
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) z := by
  rw [forall_relCurvePairing_nonneg_iff]
  refine ⟨fun ha γ ↦ ?_, fun h s hs ↦ (isNef_iff _ _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_⟩
  · rw [RelCurve.degree_tmul, one_mul]
    exact_mod_cast (ha γ.point γ.isClosed_point).intersectionNumber_nonneg
      γ.ideal.subschemeι γ.over_eq γ.dim_eq
  · have hγ := h (RelCurve.ofClosedImmersion hs i hC)
    rw [RelCurve.degree_ofClosedImmersion_tmul _ _ hi, one_mul] at hγ
    exact_mod_cast hγ

/-- **A relatively nef class is nonnegative on the cone of curves**: its degree on every curve
over a closed point of `S` is nonnegative. -/
theorem IsRelNef.relCurvePairing_nonneg {a : LineBundleClass X} (ha : IsRelNef f a)
    {z : RelRealCurveClasses f} (hz : z ∈ relCurveCone f) :
    0 ≤ relCurvePairing f
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) z :=
  (forall_isClosed_isNef_iff_forall_relCurvePairing_nonneg f a).mp
    (fun s _ ↦ (isRelNef_iff f a).mp ha s) z hz

variable (f) in
/-- **Relative nefness is nonnegativity on the cone of curves** when every point of `S` is
closed: then every integral curve in a fibre of `f` is a curve over `S`. -/
theorem isRelNef_iff_forall_relCurvePairing_nonneg [T1Space S] (a : LineBundleClass X) :
    IsRelNef f a ↔ ∀ z ∈ relCurveCone f, 0 ≤ relCurvePairing f
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f)) z := by
  rw [isRelNef_iff, ← forall_isClosed_isNef_iff_forall_relCurvePairing_nonneg]
  exact ⟨fun h s _ ↦ h s, fun h s ↦ h s isClosed_singleton⟩

/-- **Nefness over a field is nonnegativity on the cone of curves**: a class on a proper scheme
`X` over a field `k` is nef exactly when it pairs nonnegatively with `NE(X/k)`. -/
theorem isNef_iff_forall_relCurvePairing_nonneg {k : Type u} [Field k] (x : X ⟶ Spec (.of k))
    [IsProper x] (a : LineBundleClass X) :
    IsNef k x a ↔ ∀ z ∈ relCurveCone x, 0 ≤ relCurvePairing x
      ((1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses x)) z := by
  rw [← isRelNef_iff_isNef, isRelNef_iff_forall_relCurvePairing_nonneg]

end Nef

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
