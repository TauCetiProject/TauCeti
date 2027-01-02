/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component

/-!
# Points of the Picard components over a field with a rational point

Let `f : X ⟶ S` be a morphism of schemes whose degree-`d` Picard component `Picᵈ_{X/S}` is
represented by `picardComponent f d`, and let `g : Spec k ⟶ S` be a point with values in a field
`k` whose fibre `X_k = Spec k ×_S X` is integral, universally closed and quasi-separated over `k`
and has a `k`-rational point `σ`. Then the `k`-points of `Picᵈ_{X/S}`, the morphisms
`Spec k ⟶ picardComponent f d` over `S`, are exactly the line-bundle classes of degree `d` on the
curve `X_k` (`TauCeti.AlgebraicGeometry.picardComponentEquivOfSection`).

Indeed a `k`-point of `Picᵈ_{X/S}` is a section of the relative Picard fppf sheaf over `g` of
degree `d` on the geometric fibres. With the rational point `σ`, the sections of the relative
Picard sheaf over `g` are the line-bundle classes on `X_k`
(`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`), and such a class has
degree `d` on the geometric fibres exactly when its Euler-characteristic degree over `k` is `d`
(`relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq`).

For a smooth proper geometrically connected family of curves the comparison respects the group
structures: the `k`-points of the group scheme `Pic⁰_{X/S}` form, under tensor product, the
group of degree-zero line-bundle classes on `X_k`
(`TauCeti.AlgebraicGeometry.picardComponentZeroToLineBundleClassOfSection`, injective with range
the classes of degree zero), and the action of `Pic⁰_{X/S}` on `Picᵈ_{X/S}` is tensor product of
line-bundle classes (`TauCeti.AlgebraicGeometry.coe_picardComponentEquivOfSection_smul`). So a
representing scheme of `Pic⁰_{X/S}`, such as a Jacobian, has as `k`-points the degree-zero divisor
classes of `X_k` over every field `k` where the curve has a rational point, even though `X` itself
need not have one. Without the rational point the comparison fails: a `k`-point of `Picᵈ_{X/S}`
need not be the class of a line bundle on `X_k`; for the pointless real conic, `Pic¹_{X/ℝ}` has an
`ℝ`-point while every line bundle on `X` has even degree.

## Main declarations

* `TauCeti.AlgebraicGeometry.picardComponentEquivOfSection`: the `k`-points of `Picᵈ_{X/S}` are
  the line-bundle classes of degree `d` on `X_k`;
* `TauCeti.AlgebraicGeometry.picardComponentIdEquivOfSection`: the `k`-points of `Picᵈ_{X/k}`, for
  an integral scheme `X` over `k` with a rational point, are the line-bundle classes of degree `d`
  on `X` itself;
* `TauCeti.AlgebraicGeometry.picardComponentZeroToLineBundleClassOfSection`: the injective group
  homomorphism from the `k`-points of `Pic⁰_{X/S}` to `Pic(X_k)`, whose range is the degree-zero
  classes (`TauCeti.AlgebraicGeometry.mem_range_picardComponentZeroToLineBundleClassOfSection_iff`);
* `TauCeti.AlgebraicGeometry.picardComponentZeroIdAddEquiv`: the group of `k`-points of
  `Pic⁰_{X/k}`, for an integral curve `X` over `k` with a rational point, is `Pic⁰ X`;
* `TauCeti.AlgebraicGeometry.coe_picardComponentEquivOfSection_smul`: the comparison carries the
  action of `Pic⁰_{X/S}` on `Picᵈ_{X/S}` to tensor product of line-bundle classes.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984), Theorem 1.1, and
  *Abelian varieties* (2008), Part III, Theorem 1.6, for the Jacobian as the representing object
  of the degree-zero divisor classes over every field where the curve has a rational point.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2.
-/

public section

open CategoryTheory Limits Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
  (σ : Spec (.of k) ⟶ pullback g f) (hσ : σ ≫ pullback.fst g f = 𝟙 _)

/-! ### The points of `Picᵈ` -/

section Degree

variable [UniversallyClosed (pullback.fst g f)] [QuasiSeparated (pullback.fst g f)]

/-- A line-bundle class on the fibre `X_k` lies in `Picᵈ_{X/S}` at `g` exactly when its
Euler-characteristic degree over `k` is `d`: the fibre is quasi-compact and quasi-separated. -/
private lemma toFppfSheaf_mk_mem_iff (d : ℤ) (a : LineBundleClass (pullback g f)) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f _ a) ∈
        (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk g)) ↔
      letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
      a.eulerDegree k = d := by
  have : CompactSpace ↥(pullback g f) :=
    (quasiCompact_iff_compactSpace (pullback.fst g f)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
  exact relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
    f g a

variable [IsIntegral (pullback g f)]

variable (d : ℤ) [HasPicardComponent f d]

/-- **The `k`-points of `Picᵈ` over a field with a rational point.** Let `g : Spec k ⟶ S` be a
point with values in a field whose fibre `X_k = Spec k ×_S X` is integral, universally closed and
quasi-separated over `k` and has a `k`-rational point `σ`. If the degree-`d` component
`Picᵈ_{X/S}` is represented by `picardComponent f d`, then the `k`-points of
`picardComponent f d` over `S` are the line-bundle classes on `X_k` of degree `d` over `k`. A
point goes to the line-bundle class of the section of the Picard sheaf that it represents
(`relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection`). -/
def picardComponentEquivOfSection :
    (Over.mk g ⟶ picardComponent f d) ≃
      {a : LineBundleClass (pullback g f) //
        letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
        a.eulerDegree k = d} where
  toFun φ := ⟨relativePicardFppfSheafObjMulEquivOfSection f g σ hσ
      (.ofAdd ((picardComponentRepresentableBy f d).homEquiv φ).val), by
    rw [← toFppfSheaf_mk_mem_iff f g d,
      relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection]
    exact ((picardComponentRepresentableBy f d).homEquiv φ).prop⟩
  invFun a := (picardComponentRepresentableBy f d).homEquiv.symm
    ⟨_, (toFppfSheaf_mk_mem_iff f g d a.val).2 a.prop⟩
  left_inv φ := by
    refine (picardComponentRepresentableBy f d).homEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext
      (relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection f g σ hσ _)
  right_inv a := by
    refine Subtype.ext ?_
    simp only [Equiv.apply_symm_apply]
    rw [← relativePicardFppfSheafObjMulEquivOfSection_symm_apply f g σ hσ,
      MulEquiv.apply_symm_apply]

/-- `picardComponentEquivOfSection` reads a `k`-point of `Picᵈ_{X/S}` on `X_k` through the
identification `relativePicardFppfSheafObjMulEquivOfSection` of the sections of the Picard sheaf
over `g` with `Pic(X_k)`. -/
lemma coe_picardComponentEquivOfSection_apply (φ : Over.mk g ⟶ picardComponent f d) :
    (picardComponentEquivOfSection f g σ hσ d φ).val =
      relativePicardFppfSheafObjMulEquivOfSection f g σ hσ
        (.ofAdd ((picardComponentRepresentableBy f d).homEquiv φ).val) :=
  (rfl)

/-- `picardComponentEquivOfSection` sends a `k`-point of `Picᵈ_{X/S}` to a line-bundle class on
`X_k` whose section of the Picard sheaf is the one the point represents. -/
@[simp]
lemma relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection
    (φ : Over.mk g ⟶ picardComponent f d) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f
        (op (Over.mk g)) (picardComponentEquivOfSection f g σ hσ d φ).val) =
      ((picardComponentRepresentableBy f d).homEquiv φ).val := by
  rw [coe_picardComponentEquivOfSection_apply,
    relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection, toAdd_ofAdd]

-- Not `@[simp]`, like the other `(picardComponentRepresentableBy f d).homEquiv` lemmas in
-- `ComponentTorsor/Basic.lean`: `simp` rewrites the type of the sections of `Picᵈ_{X/S}` by
-- `Subfunctor.toFunctor_obj` and `Functor.comp_obj`, after which the left-hand side no longer
-- matches.
/-- The `k`-point of `Picᵈ_{X/S}` corresponding to a line-bundle class of degree `d` on `X_k`
under `picardComponentEquivOfSection` represents its class in the Picard sheaf. -/
lemma picardComponentRepresentableBy_homEquiv_picardComponentEquivOfSection_symm_val
    (a : {a : LineBundleClass (pullback g f) //
      letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
      a.eulerDegree k = d}) :
    ((picardComponentRepresentableBy f d).homEquiv
        ((picardComponentEquivOfSection f g σ hσ d).symm a)).val =
      (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) a.val) := by
  rw [← relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection f g σ hσ d,
    Equiv.apply_symm_apply]

end Degree

/-! ### The points of `Picᵈ` of a pointed scheme over a field -/

section IdentityDegree

variable [X.Over (Spec (.of k))] {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
  [UniversallyClosed (X ↘ Spec (.of k))] [QuasiSeparated (X ↘ Spec (.of k))] [IsIntegral X]
  (d : ℤ) [HasPicardComponent (X ↘ Spec (.of k)) d]

/-- **The rational points of `Picᵈ` of a pointed integral scheme over `k`.** If `X` is an integral
scheme over `k` with a rational point `x₀`, the `k`-points of its degree-`d` Picard component are
the line-bundle classes of degree `d` on `X` itself. -/
def picardComponentIdEquivOfSection :
    (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d) ≃
      {a : LineBundleClass X // a.eulerDegree k = d} :=
  let E := Equiv.ofBijective _
    (picardSheafPoints.ofLineBundleClass_bijective_of_section (X ↘ Spec (.of k)) x₀ hx₀)
  { toFun := fun φ ↦
      ⟨(E.symm
        ((picardComponentRepresentableBy (X ↘ Spec (.of k)) d).homEquiv φ).val).toMul, by
        rw [← picardSheafPoints.ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff,
          ofMul_toMul]
        exact (E.apply_symm_apply _).symm ▸
          ((picardComponentRepresentableBy (X ↘ Spec (.of k)) d).homEquiv φ).prop⟩
    invFun := fun a ↦
      (picardComponentRepresentableBy (X ↘ Spec (.of k)) d).homEquiv.symm
        ⟨picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k)) (.ofMul a.val),
          (picardSheafPoints.ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff
            a.val).2 a.prop⟩
    left_inv := fun φ ↦ by
      refine (picardComponentRepresentableBy (X ↘ Spec (.of k)) d).homEquiv.injective ?_
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (E.apply_symm_apply _)
    right_inv := fun a ↦ by
      refine Subtype.ext ?_
      simp only [Equiv.apply_symm_apply]
      exact congrArg Additive.toMul (E.symm_apply_apply (.ofMul a.val)) }

/-- The line-bundle class `picardComponentIdEquivOfSection hx₀ d φ` gives the section of the
relative Picard sheaf represented by `φ`. -/
@[simp]
theorem ofLineBundleClass_picardComponentIdEquivOfSection
    (φ : Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d) :
    picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k))
        (.ofMul (picardComponentIdEquivOfSection hx₀ d φ).val) =
      ((picardComponentRepresentableBy (X ↘ Spec (.of k)) d).homEquiv φ).val :=
  let E := Equiv.ofBijective _
    (picardSheafPoints.ofLineBundleClass_bijective_of_section (X ↘ Spec (.of k)) x₀ hx₀)
  E.apply_symm_apply _

/-- The point associated to a degree-`d` line-bundle class represents that class in the relative
Picard sheaf. -/
theorem picardComponentRepresentableBy_homEquiv_picardComponentIdEquivOfSection_symm_val
    (a : {a : LineBundleClass X // a.eulerDegree k = d}) :
    ((picardComponentRepresentableBy (X ↘ Spec (.of k)) d).homEquiv
        ((picardComponentIdEquivOfSection hx₀ d).symm a)).val =
      picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k)) (.ofMul a.val) := by
  exact congrArg Subtype.val
    ((picardComponentRepresentableBy (X ↘ Spec (.of k)) d).homEquiv.apply_symm_apply
      ⟨picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k)) (.ofMul a.val),
        (picardSheafPoints.ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff
          a.val).2 a.prop⟩)

end IdentityDegree

/-! ### The group of points of `Pic⁰` and its action on the points of `Picᵈ` -/

section Group

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

/-- **The `k`-points of `Pic⁰` over a field with a rational point form a group of line-bundle
classes.** For a smooth proper geometrically connected family of curves `f` whose `Pic⁰_{X/S}` is
represented by `picardComponent f 0`, and a point `g : Spec k ⟶ S` with values in a field whose
fibre `X_k` has a `k`-rational point `σ`, sending a `k`-point of `Pic⁰_{X/S}` to its line-bundle
class (`picardComponentEquivOfSection`) is a group homomorphism to `Pic(X_k)`. It is injective
(`picardComponentZeroToLineBundleClassOfSection_injective`), with range the classes of degree zero
(`mem_range_picardComponentZeroToLineBundleClassOfSection_iff`). -/
def picardComponentZeroToLineBundleClassOfSection :
    (Over.mk g ⟶ picardComponent f 0) →* LineBundleClass (pullback g f) where
  toFun φ := (picardComponentEquivOfSection f g σ hσ 0 φ).val
  map_one' := by
    rw [coe_picardComponentEquivOfSection_apply, picardComponentRepresentableBy_homEquiv_one_val,
      ofAdd_zero, map_one]
  map_mul' φ ψ := by
    simp only [coe_picardComponentEquivOfSection_apply,
      picardComponentRepresentableBy_homEquiv_mul_val, ofAdd_add]
    exact map_mul _ _ _

/-- `picardComponentZeroToLineBundleClassOfSection` is `picardComponentEquivOfSection` in degree
zero. -/
@[simp]
lemma picardComponentZeroToLineBundleClassOfSection_apply (φ : Over.mk g ⟶ picardComponent f 0) :
    picardComponentZeroToLineBundleClassOfSection f g σ hσ φ =
      (picardComponentEquivOfSection f g σ hσ 0 φ).val :=
  (rfl)

/-- The `k`-points of `Pic⁰_{X/S}` embed in `Pic(X_k)`. -/
theorem picardComponentZeroToLineBundleClassOfSection_injective :
    Function.Injective (picardComponentZeroToLineBundleClassOfSection f g σ hσ) := fun _ _ h ↦
  (picardComponentEquivOfSection f g σ hσ 0).injective (Subtype.ext h)

/-- The line-bundle classes on `X_k` coming from `k`-points of `Pic⁰_{X/S}` are exactly the
classes of degree zero. -/
theorem mem_range_picardComponentZeroToLineBundleClassOfSection_iff
    (a : LineBundleClass (pullback g f)) :
    a ∈ (picardComponentZeroToLineBundleClassOfSection f g σ hσ).range ↔
      letI : (pullback g f).Over (Spec (.of k)) := ⟨pullback.fst g f⟩
      a.eulerDegree k = 0 := by
  refine ⟨?_, fun h ↦ ⟨(picardComponentEquivOfSection f g σ hσ 0).symm ⟨a, h⟩, ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    exact (picardComponentEquivOfSection f g σ hσ 0 φ).prop
  · rw [picardComponentZeroToLineBundleClassOfSection_apply, Equiv.apply_symm_apply]

variable (d : ℤ) [HasPicardComponent f d]

/-- **The action of `Pic⁰` on `Picᵈ` is tensor product of line-bundle classes.** Under
`picardComponentEquivOfSection`, the action of a `k`-point `m` of `Pic⁰_{X/S}` on a `k`-point `x`
of `Picᵈ_{X/S}` is the tensor product of their line-bundle classes on `X_k`. -/
theorem coe_picardComponentEquivOfSection_smul (m : Over.mk g ⟶ picardComponent f 0)
    (x : Over.mk g ⟶ picardComponent f d) :
    (picardComponentEquivOfSection f g σ hσ d (m • x)).val =
      picardComponentZeroToLineBundleClassOfSection f g σ hσ m *
        (picardComponentEquivOfSection f g σ hσ d x).val := by
  simp only [picardComponentZeroToLineBundleClassOfSection_apply,
    coe_picardComponentEquivOfSection_apply, picardComponentRepresentableBy_homEquiv_smul_val,
    ofAdd_add]
  exact map_mul _ _ _

section IdentityGroup

variable [X.Over (Spec (.of k))] {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] [HasPicardComponent (X ↘ Spec (.of k)) 0]
  [IsIntegral X] [Fact (∀ y : X, Order.coheight y ≤ 1)]

/-- **The rational points of `Pic⁰` of a pointed curve form the group `Pic⁰ X`.** Let `X` be a
smooth proper geometrically connected integral curve over `k` with a rational point `x₀`, whose
degree-zero Picard component is represented by `picardComponent (X ↘ Spec k) 0`. Sending a
`k`-point of this component to its line-bundle class on `X`
(`picardComponentIdEquivOfSection`) is an isomorphism of groups onto `Pic⁰ X`. -/
def picardComponentZeroIdAddEquiv :
    Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0) ≃+
      LineBundleClass.picZero k X where
  toFun φ := ⟨Additive.ofMul (picardComponentIdEquivOfSection hx₀ 0 φ.toMul).val,
    (LineBundleClass.mem_picZero_iff k).2 (picardComponentIdEquivOfSection hx₀ 0 φ.toMul).property⟩
  invFun a := Additive.ofMul ((picardComponentIdEquivOfSection hx₀ 0).symm
    ⟨a.val.toMul, (LineBundleClass.mem_picZero_iff k).1 a.property⟩)
  left_inv φ := by simp
  right_inv a := by
    apply Subtype.ext
    simp
  map_add' φ ψ := by
    apply Subtype.ext
    apply picardSheafPoints.ofLineBundleClass_injective (X ↘ Spec (.of k))
    -- Addition in `Additive` is the product of the underlying monoids.
    change picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k))
        (.ofMul (picardComponentIdEquivOfSection hx₀ 0 (φ.toMul * ψ.toMul)).val) =
      picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k))
        (.ofMul (picardComponentIdEquivOfSection hx₀ 0 φ.toMul).val +
          .ofMul (picardComponentIdEquivOfSection hx₀ 0 ψ.toMul).val)
    rw [map_add, ofLineBundleClass_picardComponentIdEquivOfSection,
      ofLineBundleClass_picardComponentIdEquivOfSection,
      ofLineBundleClass_picardComponentIdEquivOfSection,
      picardComponentRepresentableBy_homEquiv_mul_val]
    -- Addition in `picardSheafPoints` at the identity point is definitionally
    -- the section addition used by `picardComponentRepresentableBy_homEquiv_mul_val`.
    rfl

/-- `picardComponentZeroIdAddEquiv` sends a rational point to the line-bundle class given by
`picardComponentIdEquivOfSection`. -/
@[simp]
theorem coe_picardComponentZeroIdAddEquiv
    (φ : Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0)) :
    (picardComponentZeroIdAddEquiv hx₀ φ : Additive (LineBundleClass X)).toMul =
      (picardComponentIdEquivOfSection hx₀ 0 φ.toMul).val :=
  (rfl)

end IdentityGroup

end Group

end

end TauCeti.AlgebraicGeometry
