/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Degree
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.FieldValued

/-!
# The Abel–Jacobi maps land in `Pic⁰`

Let `f : X ⟶ S` be a smooth proper morphism of relative dimension one with geometrically
connected fibres. A relative effective Cartier divisor `D` on `X_T = T ×_S X` restricts, over a
point `ξ : Spec Ω ⟶ T` with values in a field, to an effective Cartier divisor `D_ξ` on the fibre,
which is a connected smooth proper curve over `Ω`; the line bundle `𝒪(D)` restricts to `𝒪(D_ξ)`,
whose degree is the rank of `D_ξ` over `Ω`
(`Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth`).
Since the rank of `D` is preserved by base change, the fibre degree of the Abel map `D ↦ 𝒪(D)` at
`ξ` is the rank of `D` at the image of `ξ` (`relativePicardFiberDegree_abelMap_app`), and it is `d`
for a divisor in `Div^d_{X/S}`.

Consequently, for a section `x₀`, the Abel–Jacobi map of degree `d`, `D ↦ 𝒪(D - d • x₀_T)`, takes
values in the degree-zero Picard functor `Pic⁰_{X/S}`: both `D` and `d • x₀_T` have degree `d` on
every fibre. This gives the normalized Abel maps `Div^d_{X/S} ⟶ Pic⁰_{X/S}`
(`abelJacobiMapOfDegreeToPicZero`) and, in degree one, the Abel–Jacobi map `x ↦ 𝒪(Γₓ - x₀_T)`
from the functor of points of `X` to `Pic⁰_{X/S}` (`abelJacobiMapToPicZero`), on functors of
points. Representability of `Pic⁰_{X/S}` is not treated here.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_abelMap_app`: the fibre degree of `𝒪(D)` is
  the rank of `D`;
* `TauCeti.AlgebraicGeometry.eulerDegree_fiber_eq_of_mk_eq_abelMap_app`: a line bundle in the Abel
  class of a divisor of degree `d` has degree `d` on every residue fibre;
* `TauCeti.AlgebraicGeometry.abelJacobiMapOfDegree_app_mem_relativePicardDegreeZeroSubfunctor_obj`:
  `𝒪(D - d • x₀_T)` has degree zero on every fibre;
* `TauCeti.AlgebraicGeometry.abelJacobiMapOfDegreeToPicZero`: the Abel–Jacobi map of degree `d`
  as a natural transformation `Div^d_{X/S} ⟶ Pic⁰_{X/S}` into the degree-zero subfunctor;
* `TauCeti.AlgebraicGeometry.abelJacobiMapToPicZero`: the Abel–Jacobi map
  `Hom_S(-, X) ⟶ Pic⁰_{X/S}`;
* `TauCeti.AlgebraicGeometry.abelJacobiMapToDegreeZero`: the map into the degree-zero
  relative Picard groups, with base-point law `abelJacobiMapToDegreeZero_app_basePoint`
  and restriction law `map_abelJacobiMapToDegreeZero`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3 (the Abel maps) and Section 9.5 (`Pic⁰`).
* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Sections 2 and 5 (the maps `D ↦ 𝒪(D - d P)` into the Jacobian).
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

open scoped PullbackFirstProjection FieldValuedPullback in
/-- **The fibre degree of the Abel map is the degree of the divisor.** For a relative effective
Cartier divisor `D` on `X_T` and a point `ξ : Spec Ω ⟶ T` with values in a field, the line bundle
`𝒪(D)` has degree on the fibre over `ξ` equal to the rank of `D` over `T` at the image of `ξ`. -/
theorem relativePicardFiberDegree_abelMap_app {T : (Over S)ᵒᵖ} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ T.unop.left) (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T)
    (x : Spec (.of Ω)) :
    relativePicardFiberDegree f ξ ((abelMap f).app T (ULift.up D)) =
      (D.val.subschemeι ≫ pullback.fst T.unop.hom f).finrank (ξ x) := by
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property
  -- The fibre over `ξ` is the base change of `X_T ⟶ T` along `ξ`.
  let g : pullback (ξ ≫ T.unop.hom) f ⟶ pullback T.unop.hom f :=
    pullback.map _ _ _ _ ξ (𝟙 X) (𝟙 S) (by simp) (by simp)
  -- `(Over.pullback f).map (Over.homMk ξ)` is this `pullback.map` by definition.
  have hpb : IsPullback g (pullback.fst (ξ ≫ T.unop.hom) f) (pullback.fst T.unop.hom f) ξ :=
    Over.isPullback_pullback_map_left f (Over.homMk ξ : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop)
  have hD' := hD.comap_of_isPullback hpb
  have := hD.flat
  have := hD.isFinite
  -- `𝒪(D)` restricts to `𝒪(D_ξ)` on the fibre.
  have hres : LineBundleClass.pullback g
      (LineBundleClass.mk hD.isEffectiveCartier.toInvertibleSheaf)⁻¹ =
        (LineBundleClass.mk hD'.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
    rw [LineBundleClass.pullback_inv]
    exact congrArg (·⁻¹) (Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf
      hD.isEffectiveCartier hD'.isEffectiveCartier)
  -- The fibre is a connected smooth proper curve over `Ω`.
  have := SmoothOfRelativeDimension.smooth 1 f
  rw [abelMap_app_apply, relativePicardFiberDegree_mk, divisorBundleClass_def]
  refine (congrArg (LineBundleClass.eulerDegree Ω) hres).trans ?_
  rw [Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth Ω
    _ hD'.isEffectiveCartier x]
  exact congrArg _ (D.val.finrank_comap_of_isPullback _ g _ ξ hpb x)

/-- A relative effective Cartier divisor of degree `d` has fibre degree `d` under the Abel map:
`𝒪(D)` has degree `d` on every fibre. -/
theorem relativePicardFiberDegree_abelMap_app_of_mem {d : ℕ} {T : (Over S)ᵒᵖ} {Ω : Type u}
    [Field Ω] (ξ : Spec (.of Ω) ⟶ T.unop.left)
    {D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T}
    (hD : D ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj T) :
    relativePicardFiberDegree f ξ ((abelMap f).app T (ULift.up D)) = d := by
  -- The spectrum of a field has a point at which to evaluate the rank.
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  rw [relativePicardFiberDegree_abelMap_app f ξ D x,
    (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mp hD]

/-- If the relative Picard class of a line bundle `L` on `X_T` is the Abel class of a relative
effective Cartier divisor of degree `d`, then `L` has degree `d` on every residue fibre. -/
theorem eulerDegree_fiber_eq_of_mk_eq_abelMap_app {d : ℕ} {T : Over S}
    {L : InvertibleSheaf (pullback T.hom f)}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T))
    (h : (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) =
      (abelMap f).app (op T) (ULift.up D.val)) (t : T.left) :
    letI := (pullback.fst T.hom f).fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι t)).obj L).eulerDegree
      (T.left.residueField t) = d := by
  have hdeg := relativePicardFiberDegree_mk_eq_eulerDegree_pullback f
    (T.left.fromSpecResidueField t) (LineBundleClass.mk L)
  rw [h, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk] at hdeg
  exact hdeg.symm.trans (relativePicardFiberDegree_abelMap_app_of_mem f (T := op T) _ D.property)

variable {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- **The Abel–Jacobi map of degree `d` takes values in `Pic⁰`**: for a divisor `D` of degree `d`,
the class of `𝒪(D - d • x₀_T)` has degree zero on every geometric fibre. -/
theorem abelJacobiMapOfDegree_app_mem_relativePicardDegreeZeroSubfunctor_obj (d : ℕ)
    {T : (Over S)ᵒᵖ} (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    (abelJacobiMapOfDegree f hx₀ d).app T (ULift.up D) ∈
      (relativePicardDegreeZeroSubfunctor f).obj T := by
  refine (mem_relativePicardDegreeZeroSubfunctor_obj_iff f).mpr fun Ω _ _ ξ ↦ ?_
  -- `d • x₀_T` is a divisor of degree `d`, and the Abel map is multiplicative.
  have hpow : (abelMap f).app T (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop))) ^ d =
      (abelMap f).app T (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop) ^ d)) := by
    simp only [← abelMapMonoidHom_apply, map_pow]
  -- The fibre degree of `𝒪(D) * 𝒪(d • x₀_T)⁻¹` is the difference of the two fibre degrees.
  rw [abelJacobiMapOfDegree_app_apply, hpow, div_eq_mul_inv,
    relativePicardFiberDegree_mul_of_smooth, relativePicardFiberDegree_inv_of_smooth]
  -- Both divisors have degree `d`.
  have hD := relativePicardFiberDegree_abelMap_app_of_mem f ξ D.property
  have hx := relativePicardFiberDegree_abelMap_app_of_mem f ξ
    (graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d T)
  omega

/-- The image of the Abel–Jacobi map of degree `d` lies in the degree-zero subfunctor
`Pic⁰_{X/S}` of the relative Picard presheaf. -/
theorem range_abelJacobiMapOfDegree_le (d : ℕ) :
    Subfunctor.range (abelJacobiMapOfDegree f hx₀ d) ≤ relativePicardDegreeZeroSubfunctor f := by
  rintro T _ ⟨⟨D⟩, rfl⟩
  exact abelJacobiMapOfDegree_app_mem_relativePicardDegreeZeroSubfunctor_obj f hx₀ d D

/-- **The Abel–Jacobi map of degree `d` into `Pic⁰_{X/S}`**: the natural transformation from the
functor `Div^d_{X/S}` of relative effective Cartier divisors of degree `d` to the subfunctor
`Pic⁰_{X/S}` of classes of degree zero on every geometric fibre, sending `D` to the class of
`𝒪(D - d • x₀_T)`. Followed by the inclusion of `Pic⁰_{X/S}` it is `abelJacobiMapOfDegree`
(`abelJacobiMapOfDegreeToPicZero_ι`). -/
def abelJacobiMapOfDegreeToPicZero (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeZeroSubfunctor f).toFunctor :=
  Subfunctor.lift _ (range_abelJacobiMapOfDegree_le f hx₀ d)

/-- The Abel–Jacobi map of degree `d` into `Pic⁰_{X/S}`, followed by the inclusion of
`Pic⁰_{X/S}` into the relative Picard presheaf, is the Abel–Jacobi map of degree `d`. -/
@[reassoc (attr := simp)]
theorem abelJacobiMapOfDegreeToPicZero_ι (d : ℕ) :
    abelJacobiMapOfDegreeToPicZero f hx₀ d ≫ (relativePicardDegreeZeroSubfunctor f).ι =
      abelJacobiMapOfDegree f hx₀ d :=
  Subfunctor.lift_ι _ _

-- The source and target are spelled out in simp-normal form, as for
-- `graphDivisorDegreeOne_app_apply_val`.
/-- The class underlying the degree-`d` Abel–Jacobi map into `Pic⁰` is its value in the relative
Picard presheaf. -/
@[simp]
lemma abelJacobiMapOfDegreeToPicZero_app_apply_val (d : ℕ) {T : (Over S)ᵒᵖ}
    (D : ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙
      uliftFunctor.{u + 1}).obj T) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} ((relativeEffectiveCartierDegreeSubfunctor f d).obj T))
      (Y := {z : ToType ((relativePicardPresheaf f).obj T) //
        z ∈ (relativePicardDegreeZeroSubfunctor f).obj T})
      ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T) D).val =
        (abelJacobiMapOfDegree f hx₀ d).app T D := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (abelJacobiMapOfDegreeToPicZero_ι f hx₀ d) T) D
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  -- `Subfunctor.ι` sends a section to its underlying value, so its application in `h` is
  -- definitionally the subtype projection `.1` of the claim.
  exact h

/-- The group-valued normalized class has the same underlying Picard class as the
degree-`d` Abel–Jacobi map. -/
lemma relativePicardDegreeZeroFunctorι_app_abelJacobiMapOfDegreeToPicZero
    (d : ℕ) {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    (relativePicardDegreeZeroFunctorι f).app T
      ((relativePicardDegreeZeroSubfunctorIsoFunctor f).hom.app T
        ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T (ULift.up D))) =
      (abelJacobiMapOfDegree f hx₀ d).app T (ULift.up D) := by
  rw [relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app,
    relativePicardDegreeZeroFunctorι_app_mk]
  exact abelJacobiMapOfDegreeToPicZero_app_apply_val f hx₀ d (ULift.up D)

/-- **The Abel–Jacobi map into `Pic⁰_{X/S}`**: the natural transformation from the functor of
points `T ↦ Hom_S(T, X)` to the subfunctor `Pic⁰_{X/S}` of classes of degree zero on every
geometric fibre, sending a `T`-point `x` to the class of `𝒪(Γₓ - x₀_T)`. Followed by the inclusion
of `Pic⁰_{X/S}` it is `abelJacobiMap` (`abelJacobiMapToPicZero_ι`). -/
def abelJacobiMapToPicZero :
    yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeZeroSubfunctor f).toFunctor :=
  Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1} ≫
    abelJacobiMapOfDegreeToPicZero f hx₀ 1

/-- The Abel–Jacobi map into `Pic⁰` is the degree-one normalized Abel map applied to the graph
divisor of a point. -/
theorem abelJacobiMapToPicZero_eq :
    abelJacobiMapToPicZero f hx₀ =
      Functor.whiskerRight (graphDivisorDegreeOne f) uliftFunctor.{u + 1} ≫
        abelJacobiMapOfDegreeToPicZero f hx₀ 1 := by
  rw [abelJacobiMapToPicZero]

/-- The Abel–Jacobi map into `Pic⁰_{X/S}`, followed by the inclusion of `Pic⁰_{X/S}` into the
relative Picard presheaf, is the Abel–Jacobi map `x ↦ 𝒪(Γₓ - x₀_T)`. -/
@[reassoc (attr := simp)]
theorem abelJacobiMapToPicZero_ι :
    abelJacobiMapToPicZero f hx₀ ≫ (relativePicardDegreeZeroSubfunctor f).ι =
      abelJacobiMap f hx₀ := by
  rw [abelJacobiMapToPicZero, Category.assoc, abelJacobiMapOfDegreeToPicZero_ι,
    whiskerRight_graphDivisorDegreeOne_comp_abelJacobiMapOfDegree_one]

/-- The class underlying the Abel–Jacobi map into `Pic⁰` is its value in the relative Picard
presheaf. -/
@[simp]
lemma abelJacobiMapToPicZero_app_apply_val {T : (Over S)ᵒᵖ}
    (x : (yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1}).obj T) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
      (Y := {z : ToType ((relativePicardPresheaf f).obj T) //
        z ∈ (relativePicardDegreeZeroSubfunctor f).obj T})
      ((abelJacobiMapToPicZero f hx₀).app T) x).val =
        (abelJacobiMap f hx₀).app T x := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (abelJacobiMapToPicZero_ι f hx₀) T) x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  -- `Subfunctor.ι` sends a section to its underlying value, so its application in `h` is
  -- definitionally the subtype projection `.1` of the claim.
  exact h

/-- **The class underlying the Abel–Jacobi map into `Pic⁰_{X/S}` sends the base point to the
identity.** -/
@[simp]
theorem abelJacobiMapToPicZero_app_basePoint_val (T : (Over S)ᵒᵖ) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
      (Y := {z : ToType ((relativePicardPresheaf f).obj T) //
        z ∈ (relativePicardDegreeZeroSubfunctor f).obj T})
      ((abelJacobiMapToPicZero f hx₀).app T)
      (ULift.up (basePoint hx₀ T.unop))).val = 1 := by
  calc
    ((abelJacobiMapToPicZero f hx₀).app T
        (ULift.up (basePoint hx₀ T.unop))).val =
        (abelJacobiMap f hx₀).app T (ULift.up (basePoint hx₀ T.unop)) :=
      abelJacobiMapToPicZero_app_apply_val f hx₀
        (ULift.up (basePoint hx₀ T.unop) :
          (yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1}).obj T)
    _ = 1 := abelJacobiMap_app_basePoint f hx₀ T

/-- The Abel–Jacobi map to the degree-zero Picard group of each test scheme. -/
def abelJacobiMapToDegreeZero :
    yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
      relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat :=
  abelJacobiMapToPicZero f hx₀ ≫ (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom

/-- Evaluate the degree-zero Abel–Jacobi map through the canonical degree-zero equivalence. -/
theorem abelJacobiMapToDegreeZero_app {T : Over S} (x : T ⟶ Over.mk f) :
    (abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨x⟩ =
      (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom.app (op T)
        ((abelJacobiMapToPicZero f hx₀).app (op T) ⟨x⟩) :=
  (rfl)

/-- Forgetting the degree-zero condition recovers the Abel–Jacobi class in the relative
Picard presheaf. -/
@[simp↓]
theorem relativePicardDegreeZeroFunctorι_app_abelJacobiMapToDegreeZero
    {T : Over S} (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroFunctorι f).app (op T)
        ((abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨x⟩) =
      (abelJacobiMap f hx₀).app (op T) ⟨x⟩ := by
  rw [abelJacobiMapToDegreeZero_app, relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app,
    relativePicardDegreeZeroFunctorι_app_mk]
  exact abelJacobiMapToPicZero_app_apply_val f hx₀ ⟨x⟩

/-- The Abel–Jacobi map sends the chosen base point to the identity of the degree-zero group. -/
@[simp]
theorem abelJacobiMapToDegreeZero_app_basePoint (T : (Over S)ᵒᵖ) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T.unop ⟶ Over.mk f))
      (Y := ToType ((relativePicardDegreeZeroFunctor f).obj T))
      ((abelJacobiMapToDegreeZero f hx₀).app T) ⟨basePoint hx₀ T.unop⟩ = 1 := by
  apply relativePicardDegreeZeroFunctorι_app_injective f T
  rw [relativePicardDegreeZeroFunctorι_app_abelJacobiMapToDegreeZero,
    abelJacobiMap_app_basePoint, map_one]

/-- The degree-zero Abel–Jacobi map at an ordinary test scheme sends its base point to `1`. -/
@[simp]
theorem abelJacobiMapToDegreeZero_app_op_basePoint (T : Over S) :
    ConcreteCategory.hom (C := Type (u + 1)) (X := ULift.{u + 1} (T ⟶ Over.mk f))
      (Y := ToType ((relativePicardDegreeZeroFunctor f).obj (op T)))
      ((abelJacobiMapToDegreeZero f hx₀).app (op T)) ⟨basePoint hx₀ T⟩ = 1 :=
  abelJacobiMapToDegreeZero_app_basePoint f hx₀ (op T)

/-- Restricting a degree-zero Abel–Jacobi class gives the class of the restricted point. -/
@[simp↓]
lemma map_abelJacobiMapToDegreeZero {T U : Over S} (φ : U ⟶ T) (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroFunctor f).map φ.op
        ((abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨x⟩) =
      (abelJacobiMapToDegreeZero f hx₀).app (op U) ⟨φ ≫ x⟩ :=
  (NatTrans.naturality_apply (abelJacobiMapToDegreeZero f hx₀) φ.op ⟨x⟩).symm

end

end TauCeti.AlgebraicGeometry
