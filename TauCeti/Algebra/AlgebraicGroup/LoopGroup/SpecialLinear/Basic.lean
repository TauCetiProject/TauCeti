/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Loop groups of restrictions of scalars of special linear groups

Let `A` be a commutative algebra over a commutative ring `k` and `ι` a finite type. This file
defines the loop group `R ↦ SL_ι((A ⊗[k] R)⸨X⸩)` and the positive loop group
`R ↦ SL_ι((A ⊗[k] R)⟦X⟧)`, as group functors on all commutative `k`-algebras `R`, together with
the inclusion of positive loops into loops.

For a finite field `k`, a finite separable extension `K` of `k((t))` is `A((u))` for its residue
field `A`, finite over `k`, and a uniformizer `u`. The functors above, with `X` in the role of `u`,
are then the matrix forms of the loop group of the restriction of scalars `Res_{K/k((t))} SL_ι`
and of its positive loop group for the hyperspecial parahoric with points `SL_ι(O_K)`, as Kisin
and Zhou use them; the rank-one split case is `ι = Fin 2`. For `A = k` the loop group is the
matrix form of the loop group of the affine group `SL_ι`.

## Main definitions

* `TauCeti.SpecialLinear.loopGroup ι A`: the loop group `R ↦ SL_ι((A ⊗[k] R)⸨X⸩)`.
* `TauCeti.SpecialLinear.positiveLoopGroup ι A`: the positive loop group `R ↦ SL_ι((A ⊗[k] R)⟦X⟧)`.
* `TauCeti.SpecialLinear.positiveLoopToLoop ι A`: the inclusion of positive loops into loops.

## Main results

* `TauCeti.SpecialLinear.positiveLoopToLoop_app_injective`: the inclusion is injective.
* `TauCeti.SpecialLinear.mem_range_positiveLoopToLoop_app_iff`: a loop is positive exactly when
  its entries are power series.

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, §5.2.
-/

public section

open CategoryTheory Matrix TensorProduct LaurentSeries PowerSeries

universe u v w

namespace TauCeti.SpecialLinear

variable {k : Type u} [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι] (A : Type v)
  [CommRing A] [Algebra k A]

/-- The **loop group of the restriction of scalars of `SL_ι`**: the functor that sends a
commutative `k`-algebra `R` to `SL_ι((A ⊗[k] R)⸨X⸩)`, and a morphism `f : R ⟶ R'` to the map that
applies `id ⊗ f` to the coefficients of the entries. -/
@[expose] noncomputable def loopGroup : CommAlgCat.{w} k ⥤ GrpCat where
  obj R := GrpCat.of (SpecialLinearGroup ι (A ⊗[k] R)⸨X⸩)
  map f := GrpCat.ofHom <| SpecialLinearGroup.map
    (HahnSeries.mapRingHom (Algebra.TensorProduct.map (AlgHom.id k A) f.hom).toRingHom)
  map_id R := by
    ext g i j
    simp
  map_comp f f' := by
    ext g i j
    simp [SpecialLinearGroup.map_apply_coe, Algebra.TensorProduct.map_id_comp]

/-- The group of loops over `R` is `SL_ι((A ⊗[k] R)⸨X⸩)`. -/
theorem loopGroup_obj (R : CommAlgCat.{w} k) :
    (loopGroup ι A).obj R = GrpCat.of (SpecialLinearGroup ι (A ⊗[k] R)⸨X⸩) :=
  (rfl)

/-- A morphism `f : R ⟶ R'` acts on a loop by applying `id ⊗ f` to the coefficients of its
entries. -/
@[simp]
theorem loopGroup_map_apply {R R' : CommAlgCat.{w} k} (f : R ⟶ R')
    (g : SpecialLinearGroup ι (A ⊗[k] R)⸨X⸩) :
    (loopGroup ι A).map f g = SpecialLinearGroup.map
      (HahnSeries.mapRingHom (Algebra.TensorProduct.map (AlgHom.id k A) f.hom).toRingHom) g :=
  (rfl)

/-- The **positive loop group of the restriction of scalars of `SL_ι`**: the functor that sends a
commutative `k`-algebra `R` to `SL_ι((A ⊗[k] R)⟦X⟧)`. -/
@[expose] noncomputable def positiveLoopGroup : CommAlgCat.{w} k ⥤ GrpCat where
  obj R := GrpCat.of (SpecialLinearGroup ι (A ⊗[k] R)⟦X⟧)
  map f := GrpCat.ofHom <| SpecialLinearGroup.map
    (PowerSeries.map (Algebra.TensorProduct.map (AlgHom.id k A) f.hom).toRingHom)
  map_id R := by
    ext g i j
    simp
  map_comp f f' := by
    ext g i j
    simp [SpecialLinearGroup.map_apply_coe, Algebra.TensorProduct.map_id_comp]

/-- The group of positive loops over `R` is `SL_ι((A ⊗[k] R)⟦X⟧)`. -/
theorem positiveLoopGroup_obj (R : CommAlgCat.{w} k) :
    (positiveLoopGroup ι A).obj R = GrpCat.of (SpecialLinearGroup ι (A ⊗[k] R)⟦X⟧) :=
  (rfl)

/-- A morphism `f : R ⟶ R'` acts on a positive loop by applying `id ⊗ f` to the coefficients of
its entries. -/
@[simp]
theorem positiveLoopGroup_map_apply {R R' : CommAlgCat.{w} k} (f : R ⟶ R')
    (g : SpecialLinearGroup ι (A ⊗[k] R)⟦X⟧) :
    (positiveLoopGroup ι A).map f g = SpecialLinearGroup.map
      (PowerSeries.map (Algebra.TensorProduct.map (AlgHom.id k A) f.hom).toRingHom) g :=
  (rfl)

/-- The inclusion of positive loops into loops, induced by the inclusion `S⟦X⟧ → S⸨X⸩` for
`S = A ⊗[k] R`. -/
noncomputable def positiveLoopToLoop :
    (positiveLoopGroup ι A : CommAlgCat.{w} k ⥤ GrpCat) ⟶ loopGroup ι A where
  app R := GrpCat.ofHom (SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ (A ⊗[k] R)))
  naturality R R' f := by
    have h : (HahnSeries.ofPowerSeries ℤ (A ⊗[k] R')).comp (PowerSeries.map
          (Algebra.TensorProduct.map (AlgHom.id k A) f.hom).toRingHom) =
        (HahnSeries.mapRingHom (Algebra.TensorProduct.map (AlgHom.id k A) f.hom).toRingHom).comp
          (HahnSeries.ofPowerSeries ℤ (A ⊗[k] R)) :=
      RingHom.ext fun p ↦ by simp [HahnSeries.mapRingHom_apply]
    ext g : 2
    simp only [positiveLoopGroup, loopGroup, GrpCat.hom_comp, GrpCat.hom_ofHom,
      SpecialLinearGroup.map_comp_map, h]

/-- The components of the inclusion apply `S⟦X⟧ → S⸨X⸩` to the entries. -/
@[simp]
theorem positiveLoopToLoop_app_apply (R : CommAlgCat.{w} k)
    (g : SpecialLinearGroup ι (A ⊗[k] R)⟦X⟧) :
    (positiveLoopToLoop ι A).app R g =
      SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ (A ⊗[k] R)) g :=
  (rfl)

/-- The image of the positive loops is the image of `SL_ι(S⟦X⟧)` in `SL_ι(S⸨X⸩)`. -/
theorem range_positiveLoopToLoop_app (R : CommAlgCat.{w} k) :
    ((positiveLoopToLoop ι A).app R).hom.range =
      (SpecialLinearGroup.map (n := ι) (HahnSeries.ofPowerSeries ℤ (A ⊗[k] R))).range :=
  (rfl)

/-- The inclusion of positive loops into loops is injective. -/
theorem positiveLoopToLoop_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((positiveLoopToLoop ι A).app R) :=
  SpecialLinearGroup.map_injective HahnSeries.ofPowerSeries_injective

/-- A loop is positive exactly when its entries are power series. -/
theorem mem_range_positiveLoopToLoop_app_iff {R : CommAlgCat.{w} k}
    {g : SpecialLinearGroup ι (A ⊗[k] R)⸨X⸩} :
    g ∈ ((positiveLoopToLoop ι A).app R).hom.range ↔
      ∀ i j, g i j ∈ (HahnSeries.ofPowerSeries ℤ (A ⊗[k] R)).range :=
  SpecialLinearGroup.mem_range_map_iff HahnSeries.ofPowerSeries_injective g

end TauCeti.SpecialLinear
