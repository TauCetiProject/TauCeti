/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.GroupLike

/-!
# The rank one comodule of a group-like element

A group-like element `g` of a bialgebra `C` over `R` gives the comodule `R` with coaction
`r ↦ r ⊗ g`, `TauCeti.FGComoduleCat.line g`. We prove that these comodules multiply as the
group-like elements do, up to isomorphism, that the line of `1` is isomorphic to the unit object,
and that corestriction along a bialgebra map `f` sends the line of `g` to a comodule isomorphic to
the line of `f g`.

For the coordinate algebra of `GLₙ` and the powers of the determinant these are the powers of the
determinant character.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Bialgebra R C]

/-- The comodule `R` with coaction `r ↦ r ⊗ g`, for a group-like element `g`. -/
@[expose]
def line (g : GroupLike R C) : FGComoduleCat.{u, v, u} R C :=
  letI : Comodule R C R := Comodule.groupLike g
  of R

@[simp]
theorem line_coact_apply (g : GroupLike R C) (r : R) :
    Comodule.coact (R := R) (C := C) (M := line g) r = r ⊗ₜ[R] (g : C) := (rfl)

/-- The matrix coefficients of the line of `g` are the multiples of `g`. -/
theorem matrixCoefficientSubmodule_line (g : GroupLike R C) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := line g) =
      Submodule.span R {(g : C)} :=
  Comodule.groupLike_rankOne_matrixCoefficientSubmodule_eq_span_singleton g

attribute [local instance] Comodule.tensor

/-- The tensor product of the lines of `g` and `h` is isomorphic to the line of `g * h`. -/
noncomputable def lineTensorIso (g h : GroupLike R C) : line g ⊗ line h ≅ line (g * h) :=
  isoOfLinearEquiv (M := line g ⊗ line h) (N := line (g * h)) (TensorProduct.lid R R)
    ((GroupLike.tensor_lid_map_coact_iff g h (g * h)).mpr rfl)

@[simp]
theorem lineTensorIso_hom_tmul (g h : GroupLike R C) (r s : R) :
    (lineTensorIso g h).hom (r ⊗ₜ[R] s) = r * s := (rfl)

@[simp]
theorem lineTensorIso_inv_apply (g h : GroupLike R C) (r : R) :
    (lineTensorIso g h).inv r = (1 : R) ⊗ₜ[R] r := (rfl)

/-- The line of `1` is isomorphic to the unit object. -/
noncomputable def lineOneIso : line (1 : GroupLike R C) ≅ 𝟙_ (FGComoduleCat.{u, v, u} R C) :=
  isoOfLinearEquiv (M := line (1 : GroupLike R C)) (N := 𝟙_ (FGComoduleCat.{u, v, u} R C))
    (LinearEquiv.refl R R) <| LinearMap.ext_ring <| by
      -- Both coactions send `1` to `1 ⊗ 1`.
      exact congrArg (TensorProduct.map LinearMap.id LinearMap.id) (line_coact_apply 1 1)

@[simp]
theorem lineOneIso_hom_apply (r : R) : (lineOneIso (C := C)).hom r = r := (rfl)

@[simp]
theorem lineOneIso_inv_apply (r : R) : (lineOneIso (C := C)).inv r = r := (rfl)

/-- The lines of equal group-like elements are isomorphic, by the identity of `R`. -/
noncomputable def lineCongr {g h : GroupLike R C} (e : g = h) : line g ≅ line h :=
  isoOfLinearEquiv (M := line g) (N := line h) (LinearEquiv.refl R R) <| by
    subst e
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := C) (M := R) rfl

@[simp]
theorem lineCongr_hom_apply {g h : GroupLike R C} (e : g = h) (r : R) :
    (lineCongr e).hom r = r := (rfl)

@[simp]
theorem lineCongr_inv_apply {g h : GroupLike R C} (e : g = h) (r : R) :
    (lineCongr e).inv r = r := (rfl)

variable {D : Type w} [Semiring D] [Bialgebra R D]

/-- The corestriction along `f` of the line of `g` is isomorphic to the line of `f g`. -/
noncomputable def corestrictLineIso (f : C →ₐc[R] D) (g : GroupLike R C) :
    (corestrict.{u, v, w, u} f.toCoalgHom).obj (line g) ≅ line (f.mapGroupLike g) :=
  isoOfLinearEquiv (M := (corestrict f.toCoalgHom).obj (line g)) (N := line (f.mapGroupLike g))
    (LinearEquiv.refl R R) <| by
      have h : Comodule.corestrictCoact (R := R) f.toCoalgHom (M := line g) (1 : R) =
          (1 : R) ⊗ₜ[R] (f.mapGroupLike g : D) := by
        rw [BialgHom.val_mapGroupLike]
        exact (Comodule.corestrictCoact_apply (M := line g) f.toCoalgHom (1 : R)).trans
          (congrArg (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap)
            (line_coact_apply g 1))
      -- The corestricted comodule has the same underlying module `R`.
      exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := D) (M := R)
        (LinearMap.ext_ring (((DFunLike.congr_fun (corestrict_obj_coact f.toCoalgHom (line g))
          (1 : R)).trans h).trans (line_coact_apply (f.mapGroupLike g) 1).symm))

theorem corestrictLineIso_hom_apply (f : C →ₐc[R] D) (g : GroupLike R C) (r : R) :
    (corestrictLineIso f g).hom r = r := (rfl)

theorem corestrictLineIso_inv_apply (f : C →ₐc[R] D) (g : GroupLike R C) (r : R) :
    (corestrictLineIso f g).inv r = r := (rfl)

end TauCeti.FGComoduleCat
