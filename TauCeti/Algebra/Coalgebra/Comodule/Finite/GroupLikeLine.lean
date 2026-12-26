/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.GroupLike
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The rank one comodule of a group-like element

A group-like element `g` of a coalgebra `C` over `R` gives the comodule `R` with coaction
`r ↦ r ⊗ g`, `GroupLike.line g`. Corestriction along a coalgebra map `f` sends the line of `g` to a
comodule isomorphic to the line of `f g`. Over a bialgebra these comodules multiply as the
group-like elements do, up to isomorphism, and the line of `1` is isomorphic to the unit object.

For the coordinate algebra of `GLₙ` and the powers of the determinant these are the powers of the
determinant character.

## Main definitions

* `GroupLike.line`: the comodule `R` with coaction `r ↦ r ⊗ g`.
* `GroupLike.lineCongr`, `GroupLike.lineTensorIso`, `GroupLike.lineOneIso`: the lines of equal
  elements, of a product and of `1`.
* `CoalgHom.corestrictLineIso`: the corestriction of a line.
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat
open scoped TensorProduct

universe u v w

namespace GroupLike

section Coalgebra

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The comodule `R` with coaction `r ↦ r ⊗ g`, for a group-like element `g`. -/
@[expose]
def line (g : GroupLike R C) : FGComoduleCat.{u, v, u} R C :=
  letI : Comodule R C R := Comodule.groupLike g
  of R

@[simp]
theorem line_coact_apply (g : GroupLike R C) (r : R) :
    Comodule.coact (R := R) (C := C) (M := g.line) r = r ⊗ₜ[R] (g : C) :=
  Comodule.groupLike_coact_apply g r

/-- The matrix coefficients of the line of `g` are the multiples of `g`. -/
@[simp]
theorem matrixCoefficientSubmodule_line (g : GroupLike R C) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := g.line) =
      Submodule.span R {(g : C)} :=
  Comodule.groupLike_rankOne_matrixCoefficientSubmodule_eq_span_singleton g

/-- The lines of equal group-like elements are isomorphic, by the identity of `R`. -/
noncomputable def lineCongr {g h : GroupLike R C} (e : g = h) : g.line ≅ h.line :=
  isoOfLinearEquiv (M := g.line) (N := h.line) (LinearEquiv.refl R R) <| by
    subst e
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := C) (M := R) rfl

@[simp]
theorem lineCongr_hom_apply {g h : GroupLike R C} (e : g = h) (r : R) :
    (lineCongr e).hom r = r :=
  isoOfLinearEquiv_hom_apply (M := g.line) (N := h.line) (LinearEquiv.refl R R) _ r

@[simp]
theorem lineCongr_inv_apply {g h : GroupLike R C} (e : g = h) (r : R) :
    (lineCongr e).inv r = r :=
  isoOfLinearEquiv_inv_apply (M := g.line) (N := h.line) (LinearEquiv.refl R R) _ r

/-- `lineCongr` is the transport along the equality of lines. It is not a `simp` lemma, since
`lineCongr` is the normal form: its values on elements are known by `simp`. -/
theorem lineCongr_eq_eqToIso {g h : GroupLike R C} (e : g = h) :
    lineCongr e = eqToIso (congrArg line e) := by
  subst e
  exact Iso.ext (hom_ext_toLinearMap (LinearMap.ext fun r ↦
    lineCongr_hom_apply (g := g) (h := g) rfl r))

end Coalgebra

section Bialgebra

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

/-- The tensor product of the lines of `g` and `h` is isomorphic to the line of `g * h`. -/
noncomputable def lineTensorIso (g h : GroupLike R C) : g.line ⊗ h.line ≅ (g * h).line :=
  isoOfLinearEquiv (M := g.line ⊗ h.line) (N := (g * h).line) (TensorProduct.lid R R)
    ((tensor_lid_map_coact_iff g h (g * h)).mpr rfl)

@[simp]
theorem lineTensorIso_hom_tmul (g h : GroupLike R C) (r s : R) :
    (g.lineTensorIso h).hom (r ⊗ₜ[R] s) = r * s :=
  (isoOfLinearEquiv_hom_apply (M := g.line ⊗ h.line) (N := (g * h).line)
    (TensorProduct.lid R R) _ (r ⊗ₜ[R] s)).trans (TensorProduct.lid_tmul s r)

@[simp]
theorem lineTensorIso_inv_apply (g h : GroupLike R C) (r : R) :
    (g.lineTensorIso h).inv r = (1 : R) ⊗ₜ[R] r :=
  (isoOfLinearEquiv_inv_apply (M := g.line ⊗ h.line) (N := (g * h).line)
    (TensorProduct.lid R R) _ r).trans (TensorProduct.lid_symm_apply r)

/-- The line of `1` is isomorphic to the unit object. -/
noncomputable def lineOneIso : (1 : GroupLike R C).line ≅ 𝟙_ (FGComoduleCat.{u, v, u} R C) :=
  isoOfLinearEquiv (M := (1 : GroupLike R C).line) (N := 𝟙_ (FGComoduleCat.{u, v, u} R C))
    (LinearEquiv.refl R R) <| LinearMap.ext_ring <| by
      -- Both coactions send `1` to `1 ⊗ 1`.
      exact congrArg (TensorProduct.map LinearMap.id LinearMap.id) (line_coact_apply 1 1)

@[simp]
theorem lineOneIso_hom_apply (r : R) : (lineOneIso (C := C)).hom r = r :=
  isoOfLinearEquiv_hom_apply (M := (1 : GroupLike R C).line)
    (N := 𝟙_ (FGComoduleCat.{u, v, u} R C)) (LinearEquiv.refl R R) _ r

@[simp]
theorem lineOneIso_inv_apply (r : R) : (lineOneIso (C := C)).inv r = r :=
  isoOfLinearEquiv_inv_apply (M := (1 : GroupLike R C).line)
    (N := 𝟙_ (FGComoduleCat.{u, v, u} R C)) (LinearEquiv.refl R R) _ r

end Bialgebra

end GroupLike

namespace CoalgHom

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  (f : C →ₗc[R] D) {g : GroupLike R C} {h : GroupLike R D}

/-- The corestriction along `f` of the line of `g` is isomorphic to the line of `f g`. The image is
given as a group-like element `h` with an equation, because `h = f.mapGroupLike g` is available for
bialgebra maps only. -/
noncomputable def corestrictLineIso (e : f g = h) :
    (corestrict.{u, v, w, u} f).obj g.line ≅ h.line :=
  isoOfLinearEquiv (M := (corestrict f).obj g.line) (N := h.line) (LinearEquiv.refl R R) <|
    -- The corestricted comodule has the same underlying module `R`.
    TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := D) (M := R) <| LinearMap.ext_ring <|
      (corestrict_obj_coact_apply f g.line (1 : R)).trans <|
        (congrArg (TensorProduct.map LinearMap.id f.toLinearMap) (g.line_coact_apply 1)).trans <|
          (congrArg ((1 : R) ⊗ₜ[R] ·) e).trans (h.line_coact_apply 1).symm

-- The element lemmas below are not `@[simp]`: as for `corestrict_ε_apply` and the lemmas beside it
-- in `Corestrict/StrongMonoidal.lean`, `simp` rewrites the carrier type of the corestriction first.

theorem corestrictLineIso_hom_apply (e : f g = h) (r : R) : (f.corestrictLineIso e).hom r = r :=
  isoOfLinearEquiv_hom_apply (M := (corestrict f).obj g.line) (N := h.line)
    (LinearEquiv.refl R R) _ r

theorem corestrictLineIso_inv_apply (e : f g = h) (r : R) : (f.corestrictLineIso e).inv r = r :=
  isoOfLinearEquiv_inv_apply (M := (corestrict f).obj g.line) (N := h.line)
    (LinearEquiv.refl R R) _ r

end CoalgHom
