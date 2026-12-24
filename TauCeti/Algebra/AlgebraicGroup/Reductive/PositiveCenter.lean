/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.PositiveProjection
public import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient
public import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Center.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Center.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# The positive part of the centre of a complex reductive group

Let `G = Spec H` be a connected reductive group over `ℂ`, with centre `Z`. The group `Z` is
diagonalizable, a positive power of every character of `Z` extends to `G`, and a character of `G`
trivial on `Z` is trivial. So the homomorphism `z ↦ exp (log z)` from `Z(ℂ)` to its positive real
points extends to a homomorphism from `G(ℂ)` to the centre of `G(ℂ)`, by
`TauCeti.RealCharacterSpace.positiveProjection`.

This homomorphism is continuous, commutes with all automorphisms of `G`, is idempotent, and has
compact kernel on the centre.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.centerPositiveProjection`: the homomorphism from `G(ℂ)` to
  its centre.
* `TauCeti.reductiveCommHopfAlgProperty.coe_centerPositiveProjection`: its values, in terms of
  `TauCeti.RealCharacterSpace.positiveProjection`.
* `TauCeti.reductiveCommHopfAlgProperty.coe_centerPositiveProjection_mapDomain_mkQuotient`: it is
  `z ↦ exp (log z)` on the points of the centre.
* `TauCeti.reductiveCommHopfAlgProperty.centerPositiveProjection_eq_one_iff`: its kernel.
* `TauCeti.reductiveCommHopfAlgProperty.ofConv_coe_centerPositiveProjection`: a character of `G`
  takes the value `‖χ x‖` at the image of `x`.
* `TauCeti.reductiveCommHopfAlgProperty.continuous_centerPositiveProjection`: it is continuous.
* `TauCeti.reductiveCommHopfAlgProperty.coe_centerPositiveProjection_mapDomain`: it commutes with
  isomorphisms, in particular with the automorphisms of `G`.
* `TauCeti.reductiveCommHopfAlgProperty.centerPositiveProjection_coe_centerPositiveProjection`: it
  is idempotent.
* `TauCeti.reductiveCommHopfAlgProperty.isCompact_setOf_centerPositiveProjection_eq_one`: its
  kernel on the centre is compact.

## References

* A. Borel, *Automorphic L-functions*, §§8–10.
-/

public section

noncomputable section

open CategoryTheory Set WithConv
open _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.PointTopology

namespace TauCeti.reductiveCommHopfAlgProperty

variable {H H' : FiniteTypeCommHopfAlgCat.{0, 0} ℂ}

/-- The points of the centre of `G` over `ℂ` are the centre of the group of points. -/
private def centerEquiv (H : FiniteTypeCommHopfAlgCat.{0, 0} ℂ) :
    WithConv (_root_.CommHopfAlgCat.quotient H.obj (centerDefiningIdeal H.obj) →ₐ[ℂ] ℂ) ≃*
      Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)) :=
  have : IsReduced H.obj := HopfAlgebra.isReduced_of_charZero ℂ H.obj
  centerPointsEquiv H.obj

private theorem coe_centerEquiv
    (z : WithConv (_root_.CommHopfAlgCat.quotient H.obj (centerDefiningIdeal H.obj) →ₐ[ℂ] ℂ)) :
    (centerEquiv H z : WithConv (H.obj →ₐ[ℂ] ℂ)) =
      BialgHom.mapDomain (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom z :=
  have : IsReduced H.obj := HopfAlgebra.isReduced_of_charZero ℂ H.obj
  coe_centerPointsEquiv_apply H.obj z

private theorem continuous_centerEquiv : Continuous (centerEquiv H) :=
  have : IsReduced H.obj := HopfAlgebra.isReduced_of_charZero ℂ H.obj
  continuous_centerPointsEquiv H.obj

variable (hH : reductiveCommHopfAlgProperty ℂ H) (hH' : reductiveCommHopfAlgProperty ℂ H')

/-- **The projection to the positive part of the centre.** For a connected reductive group
`G = Spec H` over `ℂ` with centre `Z`, this is the homomorphism from `G(ℂ)` to its centre which
extends the homomorphism `z ↦ exp (log z)` of `Z(ℂ)`. -/
def centerPositiveProjection :
    WithConv (H.obj →ₐ[ℂ] ℂ) →* Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)) :=
  (centerEquiv H).toMonoidHom.comp (RealCharacterSpace.positiveProjection ℂ
    hH.linearlyReductive.span_groupLike_quotient_centerDefiningIdeal_eq_top
    hH.linearlyReductive.exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow
    hH.isOfFinOrder_of_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_one)

private theorem centerPositiveProjection_apply (x : WithConv (H.obj →ₐ[ℂ] ℂ)) :
    hH.centerPositiveProjection x = centerEquiv H (RealCharacterSpace.positiveProjection ℂ
      hH.linearlyReductive.span_groupLike_quotient_centerDefiningIdeal_eq_top
      hH.linearlyReductive.exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow
      hH.isOfFinOrder_of_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_one x) := by
  simp [centerPositiveProjection]

/-- The projection to the positive part of the centre is `RealCharacterSpace.positiveProjection`
for the inclusion of the centre `Z` of `G`, followed by the inclusion of `Z(ℂ)` in `G(ℂ)`. -/
theorem coe_centerPositiveProjection (x : WithConv (H.obj →ₐ[ℂ] ℂ)) :
    (hH.centerPositiveProjection x : WithConv (H.obj →ₐ[ℂ] ℂ)) =
      BialgHom.mapDomain (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom
        (RealCharacterSpace.positiveProjection ℂ
          hH.linearlyReductive.span_groupLike_quotient_centerDefiningIdeal_eq_top
          hH.linearlyReductive.exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow
          hH.isOfFinOrder_of_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_one x) := by
  rw [centerPositiveProjection_apply, coe_centerEquiv]

/-- On the points `z` of the centre, the projection to the positive part is `z ↦ exp (log z)`. -/
theorem coe_centerPositiveProjection_mapDomain_mkQuotient
    (z : WithConv (_root_.CommHopfAlgCat.quotient H.obj (centerDefiningIdeal H.obj) →ₐ[ℂ] ℂ)) :
    (hH.centerPositiveProjection (BialgHom.mapDomain
      (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom z) : WithConv (H.obj →ₐ[ℂ] ℂ)) =
      BialgHom.mapDomain (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom
        (RealCharacterSpace.expPoint ℂ
          hH.linearlyReductive.span_groupLike_quotient_centerDefiningIdeal_eq_top
          (RealCharacterSpace.logNorm _ _ ℂ z)) := by
  rw [coe_centerPositiveProjection, RealCharacterSpace.positiveProjection_mapDomain]

/-- The value of a character `χ` of `G` at the image of `x` in the positive part of the centre is
the absolute value of `χ x`. -/
@[simp]
theorem ofConv_coe_centerPositiveProjection (x : WithConv (H.obj →ₐ[ℂ] ℂ))
    (χ : GroupLike ℂ H.obj) :
    (hH.centerPositiveProjection x : WithConv (H.obj →ₐ[ℂ] ℂ)).ofConv χ = ‖x.ofConv χ‖ := by
  rw [coe_centerPositiveProjection, BialgHom.mapDomain_apply_apply, ← BialgHom.val_mapGroupLike,
    RealCharacterSpace.positiveProjection_apply_mapGroupLike, Complex.coe_algebraMap]

/-- The projection to the positive part of the centre is trivial at `x` exactly when every character
of `G` has absolute value one there. -/
theorem centerPositiveProjection_eq_one_iff {x : WithConv (H.obj →ₐ[ℂ] ℂ)} :
    hH.centerPositiveProjection x = 1 ↔ ∀ χ : GroupLike ℂ H.obj, ‖x.ofConv χ‖ = 1 := by
  rw [centerPositiveProjection_apply, map_eq_one_iff _ (centerEquiv H).injective,
    RealCharacterSpace.positiveProjection_eq_one_iff, RealCharacterSpace.logNorm_eq_one_iff]

/-- The projection to the positive part of the centre is continuous. -/
@[fun_prop]
theorem continuous_centerPositiveProjection : Continuous hH.centerPositiveProjection := by
  rw [funext hH.centerPositiveProjection_apply]
  exact continuous_centerEquiv.comp (RealCharacterSpace.continuous_positiveProjection ..)

/-- The projection to the positive part of the centre commutes with isomorphisms of reductive
groups, in particular with the automorphisms of `G`. -/
theorem coe_centerPositiveProjection_mapDomain (φ : H.obj ≅ H'.obj)
    (x : WithConv (H'.obj →ₐ[ℂ] ℂ)) :
    (hH.centerPositiveProjection (BialgHom.mapDomain φ.hom.hom x) : WithConv (H.obj →ₐ[ℂ] ℂ)) =
      BialgHom.mapDomain φ.hom.hom (hH'.centerPositiveProjection x).val := by
  have hφ : (centerCoordinateMap φ).hom.comp (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom =
      (mkQuotient H'.obj (centerDefiningIdeal H'.obj)).hom.comp φ.hom.hom := by
    simpa only [_root_.CommHopfAlgCat.hom_comp] using
      congrArg _root_.CommHopfAlgCat.Hom.hom (mkQuotient_comp_centerCoordinateMap φ)
  have hcomp := congr(BialgHom.mapDomain (A := ℂ) $hφ)
  rw [BialgHom.mapDomain_comp, BialgHom.mapDomain_comp] at hcomp
  rw [coe_centerPositiveProjection, coe_centerPositiveProjection,
    ← RealCharacterSpace.mapDomain_positiveProjection _ _ _ _ _ _ hφ]
  exact DFunLike.congr_fun hcomp _

/-- The projection to the positive part of the centre is idempotent. -/
@[simp]
theorem centerPositiveProjection_coe_centerPositiveProjection (x : WithConv (H.obj →ₐ[ℂ] ℂ)) :
    hH.centerPositiveProjection (hH.centerPositiveProjection x) =
      hH.centerPositiveProjection x := by
  apply Subtype.ext
  rw [coe_centerPositiveProjection, coe_centerPositiveProjection,
    RealCharacterSpace.positiveProjection_mapDomain_positiveProjection]

/-- The kernel on the centre of the projection to its positive part is compact. -/
theorem isCompact_setOf_centerPositiveProjection_eq_one :
    IsCompact {z : Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)) |
      hH.centerPositiveProjection z = 1} := by
  convert (RealCharacterSpace.isCompact_setOf_positiveProjection_mapDomain_eq_one (K := ℂ)
    hH.linearlyReductive.span_groupLike_quotient_centerDefiningIdeal_eq_top
    hH.linearlyReductive.exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow
    hH.isOfFinOrder_of_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_one).image
      continuous_centerEquiv using 1
  ext z
  obtain ⟨z, rfl⟩ := (centerEquiv H).surjective z
  rw [(centerEquiv H).injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq,
    centerPositiveProjection_apply, coe_centerEquiv, map_eq_one_iff _ (centerEquiv H).injective]

end TauCeti.reductiveCommHopfAlgProperty
