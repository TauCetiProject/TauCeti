/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Center.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.PositiveProjection
import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Topology.Algebra.PointTopology.Separation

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

private theorem continuous_centerEquiv : Continuous (centerEquiv H) := by
  refine continuous_induced_rng.2 ?_
  rw [Function.comp_def, funext coe_centerEquiv]
  exact BialgHom.continuous_mapDomain _

variable (hH : reductiveCommHopfAlgProperty ℂ H) (hH' : reductiveCommHopfAlgProperty ℂ H')

include hH

/-- The coordinate algebra of the centre of a reductive group is spanned by its characters. -/
private theorem span_groupLike_center : Submodule.span ℂ (range (GroupLike.val (R := ℂ)
    (A := _root_.CommHopfAlgCat.quotient H.obj (centerDefiningIdeal H.obj)))) = ⊤ :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1
    ((isCentral_centerDefiningIdeal H.obj).groupLikeSetSpan_quotient_eq_top hH.linearlyReductive)

/-- A positive power of every character of the centre of a reductive group extends to the group. -/
private theorem exists_mapGroupLike_center_eq_pow
    (ψ : GroupLike ℂ (_root_.CommHopfAlgCat.quotient H.obj (centerDefiningIdeal H.obj))) :
    ∃ n, 0 < n ∧ ∃ χ : GroupLike ℂ H.obj,
      (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom.mapGroupLike χ = ψ ^ n :=
  BialgHom.exists_mapGroupLike_eq_pow (mkQuotient_surjective H.obj _)
    (by simpa only [hom_mkQuotient, HopfIdeal.kerOfSurjective_mkBialgHom] using
      isCentral_centerDefiningIdeal H.obj) hH.span_groupLike_center ψ

/-- Only characters of finite order of a reductive group are trivial on the centre. -/
private theorem isOfFinOrder_of_mapGroupLike_center_eq_one (χ : GroupLike ℂ H.obj)
    (hχ : (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom.mapGroupLike χ = 1) :
    IsOfFinOrder χ :=
  (map_eq_one_iff _ hH.mapGroupLike_mkQuotient_centerDefiningIdeal_injective).1 hχ ▸
    IsOfFinOrder.one

/-- **The projection to the positive part of the centre.** For a connected reductive group
`G = Spec H` over `ℂ` with centre `Z`, this is the homomorphism from `G(ℂ)` to its centre which
extends the homomorphism `z ↦ exp (log z)` of `Z(ℂ)`. -/
def centerPositiveProjection :
    WithConv (H.obj →ₐ[ℂ] ℂ) →* Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)) :=
  (centerEquiv H).toMonoidHom.comp (RealCharacterSpace.positiveProjection ℂ
    hH.span_groupLike_center hH.exists_mapGroupLike_center_eq_pow
    hH.isOfFinOrder_of_mapGroupLike_center_eq_one)

private theorem centerPositiveProjection_apply (x : WithConv (H.obj →ₐ[ℂ] ℂ)) :
    hH.centerPositiveProjection x = centerEquiv H (RealCharacterSpace.positiveProjection ℂ
      hH.span_groupLike_center hH.exists_mapGroupLike_center_eq_pow
      hH.isOfFinOrder_of_mapGroupLike_center_eq_one x) := by
  rw [centerPositiveProjection, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

/-- The value of a character `χ` of `G` at the image of `x` in the positive part of the centre is
the absolute value of `χ x`. -/
@[simp]
theorem ofConv_coe_centerPositiveProjection (x : WithConv (H.obj →ₐ[ℂ] ℂ))
    (χ : GroupLike ℂ H.obj) :
    (hH.centerPositiveProjection x : WithConv (H.obj →ₐ[ℂ] ℂ)).ofConv χ = ‖x.ofConv χ‖ := by
  rw [centerPositiveProjection_apply, coe_centerEquiv, BialgHom.mapDomain_apply_apply,
    ← BialgHom.val_mapGroupLike, RealCharacterSpace.positiveProjection_apply_mapGroupLike,
    Complex.coe_algebraMap]

/-- The projection to the positive part of the centre is continuous. -/
@[fun_prop]
theorem continuous_centerPositiveProjection : Continuous hH.centerPositiveProjection := by
  rw [funext hH.centerPositiveProjection_apply]
  exact continuous_centerEquiv.comp (RealCharacterSpace.continuous_positiveProjection ..)

include hH' in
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
  have hcomp (y) : BialgHom.mapDomain (mkQuotient H.obj (centerDefiningIdeal H.obj)).hom
      (BialgHom.mapDomain (A := ℂ) (centerCoordinateMap φ).hom y) = BialgHom.mapDomain φ.hom.hom
        (BialgHom.mapDomain (mkQuotient H'.obj (centerDefiningIdeal H'.obj)).hom y) := by
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
      ← BialgHom.mapDomain_comp, hφ]
  rw [centerPositiveProjection_apply, centerPositiveProjection_apply, coe_centerEquiv,
    coe_centerEquiv, ← RealCharacterSpace.mapDomain_positiveProjection _ _ _
      hH'.span_groupLike_center hH'.exists_mapGroupLike_center_eq_pow
      hH'.isOfFinOrder_of_mapGroupLike_center_eq_one hφ, hcomp]

/-- The projection to the positive part of the centre is idempotent. -/
@[simp]
theorem centerPositiveProjection_coe_centerPositiveProjection (x : WithConv (H.obj →ₐ[ℂ] ℂ)) :
    hH.centerPositiveProjection (hH.centerPositiveProjection x) =
      hH.centerPositiveProjection x := by
  rw [centerPositiveProjection_apply, centerPositiveProjection_apply, coe_centerEquiv,
    RealCharacterSpace.positiveProjection_mapDomain_positiveProjection]

/-- The kernel on the centre of the projection to its positive part is compact. -/
theorem isCompact_setOf_centerPositiveProjection_eq_one :
    IsCompact {z : Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)) |
      hH.centerPositiveProjection z = 1} := by
  convert (RealCharacterSpace.isCompact_setOf_positiveProjection_mapDomain_eq_one (K := ℂ)
    hH.span_groupLike_center hH.exists_mapGroupLike_center_eq_pow
    hH.isOfFinOrder_of_mapGroupLike_center_eq_one).image continuous_centerEquiv using 1
  ext z
  obtain ⟨z, rfl⟩ := (centerEquiv H).surjective z
  rw [(centerEquiv H).injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq,
    centerPositiveProjection_apply, coe_centerEquiv, map_eq_one_iff _ (centerEquiv H).injective]

end TauCeti.reductiveCommHopfAlgProperty
