/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Similitude
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Involution
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth
import TauCeti.Algebra.Group.Prod
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The group scheme of similitudes of an algebra with involution

Let `A` be a finite free algebra over a commutative ring `R` and `τ : A ≃ₐ[R] Aᵐᵒᵖ` an involution.
The functor which sends a commutative `R`-algebra `S` to the group of similitudes of `S ⊗ A`, that
is the pairs of units `(g, c) ∈ (S ⊗ A)ˣ × Sˣ` with `τ(g) g = c`, is represented by an affine group
scheme over `R`. If `2` is invertible in `R`, this group scheme is smooth.

The pairs `(g, c)` are the points of the group of units of the algebra `A × R`, and the similitudes
are the points fixed by the involution `(g, c) ↦ (c τ(g)⁻¹, c)` of this group. The group of units of
a finite free algebra is smooth, and fixed points under a finite group of invertible order are
smooth by Edixhoven's theorem (`TauCeti.CommHopfAlgCat.smoothCommHopfAlgProperty_fixedPoints`).

The hypothesis on `2` cannot be omitted. For `A = R × R` with the trivial involution, the
similitudes are the triples `(a, b, c)` with `a² = b² = c`. This group scheme is `𝔾ₘ × μ₂`, which is
smooth only if `2` is invertible in `R`.

No matrices and no forms are involved here. The group scheme
`TauCeti.EquivariantSimilitude.coordinateHopfAlgebra` is that of the matrices which commute with a
given set of matrices and scale a given bilinear form.

## Main definitions

* `TauCeti.UnitGroup.similitudeHopfAlgebra`: the coordinate ring of the group scheme of similitudes.
* `TauCeti.UnitGroup.similitudeInclusion`: its closed immersion into the group of units of `A × R`.
* `TauCeti.UnitGroup.similitudePointsMulEquiv`: its `S`-points are the similitudes of `S ⊗ A`.
* `TauCeti.UnitGroup.similitudeBasePointsMulEquiv`: its `R`-points are the similitudes of `A`.

## Main results

* `TauCeti.UnitGroup.similitudePointsMulEquiv_mapValue`: the description of the points is natural.
* `TauCeti.UnitGroup.smooth_similitudeHopfAlgebra`: the group scheme is smooth if `2` is invertible.

## References

* M.-A. Knus, A. Merkurjev, M. Rost, J.-P. Tignol, *The Book of Involutions* (1998), §23.
* B. Edixhoven, *Néron models and tame ramification*, Compositio Math. 81 (1992), §3.
-/

public section

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.UnitGroup

universe u

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]

section Ambient

variable (R A) (S : Type u) [CommRing S] [Algebra R S]

/-- The points of the group of units of `A × R`, for a finite free `R`-algebra `A`, are the pairs of
units `(g, c)` of `S ⊗ A` and `S`. -/
def prodBaseRingPointsMulEquiv :
    WithConv (coordinateHopfAlgebra R (A × R) →ₐ[R] S) ≃* (S ⊗[R] A)ˣ × Sˣ :=
  (pointsMulEquiv R (A × R) S).trans <| (prodMulEquiv R A R S).trans <|
    (Units.mapEquiv (Algebra.TensorProduct.comm R A S).toMulEquiv).prodCongr
      (Units.mapEquiv (Algebra.TensorProduct.lid R S).toMulEquiv)

variable {R A S}

/-- The first unit given by a point is the image of the point under the projection `A × R → A`. -/
@[simp]
theorem val_fst_prodBaseRingPointsMulEquiv
    (f : WithConv (coordinateHopfAlgebra R (A × R) →ₐ[R] S)) :
    ((prodBaseRingPointsMulEquiv R A S f).1 : S ⊗[R] A) =
      Algebra.TensorProduct.comm R A S (Algebra.TensorProduct.map (.fst R A R) (.id R S)
        (pointsMulEquiv R (A × R) S f : (A × R) ⊗[R] S)) := by
  simp [prodBaseRingPointsMulEquiv, MulEquiv.prodCongr_apply]

/-- The second unit given by a point is the image of the point under the projection `A × R → R`. -/
@[simp]
theorem val_snd_prodBaseRingPointsMulEquiv
    (f : WithConv (coordinateHopfAlgebra R (A × R) →ₐ[R] S)) :
    ((prodBaseRingPointsMulEquiv R A S f).2 : S) =
      Algebra.TensorProduct.lid R S (Algebra.TensorProduct.map (.snd R A R) (.id R S)
        (pointsMulEquiv R (A × R) S f : (A × R) ⊗[R] S)) := by
  simp [prodBaseRingPointsMulEquiv, MulEquiv.prodCongr_apply]

variable {T : Type u} [CommRing T] [Algebra R T]

/-- The description of the points of the group of units of `A × R` is natural. -/
theorem prodBaseRingPointsMulEquiv_mapValue (g : S →ₐ[R] T)
    (f : WithConv (coordinateHopfAlgebra R (A × R) →ₐ[R] S)) :
    prodBaseRingPointsMulEquiv R A T (AlgHom.mapValue g f) =
      (Units.map (Algebra.TensorProduct.map g (.id R A) : S ⊗[R] A →* T ⊗[R] A)).prodMap
        (Units.map (g : S →* T)) (prodBaseRingPointsMulEquiv R A S f) := by
  simp only [prodBaseRingPointsMulEquiv, MulEquiv.trans_apply, pointsMulEquiv_mapValue,
    prodMulEquiv_map, MulEquiv.prodCongr_apply, MonoidHom.coe_prodMap, Prod.map_apply]
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · simpa using Algebra.TensorProduct.comm_comp_map_apply _ _ _
  · simpa using DFunLike.congr_fun (Algebra.TensorProduct.lid_comp_map_id g) _

end Ambient

variable (τ : A ≃ₐ[R] Aᵐᵒᵖ)

/-- The endomorphism `(g, c) ↦ (c τ(g)⁻¹, c)` on the points of the group of units of `A × R`, with
values in the pairs of units. -/
private def similitudePointsHom (S : CommAlgCat.{u} R) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (A × R)) S →* (S ⊗[R] A)ˣ × Sˣ :=
  (τ.baseChangeOp S).similitudeInvolution.comp (prodBaseRingPointsMulEquiv R A S).toMonoidHom

private theorem similitudePointsHom_mapValue {S T : CommAlgCat.{u} R} (g : S ⟶ T)
    (x y : WithConv (coordinateHopfAlgebra R (A × R) →ₐ[R] S))
    (h : similitudePointsHom τ S x = prodBaseRingPointsMulEquiv R A S y) :
    similitudePointsHom τ T (AlgHom.mapValue g.hom x) =
      prodBaseRingPointsMulEquiv R A T (AlgHom.mapValue g.hom y) := by
  rw [prodBaseRingPointsMulEquiv_mapValue, ← h, similitudePointsHom, similitudePointsHom,
    MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
    prodBaseRingPointsMulEquiv_mapValue]
  simpa only [MonoidHom.comp_apply] using
    (DFunLike.congr_fun (τ.prodMap_comp_similitudeInvolution_baseChangeOp g.hom) _).symm

/-- The endomorphism of the coordinate ring of the group of units of `A × R` which is
`(g, c) ↦ (c τ(g)⁻¹, c)` on points. -/
def similitudeEnd :
    coordinateHopfAlgebra R (A × R) ⟶ coordinateHopfAlgebra R (A × R) :=
  CommHopfAlgCat.homOfPoints (fun S ↦ (S ⊗[R] A)ˣ × Sˣ) (fun S ↦ (similitudePointsHom τ S).toMulHom)
    (fun S ↦ prodBaseRingPointsMulEquiv R A S) (similitudePointsHom_mapValue τ)

/-- On points, `similitudeEnd` is the endomorphism `(g, c) ↦ (c τ(g)⁻¹, c)`. -/
theorem prodBaseRingPointsMulEquiv_mapDomain_similitudeEnd {S : Type u} [CommRing S] [Algebra R S]
    (f : WithConv (coordinateHopfAlgebra R (A × R) →ₐ[R] S)) :
    prodBaseRingPointsMulEquiv R A S (BialgHom.mapDomain (similitudeEnd τ).hom f) =
      (τ.baseChangeOp S).similitudeInvolution (prodBaseRingPointsMulEquiv R A S f) := by
  rw [BialgHom.mapDomain_apply, similitudeEnd]
  -- `similitudePointsHom τ S` is the composite of `similitudeInvolution` with
  -- `prodBaseRingPointsMulEquiv R A S` by definition
  exact CommHopfAlgCat.apply_comp_homOfPoints_self (fun S ↦ (S ⊗[R] A)ˣ × Sˣ)
    (fun S ↦ (similitudePointsHom τ S).toMulHom) (fun S ↦ prodBaseRingPointsMulEquiv R A S)
    (similitudePointsHom_mapValue τ) (.of R S) f

variable (hτ : ∀ a, τ (τ a).unop = MulOpposite.op a)

include hτ in
/-- If `τ` is an involution, so is `similitudeEnd τ`. -/
theorem similitudeEnd_comp_similitudeEnd : similitudeEnd τ ≫ similitudeEnd τ = 𝟙 _ := by
  refine CommHopfAlgCat.hom_ext_of_apply_points (fun S ↦ prodBaseRingPointsMulEquiv R A S)
    (fun S ↦ (prodBaseRingPointsMulEquiv R A S).injective) fun S x ↦ ?_
  rw [← BialgHom.mapDomain_apply, ← BialgHom.mapDomain_apply, _root_.CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.mapDomain_comp, BialgHom.mapDomain_id,
    MonoidHom.comp_apply, MonoidHom.id_apply, prodBaseRingPointsMulEquiv_mapDomain_similitudeEnd,
    prodBaseRingPointsMulEquiv_mapDomain_similitudeEnd,
    AlgEquiv.similitudeInvolution_similitudeInvolution _
      (AlgEquiv.baseChangeOp_unop_baseChangeOp S hτ)]

/-- The coordinate ring of the **group scheme of similitudes** of a finite free `R`-algebra `A` with
involution `τ`. It represents the pairs of units `(g, c)` of `S ⊗ A` and `S` with `τ(g) g = c`
(`similitudePointsMulEquiv`), and is defined as the fixed points of the involution
`(g, c) ↦ (c τ(g)⁻¹, c)` of the group of units of `A × R`. -/
def similitudeHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.fixedPoints fun θ ↦
    (involutionAction (similitudeEnd τ) (similitudeEnd_comp_similitudeEnd τ hτ) θ).asIso.hom

/-- The closed immersion `(g, c) ↦ (g, c)` of the group scheme of similitudes of `A` into the group
of units of `A × R`, on coordinate rings. -/
def similitudeInclusion : coordinateHopfAlgebra R (A × R) ⟶ similitudeHopfAlgebra τ hτ :=
  CommHopfAlgCat.mkFixedPoints _

/-- The map `similitudeInclusion` of coordinate rings is surjective. -/
theorem similitudeInclusion_surjective : Function.Surjective (similitudeInclusion τ hτ).hom :=
  CommHopfAlgCat.mkFixedPoints_surjective _

/-- If `2` is invertible in `R`, the group scheme of similitudes of a finite free `R`-algebra with
involution is smooth. -/
theorem smooth_similitudeHopfAlgebra (h2 : IsUnit (2 : R)) :
    Algebra.Smooth R (similitudeHopfAlgebra τ hτ) :=
  (smoothCommHopfAlgProperty_iff _).1 <| CommHopfAlgCat.smoothCommHopfAlgProperty_fixedPoints
    ((smoothCommHopfAlgProperty_iff _).2 inferInstance) _ (by simpa using h2)

section Points

variable (S : Type u) [CommRing S] [Algebra R S]

/-- A pair of units `(g, c)` of `S ⊗ A` and `S` comes from a point of the group scheme of
similitudes if and only if it is a similitude. -/
theorem map_prodBaseRingPointsMulEquiv_range_mapDomain_similitudeInclusion :
    (BialgHom.mapDomain (A := S) (similitudeInclusion τ hτ).hom).range.map
      (prodBaseRingPointsMulEquiv R A S).toMonoidHom = (τ.baseChangeOp S).similitudes := by
  ext x
  have h : (prodBaseRingPointsMulEquiv R A S).symm x ∈
      Set.range (BialgHom.mapDomain (A := S) (similitudeInclusion τ hτ).hom) ↔
        BialgHom.mapDomain (similitudeEnd τ).hom ((prodBaseRingPointsMulEquiv R A S).symm x) =
          (prodBaseRingPointsMulEquiv R A S).symm x :=
    Set.ext_iff.1 (CommHopfAlgCat.range_mapDomain_mkFixedPoints_involutionAction _
      (similitudeEnd_comp_similitudeEnd τ hτ) S) _
  rw [AlgEquiv.mem_similitudes_iff_similitudeInvolution_eq, Subgroup.mem_map_equiv,
    ← SetLike.mem_coe, MonoidHom.coe_range, h,
    ← (prodBaseRingPointsMulEquiv R A S).injective.eq_iff,
    prodBaseRingPointsMulEquiv_mapDomain_similitudeEnd, MulEquiv.apply_symm_apply]

/-- The `S`-points of the group scheme of similitudes of `A` are the similitudes of `S ⊗ A`. -/
def similitudePointsMulEquiv :
    WithConv (similitudeHopfAlgebra τ hτ →ₐ[R] S) ≃* (τ.baseChangeOp S).similitudes :=
  (MonoidHom.ofInjective (BialgHom.mapDomain_injective_of_surjective (A := S)
    (similitudeInclusion τ hτ).hom (similitudeInclusion_surjective τ hτ))).trans <|
    ((prodBaseRingPointsMulEquiv R A S).subgroupMap _).trans <| MulEquiv.subgroupCongr <|
      map_prodBaseRingPointsMulEquiv_range_mapDomain_similitudeInclusion τ hτ S

variable {S}

/-- The similitude given by a point is the pair of units given by its image in the group of units of
`A × R`. -/
theorem coe_similitudePointsMulEquiv (f : WithConv (similitudeHopfAlgebra τ hτ →ₐ[R] S)) :
    (similitudePointsMulEquiv τ hτ S f : (S ⊗[R] A)ˣ × Sˣ) =
      prodBaseRingPointsMulEquiv R A S (BialgHom.mapDomain (similitudeInclusion τ hτ).hom f) :=
  (rfl)

/-- The description of the points of the group scheme of similitudes is natural. -/
theorem similitudePointsMulEquiv_mapValue {T : Type u} [CommRing T] [Algebra R T] (g : S →ₐ[R] T)
    (f : WithConv (similitudeHopfAlgebra τ hτ →ₐ[R] S)) :
    similitudePointsMulEquiv τ hτ T (AlgHom.mapValue g f) =
      τ.similitudesBaseChangeMap g (similitudePointsMulEquiv τ hτ S f) :=
  Subtype.ext <| by
    rw [coe_similitudePointsMulEquiv, AlgEquiv.coe_similitudesBaseChangeMap,
      coe_similitudePointsMulEquiv, ← MonoidHom.comp_apply, BialgHom.mapValue_mapDomain,
      MonoidHom.comp_apply, prodBaseRingPointsMulEquiv_mapValue, MonoidHom.coe_prodMap,
      Prod.map_apply']

end Points

/-- The `R`-points of the group scheme of similitudes of `A` are the similitudes of `A`. -/
def similitudeBasePointsMulEquiv :
    WithConv (similitudeHopfAlgebra τ hτ →ₐ[R] R) ≃* τ.similitudes :=
  (similitudePointsMulEquiv τ hτ R).trans <|
    AlgEquiv.similitudesCongr (Algebra.TensorProduct.lid R A) fun z ↦ by
      induction z with
      | tmul r a => simp
      | add z z' hz hz' => simp [hz, hz']

/-- The similitude of `A` given by an `R`-point is obtained from that of `R ⊗ A` by contracting the
scalar factor. -/
theorem coe_similitudeBasePointsMulEquiv (f : WithConv (similitudeHopfAlgebra τ hτ →ₐ[R] R)) :
    (similitudeBasePointsMulEquiv τ hτ f : Aˣ × Rˣ) =
      (Units.mapEquiv (Algebra.TensorProduct.lid R A).toMulEquiv
        (similitudePointsMulEquiv τ hτ R f).val.1, (similitudePointsMulEquiv τ hτ R f).val.2) :=
  AlgEquiv.coe_similitudesCongr ..

end TauCeti.UnitGroup
