/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.HomogeneousChart.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.UniversalPoint
import TauCeti.Algebra.Module.Projective.FiniteOfDual
import TauCeti.LinearAlgebra.LinearMap.Coprod
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Charts of homogeneous spaces from complementary subgroups

Let `G` be an affine group with finite projective cotangent space and Lie algebra `𝔤`, and let `𝔭`
be a Lie subalgebra of `𝔤`. A homomorphism `N → G` is a point of `G` with values in the coordinate
ring of `N`. If the cotangent space of `N` is projective, and if the homomorphism is injective on
Lie algebras with image a complement of `𝔭`, then this point is a chart of the homogeneous space
`P \ G` in the sense of `LieSubalgebra.IsHomogeneousChart`. On this chart the Lie algebra of `N`
acts by its left-invariant derivations, without correction.

The example of interest is the big cell. A cocharacter `l` of `G` has a dynamic unipotent subgroup
`U(l)` and an opposite dynamic parabolic subgroup `P(-l)` with complementary Lie algebras, so the
inclusion of `U(l)` is a chart of `P(-l) \ G` if the cotangent space of `U(l)` is projective, which
holds when `G` is smooth. For a regular cocharacter of a split reductive group, `U(l)` is the
unipotent radical `N₊` of a Borel subgroup and `P(-l)` is the opposite Borel subgroup `B₋`. The
vector fields and the correction of this chart are then the action of `𝔤` on the functions of `N₊`,
the big cell of `B₋ \ G`, and its correction in `𝔟₋`.

## Main results

* `BialgHom.isHomogeneousChart_toConv`: a homomorphism `N → G` with `𝔤 = Lie N ⊕ 𝔭` is a chart, if
  the cotangent space of `N` is projective.
* `LieSubalgebra.IsHomogeneousChart.vectorField_dualCotangentMap` and
  `LieSubalgebra.IsHomogeneousChart.correction_dualCotangentMap`: on such a chart, `Lie N` acts by
  left-invariant derivations, with zero correction.
* `TauCeti.HopfIdeal.isHomogeneousChart_mkBialgHom`: closed subgroups with complementary Lie
  algebras, the first with projective cotangent space.
* `BialgHom.isHomogeneousChart_unipotent_parabolic_oppositeCocharacter`: **the big cell of a
  cocharacter is a chart**, if the cotangent space of `U(l)` is projective.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §5.2.
-/

public section

open scoped TensorProduct
open TauCeti Derivation TauCeti.Bialgebra WithConv

section Hom

variable {R H K : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [CommRing K] [HopfAlgebra R K]
  {𝔭 : LieSubalgebra R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  {φ : H →ₐc[R] K}

/-- **A complementary subgroup is a chart**: if the cotangent space of `N` is projective, a
homomorphism `φ` from `N` to `G` which is injective on Lie algebras, and whose image on Lie algebras
is a complement of `𝔭`, is a chart of `P \ G` with values in the coordinate ring of `N`. -/
theorem BialgHom.isHomogeneousChart_toConv [Module.Projective R (Bialgebra.CotangentSpace R K)]
    (φ : H →ₐc[R] K)
    (hφ : Function.Injective (dualCotangentMap φ))
    (h : IsCompl (LinearMap.range (dualCotangentMap φ)) 𝔭.toSubmodule) :
    𝔭.IsHomogeneousChart (toConv (φ : H →ₐ[R] K)) := by
  have : Module.Finite R (Bialgebra.CotangentSpace R K) :=
    .of_dualMap_injective (Bialgebra.cotangentSpaceMap φ) (by rwa [← dualCotangentMap_eq_dualMap])
  -- `Lie N × 𝔭 → 𝔤` is bijective, hence so is its extension of scalars to `K`.
  let s := (dualCotangentMap φ).coprod (𝔭.incl : 𝔭 →ₗ[R] _)
  have hrange : LinearMap.range (𝔭.incl : 𝔭 →ₗ[R] _) = 𝔭.toSubmodule :=
    Submodule.range_subtype 𝔭.toSubmodule
  have hs : Function.Bijective s :=
    LinearMap.bijective_coprod_iff.2 ⟨hφ, Subtype.val_injective, by rwa [hrange]⟩
  let e := ((universalLogDerivEquiv R K).prodCongr (.refl K (K ⊗[R] 𝔭))).trans <|
    (TensorProduct.prodRight R K K _ _).symm.trans
      ((LinearEquiv.ofBijective s hs).baseChange R K _ _)
  have he : 𝔭.homogeneousChartMap (toConv (φ : H →ₐ[R] K)) = e.toLinearMap := by
    refine LinearMap.ext fun ⟨D, β⟩ ↦ ?_
    have h₁ := lTensor_dualCotangentMap_scalarExtensionLogDeriv D φ (toConv (AlgHom.id R K))
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] at h₁
    have h₂ : 𝔭.incl.baseChange K β = (𝔭.incl : 𝔭 →ₗ[R] _).lTensor K β := by
      rw [← LieHom.coe_toLinearMap, LieHom.coe_baseChange, LinearMap.baseChange_eq_lTensor]
    have h₃ (z) : (LinearEquiv.ofBijective s hs).baseChange R K _ _ z = s.lTensor K z := by
      have hs' : (LinearEquiv.ofBijective s hs).toLinearMap = s :=
        LinearMap.ext fun x ↦ LinearEquiv.ofBijective_apply s x
      rw [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_baseChange, hs',
        LinearMap.baseChange_eq_lTensor]
    rw [LieSubalgebra.homogeneousChartMap_apply, ← h₁, h₂, ← universalLogDerivEquiv_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, h₃,
      TensorProduct.lTensor_coprod_prodRight_symm]
  rw [LieSubalgebra.isHomogeneousChart_iff, he]
  exact e.bijective

namespace LieSubalgebra.IsHomogeneousChart

variable (hg : 𝔭.IsHomogeneousChart (toConv (φ : H →ₐ[R] K)))

private theorem vectorField_eq_and_correction_eq_zero
    (y : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    hg.vectorField (dualCotangentMap φ y) =
        leftInvariantDerivation (cotangentLinearEquiv (B := R) y) ∧
      hg.correction (dualCotangentMap φ y) = 0 := by
  refine hg.vectorField_eq_and_correction_eq ?_
  rw [map_zero, add_zero, scalarExtensionLogDeriv_toConv_leftInvariantDerivation]

/-- **On the chart of a complementary subgroup `N`, the Lie algebra of `N` acts by left-invariant
derivations** of the coordinate ring of `N`. -/
@[simp]
theorem vectorField_dualCotangentMap (y : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    hg.vectorField (dualCotangentMap φ y) =
      leftInvariantDerivation (cotangentLinearEquiv (B := R) y) :=
  (hg.vectorField_eq_and_correction_eq_zero y).1

/-- On the chart of a complementary subgroup `N`, the Lie algebra of `N` has no correction. -/
@[simp]
theorem correction_dualCotangentMap (y : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    hg.correction (dualCotangentMap φ y) = 0 :=
  (hg.vectorField_eq_and_correction_eq_zero y).2

end LieSubalgebra.IsHomogeneousChart

end Hom

section Quotient

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **Closed subgroups with complementary Lie algebras**: if the Lie algebras of the closed
subgroups of `G` defined by `I` and `J` are complementary, and the cotangent space of the first
subgroup is projective, then the inclusion of the first is a chart for the Lie algebra of the
second. -/
theorem TauCeti.HopfIdeal.isHomogeneousChart_mkBialgHom (I J : HopfIdeal R H)
    [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
    (h : IsCompl (I.lieSubalgebra (B := R)).toSubmodule (J.lieSubalgebra (B := R)).toSubmodule) :
    LieSubalgebra.IsHomogeneousChart ((J.lieSubalgebra (B := R)).comap
        (cotangentDualLieEquiv (R := R) (H := H)).toLieHom)
      (toConv (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal : H →ₐ[R] H ⧸ I.toIdeal)) := by
  let e : Module.Dual R (Bialgebra.CotangentSpace R H) ≃ₗ[R] _ :=
    (cotangentDualLieEquiv (R := R) (H := H)).toLinearEquiv
  let π := Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal
  -- The differential of the quotient map, in terms of derivations.
  have hπ (y) : e (dualCotangentMap π y) =
      I.quotientLieHom (B := R) (cotangentLinearEquiv (B := R) y) := by
    rw [LieEquiv.coe_toLinearEquiv, cotangentDualLieEquiv_apply,
      cotangentLinearEquiv_dualCotangentMap, HopfIdeal.quotientLieHom_apply]
  have hrange : LinearMap.range (dualCotangentMap π) =
      (I.lieSubalgebra (B := R)).toSubmodule.comap (e : _ →ₗ[R] _) := by
    ext x
    rw [Submodule.mem_comap, LieSubalgebra.mem_toSubmodule, HopfIdeal.lieSubalgebra_eq_range,
      LieHom.mem_range, LinearEquiv.coe_toLinearMap]
    refine ⟨?_, fun ⟨d, hd⟩ ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (hπ y).symm⟩
    · refine ⟨(cotangentLinearEquiv (B := R)).symm d, e.injective ?_⟩
      rw [hπ, LinearEquiv.apply_symm_apply, hd]
  refine BialgHom.isHomogeneousChart_toConv π (fun y z hyz ↦ ?_) ?_
  · have h' := congrArg e hyz
    rw [hπ, hπ] at h'
    exact (cotangentLinearEquiv (B := R)).injective (I.quotientLieHom_injective h')
  · have hcomap : ((J.lieSubalgebra (B := R)).comap
        (cotangentDualLieEquiv (R := R) (H := H)).toLieHom).toSubmodule =
          (J.lieSubalgebra (B := R)).toSubmodule.comap (e : _ →ₗ[R] _) := by
      ext x
      simp [e]
    rw [hrange, hcomap, ← Submodule.orderIsoMapComap_symm_apply,
      ← Submodule.orderIsoMapComap_symm_apply]
    exact (Submodule.orderIsoMapComap e).symm.isCompl h

end Quotient

namespace BialgHom

open scoped LaurentPolynomial
open TauCeti TauCeti.Cocharacter

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The big cell of a cocharacter is a chart**: for a cocharacter `l` of `G`, the inclusion of the
dynamic unipotent subgroup `U(l)` is a chart for the Lie algebra of the opposite dynamic parabolic
subgroup `P(-l)`, if the cotangent space of `U(l)` is projective. This is automatic when `G` is
smooth, since `U(l)` is then smooth. -/
theorem isHomogeneousChart_unipotent_parabolic_oppositeCocharacter (l : H →ₐc[R] R[T;T⁻¹])
    [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal))] :
    LieSubalgebra.IsHomogeneousChart
      (((parabolicDefiningHopfIdeal l.oppositeCocharacter).lieSubalgebra (B := R)).comap
        (cotangentDualLieEquiv (R := R) (H := H)).toLieHom)
      (toConv (Bialgebra.Quotient.mkBialgHom (R := R) l.unipotentDefiningHopfIdeal.toIdeal :
        H →ₐ[R] H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) :=
  HopfIdeal.isHomogeneousChart_mkBialgHom _ _
    l.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter

end BialgHom
