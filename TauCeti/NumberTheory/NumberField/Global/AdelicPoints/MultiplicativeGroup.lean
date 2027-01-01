/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GlobalPoints
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Right
import TauCeti.Algebra.Polynomial.Laurent.Adjoin
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct.Independence
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.NormedAlgebra
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact

/-!
# The adelic points of `𝔾ₘ` and the ideles

Let `R` be a Dedekind domain with fraction field `K`. The points of `𝔾ₘ = Spec K[T;T⁻¹]` with
values in a topological `K`-algebra `A` are the units of `A`, as a topological group
(`TauCeti.MultiplicativeGroup.pointsContinuousMulEquiv`), so the adelic points of `𝔾ₘ` are the
ideles and its finite adelic points are the finite ideles. This file compares this description with
the description of the finite adelic points of an affine group as a restricted product of local
points.

The multiplicative group over the `S`-integers of `K` is an integral model of `𝔾ₘ` away from any
set `S` of height one primes of `R` (`TauCeti.IntegralModel.SIntegerModel.multiplicativeGroup`).
At a place `v ∉ S` its integral points are the local units `𝒪_vˣ`, and its global `T`-integral
points are the `T`-units of `K`: for both, the coordinate and its inverse must be integral.

For every integral model `M` of `𝔾ₘ` away from a finite set of places, the restricting subgroups are
therefore `𝒪_vˣ` at almost all places, and reading local points as units identifies the restricted
product of the local points with `Πʳ v, [K_vˣ, 𝒪_vˣ]`. With this identification, the comparison of
`𝔾ₘ(𝔸_{K,f})` with the restricted product for `M` is the classical description of the finite ideles
as the restricted product of the groups `K_vˣ` with respect to `𝒪_vˣ`
(`IsDedekindDomain.FiniteAdeleRing.unitsContinuousMulEquiv`, whose underlying map is Mathlib's
`RestrictedProduct.unitsEquiv`).

Automorphic forms use the coordinates `∏_w 𝔾ₘ(K_w) × 𝔾ₘ(𝔸_{K,f})` with `w` running over the infinite
places. The last part describes the idele class of a point in these coordinates. For a number field
it shows that the rational points have finite index modulo every open subgroup of the finite adelic
points, and that a maximal compact subgroup of `∏_w 𝔾ₘ(K_w)` meets every connected component.

## Main declarations

* `TauCeti.MultiplicativeGroup.pointsMulEquiv_diagonal`,
  `TauCeti.MultiplicativeGroup.pointsMulEquiv_finiteDiagonal`: rational points of `𝔾ₘ` are the
  principal ideles. The neighbouring lemmas say that the projections of the adelic points of `𝔾ₘ`
  to the finite adelic points and to the local points are the coordinate maps of the ideles.
* `TauCeti.IntegralModel.SIntegerModel.multiplicativeGroup`: the standard model of `𝔾ₘ`.
* `TauCeti.IntegralModel.SIntegerModel.mem_localPoints_multiplicativeGroup_iff`: its integral
  points at a place `v ∉ S` are the local units `𝒪_vˣ`.
* `TauCeti.IntegralModel.SIntegerModel.mem_globalPoints_multiplicativeGroup_iff`: its `T`-integral
  points are the `T`-units of `K`.
* `TauCeti.IntegralModel.SIntegerModel.mem_productLevel_multiplicativeGroup_iff`: the product of
  its restricting subgroups is the group of `S`-integral finite ideles.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductUnitsContinuousMulEquiv`: for any model of
  `𝔾ₘ` away from a finite set of places, the restricted product of the local points is
  `Πʳ v, [K_vˣ, 𝒪_vˣ]`.
* `restrictedProductContinuousMulEquiv_trans_restrictedProductUnitsContinuousMulEquiv`, in the same
  namespace: the restricted-product comparison for `𝔾ₘ` is that of the finite ideles.
* `TauCeti.AdelicPoints.toIdeleClass R K`: the idele class of an adelic point of `𝔾ₘ`, in the
  coordinates for automorphic forms.
* `TauCeti.AdelicPoints.finiteIndex_map_snd_rationalSubgroupOfInfinitePlacesFinite_sup`: the
  rational points of `𝔾ₘ` have finite index modulo every open subgroup of the finite adelic points.
* `TauCeti.AdelicPoints.connectedComponentOfOne_sup_eq_top_of_maximal_isCompact`: a maximal compact
  subgroup of `∏_w 𝔾ₘ(K_w)` meets every connected component.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.6, pp. 6–8.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.3, p. 7.
-/

public section

open IsDedekindDomain Filter NumberField TensorProduct WithConv
open scoped LaurentPolynomial NumberField NumberField.InfinitePlace.Completion RestrictedProduct

namespace TauCeti

universe u

/-! ### Projections and rational points -/

namespace MultiplicativeGroup

open AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Rational points of `𝔾ₘ` are principal ideles.** The idele of the diagonal image of a rational
point is the principal idele of the corresponding element of `Kˣ`. -/
theorem pointsMulEquiv_diagonal (g : WithConv (K[T;T⁻¹] →ₐ[K] K)) :
    pointsMulEquiv (diagonal R K K[T;T⁻¹] g) = IdeleGroup.unitEmbedding R K (pointsMulEquiv g) := by
  rw [diagonal_def, pointsMulEquiv_mapValue]
  exact Units.ext (by simp)

/-- The finite idele of the finite diagonal image of a rational point of `𝔾ₘ` is the principal
finite idele of the corresponding element of `Kˣ`. -/
theorem pointsMulEquiv_finiteDiagonal (g : WithConv (K[T;T⁻¹] →ₐ[K] K)) :
    pointsMulEquiv (finiteDiagonal R K K[T;T⁻¹] g) =
      FiniteAdeleRing.unitEmbedding R K (pointsMulEquiv g) := by
  rw [finiteDiagonal_def, pointsMulEquiv_mapValue]
  exact Units.ext (by simp)

/-- The finite idele of the finite component of an adelic point of `𝔾ₘ` is the finite component of
its idele. -/
theorem pointsMulEquiv_finiteProjection (x : AdelicPoints R K K[T;T⁻¹]) :
    pointsMulEquiv (finiteProjection R K K[T;T⁻¹] x) =
      IdeleGroup.toFiniteIdele R K (pointsMulEquiv x) := by
  rw [finiteProjection_def, pointsMulEquiv_mapValue]
  generalize pointsMulEquiv x = u
  exact Units.ext (by simp)

/-- The unit of the local component at `v` of a finite adelic point of `𝔾ₘ` is the coordinate at
`v` of its finite idele. -/
theorem pointsMulEquiv_finiteLocalProjection (v : HeightOneSpectrum R)
    (x : FiniteAdelicPoints R K K[T;T⁻¹]) :
    pointsMulEquiv (finiteLocalProjection R K K[T;T⁻¹] v x) =
      FiniteAdeleRing.unitsProj K v (pointsMulEquiv x) := by
  rw [finiteLocalProjection_def, pointsMulEquiv_mapValue]
  generalize pointsMulEquiv x = u
  exact Units.ext (by simp)

/-- The unit of the local component at a finite place `v` of an adelic point of `𝔾ₘ` is the
coordinate at `v` of its idele. -/
theorem pointsMulEquiv_localProjection (v : HeightOneSpectrum R) (x : AdelicPoints R K K[T;T⁻¹]) :
    pointsMulEquiv (localProjection R K K[T;T⁻¹] v x) = v.ideleFiniteCoord (pointsMulEquiv x) := by
  rw [localProjection_apply, pointsMulEquiv_finiteLocalProjection, pointsMulEquiv_finiteProjection]
  generalize pointsMulEquiv x = u
  exact Units.ext (by simp)

/-- The unit of the local component at an infinite place `w` of an adelic point of `𝔾ₘ` is the
coordinate at `w` of its idele. -/
theorem pointsMulEquiv_infinitePlaceProjection (w : InfinitePlace K)
    (x : AdelicPoints R K K[T;T⁻¹]) :
    pointsMulEquiv (infinitePlaceProjection R K K[T;T⁻¹] w x) =
      w.ideleInfiniteCoord (pointsMulEquiv x) :=
  Units.ext <| by
    rw [← ofConv_T_one, infinitePlaceProjection_apply_apply, ofConv_T_one,
      InfinitePlace.coe_ideleInfiniteCoord]

end MultiplicativeGroup

/-! ### The standard integral model -/

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace IntegralModel.SIntegerModel

open AdelicPoints

/-- **The standard integral model of `𝔾ₘ`** away from a set `S` of places: the multiplicative group
over the `S`-integers. -/
@[expose] noncomputable def multiplicativeGroup (S : Set (HeightOneSpectrum R)) :
    SIntegerModel R K K[T;T⁻¹] S where
  coord := _root_.CommHopfAlgCat.of (S.integer K) (S.integer K)[T;T⁻¹]
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  genericFiberEquiv := AddMonoidAlgebra.scalarTensorBialgEquiv (S.integer K) K

/-- The coordinate algebra of the standard model of `𝔾ₘ` is the algebra of Laurent polynomials over
the `S`-integers. -/
@[simp]
theorem multiplicativeGroup_coord (S : Set (HeightOneSpectrum R)) :
    (multiplicativeGroup K S).coord =
      _root_.CommHopfAlgCat.of (S.integer K) (S.integer K)[T;T⁻¹] :=
  (rfl)

/-- The generic fibre isomorphism of the standard model of `𝔾ₘ` acts as the base change isomorphism
of the algebra of Laurent polynomials. -/
@[simp]
theorem multiplicativeGroup_genericFiberEquiv_apply (S : Set (HeightOneSpectrum R))
    (x : K ⊗[S.integer K] (multiplicativeGroup K S).coord) :
    (multiplicativeGroup K S).genericFiberEquiv x =
      AddMonoidAlgebra.scalarTensorBialgEquiv (S.integer K) K x :=
  (rfl)

variable {K} {S T : Set (HeightOneSpectrum R)}

/-- The generic fibre isomorphism of the standard model of `𝔾ₘ` sends `1 ⊗ Tⁿ` to `Tⁿ`. -/
theorem multiplicativeGroup_genericFiberEquiv_one_tmul_T (n : ℤ) :
    (multiplicativeGroup K S).genericFiberEquiv
        (1 ⊗ₜ (LaurentPolynomial.T n : (S.integer K)[T;T⁻¹])) = LaurentPolynomial.T n :=
  -- `Tⁿ` is by definition the monomial `single n 1`, over both rings.
  (multiplicativeGroup_genericFiberEquiv_apply K S _).trans <|
    (congrArg (AddMonoidAlgebra.scalarTensorBialgEquiv (S.integer K) K (G := ℤ))
      (AddMonoidAlgebra.scalarTensorBialgEquiv_symm_single (S.integer K) K n 1)).symm.trans
      (BialgEquiv.apply_symm_apply _ _)

/-- A condition on the values of a point of `𝔾ₘ` at the two generators `T` and `T⁻¹` of the standard
model is the condition on the corresponding unit and on its inverse. -/
private theorem forall_mem_T_iff {A : Type*} [CommRing A] [Algebra K A] {P : A → Prop}
    (g : WithConv (K[T;T⁻¹] →ₐ[K] A)) :
    (∀ a ∈ ({LaurentPolynomial.T 1, LaurentPolynomial.T (-1)} : Set (S.integer K)[T;T⁻¹]),
        P (g ((multiplicativeGroup K S).genericFiberEquiv (1 ⊗ₜ a)))) ↔
      P (MultiplicativeGroup.pointsMulEquiv g) ∧
        P ((MultiplicativeGroup.pointsMulEquiv g)⁻¹ : Aˣ) := by
  rw [← MultiplicativeGroup.ofConv_T_one, ← MultiplicativeGroup.ofConv_T_neg_one,
    ← multiplicativeGroup_genericFiberEquiv_one_tmul_T (S := S),
    ← multiplicativeGroup_genericFiberEquiv_one_tmul_T (S := S)]
  exact Set.forall_mem_insert.trans (and_congr_right' Set.forall_mem_singleton)

/-- **The integral points of the standard model of `𝔾ₘ` are the local units `𝒪_vˣ`.** At a place
`v ∉ S`, a local point of `𝔾ₘ` is integral for the standard model exactly when the corresponding
unit of `K_v` and its inverse lie in `𝒪_v`. -/
theorem mem_localPoints_multiplicativeGroup_iff {v : HeightOneSpectrum R} (hv : v ∉ S)
    {g : LocalPoints R K K[T;T⁻¹] v} :
    g ∈ (multiplicativeGroup K S).localPoints v hv ↔
      MultiplicativeGroup.pointsMulEquiv g ∈
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  rw [Submonoid.mem_units_iff, ← SetLike.mem_coe, ← SetLike.mem_coe, Submonoid.coe_ofClass,
    SetLike.mem_coe, SetLike.mem_coe]
  exact (mem_localPoints_iff_of_adjoin_eq_top _ v hv
    (LaurentPolynomial.adjoin_T_one_T_neg_one (S.integer K))).trans (forall_mem_T_iff g)

/-- **The global integral points of the standard model of `𝔾ₘ` are the `T`-units.** A rational
point of `𝔾ₘ` is `T`-integral for the standard model away from `S ⊆ T` exactly when the
corresponding element of `Kˣ` is a `T`-unit. -/
theorem mem_globalPoints_multiplicativeGroup_iff (h : S ⊆ T) {g : WithConv (K[T;T⁻¹] →ₐ[K] K)} :
    g ∈ (multiplicativeGroup K S).globalPoints T h ↔
      MultiplicativeGroup.pointsMulEquiv g ∈ T.unit K := by
  rw [Set.unit_eq_units_integer, Submonoid.mem_units_iff, Subsemiring.mem_toSubmonoid,
    Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring, Subalgebra.mem_toSubsemiring]
  exact (mem_globalPoints_iff_of_adjoin_eq_top _ h
    (LaurentPolynomial.adjoin_T_one_T_neg_one (S.integer K))).trans (forall_mem_T_iff g)

/-- **The product of the restricting subgroups of the standard model of `𝔾ₘ`** is the group of
`S`-integral finite ideles: those which are units of `𝒪_v` at every place `v ∉ S`. For `S = ∅` this
is the group `∏_v 𝒪_vˣ` of everywhere-integral units. -/
theorem mem_productLevel_multiplicativeGroup_iff {x : FiniteAdelicPoints R K K[T;T⁻¹]} :
    x ∈ productLevel (multiplicativeGroup K S).level ↔
      MultiplicativeGroup.pointsMulEquiv x ∈ FiniteAdeleRing.sIntegralUnits R K S := by
  rw [mem_productLevel, FiniteAdeleRing.mem_sIntegralUnits_iff_mem_sIntegralAdeles,
    FiniteAdeleRing.mem_sIntegralAdeles, FiniteAdeleRing.mem_sIntegralAdeles, ← forall₂_and]
  refine forall_congr' fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp [hv]
  · rw [level_of_notMem _ hv, mem_localPoints_multiplicativeGroup_iff,
      MultiplicativeGroup.pointsMulEquiv_finiteLocalProjection, Submonoid.mem_units_iff, ← map_inv,
      FiniteAdeleRing.coe_unitsProj_apply, FiniteAdeleRing.coe_unitsProj_apply]
    simp only [hv, not_false_eq_true, forall_const, ← SetLike.mem_coe, Submonoid.coe_ofClass]

/-! ### The restricted product -/

variable (M : SIntegerModel R K K[T;T⁻¹] S)

/-- For any integral model of `𝔾ₘ` away from a finite set of places, reading local points as units
carries the restricting subgroup bijectively onto `𝒪_vˣ` at almost all places `v`. -/
theorem eventually_bijOn_pointsMulEquiv_level (hS : S.Finite) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite,
      Set.BijOn (MultiplicativeGroup.pointsMulEquiv (R := K) (A := v.adicCompletion K))
        (M.level v) (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  filter_upwards [M.eventually_level_eq (multiplicativeGroup K ∅) hS Set.finite_empty] with v hv
  rw [hv, level_of_notMem _ (Set.notMem_empty v)]
  exact MultiplicativeGroup.pointsMulEquiv.toEquiv.bijOn fun _ ↦
    (mem_localPoints_multiplicativeGroup_iff (Set.notMem_empty v)).symm

/-- **The restricted product of the local points of `𝔾ₘ`.** For any integral model of `𝔾ₘ` away from
a finite set of places, reading local points as units is an isomorphism of topological groups from
the restricted product of the local points to `Πʳ v, [K_vˣ, 𝒪_vˣ]`. -/
noncomputable def restrictedProductUnitsContinuousMulEquiv (hS : S.Finite) :
    (Πʳ v, [LocalPoints R K K[T;T⁻¹] v, M.level v]) ≃ₜ*
      Πʳ v : HeightOneSpectrum R,
        [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units] :=
  restrictedProductCongrRightContinuousMulEquiv _ _
    (fun v ↦ MultiplicativeGroup.pointsContinuousMulEquiv K (v.adicCompletion K))
    ((M.eventually_bijOn_pointsMulEquiv_level hS).mono fun _ hv ↦ hv.congr fun g _ ↦
      (MultiplicativeGroup.pointsContinuousMulEquiv_apply g).symm)

/-- The component at `v` of the image of a family of local points of `𝔾ₘ` is the unit of its
component at `v`. -/
@[simp]
theorem restrictedProductUnitsContinuousMulEquiv_apply (hS : S.Finite)
    (y : Πʳ v, [LocalPoints R K K[T;T⁻¹] v, M.level v]) (v : HeightOneSpectrum R) :
    M.restrictedProductUnitsContinuousMulEquiv hS y v =
      MultiplicativeGroup.pointsMulEquiv (y v) :=
  (restrictedProductCongrRightContinuousMulEquiv_apply _ _ _ _ y v).trans
    (MultiplicativeGroup.pointsContinuousMulEquiv_apply _)

/-- The component at `v` of the family of local points of `𝔾ₘ` attached to a family of local units
is the point of the unit at `v`. -/
@[simp]
theorem restrictedProductUnitsContinuousMulEquiv_symm_apply (hS : S.Finite)
    (y : Πʳ v : HeightOneSpectrum R,
      [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units])
    (v : HeightOneSpectrum R) :
    (M.restrictedProductUnitsContinuousMulEquiv hS).symm y v =
      (MultiplicativeGroup.pointsMulEquiv (R := K)).symm (y v) :=
  (restrictedProductCongrRightContinuousMulEquiv_symm_apply _ _ _ _ y v).trans
    (MultiplicativeGroup.pointsContinuousMulEquiv_symm_apply _)

/-- **The finite adelic points of `𝔾ₘ` as a restricted product are the finite ideles as a
restricted product.** For any integral model of `𝔾ₘ` away from a finite set of places, the
comparison of `𝔾ₘ(𝔸_{K,f})` with the restricted product of the local points, followed by the
identification of the latter with `Πʳ v, [K_vˣ, 𝒪_vˣ]`, is the identification of `𝔾ₘ(𝔸_{K,f})` with
the finite ideles followed by `RestrictedProduct.unitsEquiv` ([Borel], §1.3). -/
theorem restrictedProductContinuousMulEquiv_trans_restrictedProductUnitsContinuousMulEquiv
    (hS : S.Finite) :
    (M.restrictedProductContinuousMulEquiv hS).trans
        (M.restrictedProductUnitsContinuousMulEquiv hS) =
      (MultiplicativeGroup.pointsContinuousMulEquiv K (FiniteAdeleRing R K)).trans
        (FiniteAdeleRing.unitsContinuousMulEquiv R K) := by
  ext x v : 3
  rw [ContinuousMulEquiv.trans_apply, restrictedProductUnitsContinuousMulEquiv_apply,
    restrictedProductContinuousMulEquiv_apply,
    MultiplicativeGroup.pointsMulEquiv_finiteLocalProjection, FiniteAdeleRing.coe_unitsProj_apply,
    ContinuousMulEquiv.trans_apply, FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply,
    MultiplicativeGroup.pointsContinuousMulEquiv_apply]

/-- For any integral model of `𝔾ₘ` away from a finite set of places, the finite idele concentrated
at one place `v`, with coordinate `1` at every other place, corresponds to the single-place element
of the restricted product of the local points. Here `laurentEval` gives the `simp` normal form of
`MultiplicativeGroup.pointsMulEquiv.symm`. -/
@[simp]
theorem restrictedProductContinuousMulEquiv_unitsOfAdicCompletion
    [DecidableEq (HeightOneSpectrum R)] (hS : S.Finite) (v : HeightOneSpectrum R)
    (a : (v.adicCompletion K)ˣ) :
    M.restrictedProductContinuousMulEquiv hS
        (toConv (laurentEval (R := K) (FiniteAdeleRing.unitsOfAdicCompletion K v a))) =
      RestrictedProduct.mulSingle M.level v (toConv (laurentEval (R := K) a)) := by
  ext w : 1
  apply MultiplicativeGroup.pointsMulEquiv.injective
  rw [restrictedProductContinuousMulEquiv_apply,
    MultiplicativeGroup.pointsMulEquiv_finiteLocalProjection,
    ← MultiplicativeGroup.pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]
  by_cases hw : w = v
  · subst w
    rw [FiniteAdeleRing.unitsProj_unitsOfAdicCompletion, RestrictedProduct.mulSingle_eq_same,
      ← MultiplicativeGroup.pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]
  · rw [FiniteAdeleRing.unitsProj_unitsOfAdicCompletion_of_ne hw,
      RestrictedProduct.mulSingle_eq_of_ne _ _ hw, map_one]

end IntegralModel.SIntegerModel

/-! ### Idele classes in the coordinates for automorphic forms -/

namespace AdelicPoints

open PointTopology MultiplicativeGroup

section IdeleClass

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (R K) in
/-- The idele class of an adelic point of `𝔾ₘ`, in the coordinates for automorphic forms. -/
noncomputable def toIdeleClass : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ×
    FiniteAdelicPoints R K K[T;T⁻¹] →ₜ* IdeleClassGroup R K where
  toMonoidHom := (QuotientGroup.mk' _).comp
    ((pointsContinuousMulEquiv K (AdeleRing R K)).toMonoidHom.comp
      (infinitePlacesFiniteContinuousMulEquiv R K K[T;T⁻¹]).symm.toMonoidHom)
  continuous_toFun := QuotientGroup.continuous_mk.comp <|
    (pointsContinuousMulEquiv K (AdeleRing R K)).continuous.comp
      (infinitePlacesFiniteContinuousMulEquiv R K K[T;T⁻¹]).symm.continuous

theorem toIdeleClass_apply
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints R K K[T;T⁻¹]) :
    toIdeleClass R K p = (pointsMulEquiv
      ((infinitePlacesFiniteContinuousMulEquiv R K K[T;T⁻¹]).symm p) :
        IdeleGroup R K) :=
  congrArg _ (pointsContinuousMulEquiv_apply _)

@[simp]
theorem toIdeleClass_infinitePlacesFiniteContinuousMulEquiv
    (x : AdelicPoints R K K[T;T⁻¹]) :
    toIdeleClass R K (infinitePlacesFiniteContinuousMulEquiv R K K[T;T⁻¹] x) =
      (pointsMulEquiv x : IdeleGroup R K) := by
  rw [toIdeleClass_apply, ContinuousMulEquiv.symm_apply_apply]

variable (R K) in
/-- The idele class group carries the quotient topology from the adelic points of `𝔾ₘ`. -/
theorem isQuotientMap_toIdeleClass : Topology.IsQuotientMap (toIdeleClass R K) :=
  (QuotientGroup.isQuotientMap_mk _).comp <|
    (pointsContinuousMulEquiv K (AdeleRing R K)).toHomeomorph.isQuotientMap.comp
      (infinitePlacesFiniteContinuousMulEquiv R K K[T;T⁻¹]).symm.toHomeomorph.isQuotientMap

/-- The idele class of an adelic point of `𝔾ₘ` is trivial exactly when the point is rational. -/
theorem toIdeleClass_eq_one_iff
    {p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints R K K[T;T⁻¹]} :
    toIdeleClass R K p = 1 ↔ p ∈ rationalSubgroupOfInfinitePlacesFinite R K K[T;T⁻¹] := by
  rw [toIdeleClass_apply, QuotientGroup.eq_one_iff, IdeleGroup.principalSubgroup,
    MonoidHom.mem_range, ← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite,
    ← Set.range_comp, Set.mem_range, (pointsMulEquiv (R := K) (A := K)).surjective.exists]
  refine exists_congr fun γ ↦ ?_
  rw [← pointsMulEquiv_diagonal, pointsMulEquiv.injective.eq_iff, Function.comp_apply,
    ← (infinitePlacesFiniteContinuousMulEquiv R K K[T;T⁻¹]).injective.eq_iff,
    ContinuousMulEquiv.apply_symm_apply]

end IdeleClass

/-! ### Rational points and maximal compact subgroups -/

variable {K : Type*} [Field K]

variable (K) in
/-- **The rational points of `𝔾ₘ` have finite index modulo every open subgroup** of the finite
adelic points, by the finiteness of the class group. -/
theorem finiteIndex_map_snd_rationalSubgroupOfInfinitePlacesFinite_sup
    [NumberField K] (J : OpenSubgroup (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])) :
    ((rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹]).map (MonoidHom.snd _ _) ⊔
      J).FiniteIndex := by
  let e := pointsContinuousMulEquiv K (FiniteAdeleRing (𝓞 K) K)
  set H := (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹]).map (MonoidHom.snd _ _) ⊔
      J.toSubgroup
  have hH : IsOpen (H : Set (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])) :=
    Subgroup.isOpen_mono le_sup_right J.isOpen
  have : (H.comap e.symm.toMonoidHom).FiniteIndex :=
    finiteIndex_of_isOpen_of_totallyPositiveUnits_le (hH.preimage e.symm.continuous)
      fun x _ ↦ Subgroup.mem_sup_left <|
        ⟨_, infinitePlacesFiniteContinuousMulEquiv_diagonal_mem (pointsMulEquiv.symm x),
          e.injective <| by
            rw [MonoidHom.coe_snd, infinitePlacesFiniteContinuousMulEquiv_diagonal,
              pointsContinuousMulEquiv_apply, pointsMulEquiv_finiteDiagonal,
              MulEquiv.apply_symm_apply]
            exact (e.apply_symm_apply _).symm⟩
  have h : H = (H.comap e.symm.toMonoidHom).comap e.toMonoidHom := by
    ext x
    simp
  rw [h]
  infer_instance

variable {U : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)}

/-- A maximal compact subgroup of `∏_w 𝔾ₘ(K_w)` contains all families of elements of absolute value
one. -/
theorem mem_of_maximal_isCompact_of_forall_norm_eq_one
    (hU : Maximal (fun U : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ↦
      IsCompact (U : Set (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w))) U)
    {y : ∀ w, InfiniteLocalPoints K K[T;T⁻¹] w}
    (hy : ∀ w, ‖(pointsMulEquiv (y w) : w.Completion)‖ = 1) : y ∈ U := by
  -- The family `y` lies in a compact subgroup `P`, and the group is commutative.
  let P : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) :=
    Subgroup.pi Set.univ fun w ↦ (Subgroup.zpowers (y w)).topologicalClosure
  have hP : IsCompact (P : Set (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)) := by
    rw [Subgroup.coe_pi]
    exact isCompact_univ_pi fun w ↦ (isCompact_closure_zpowers_iff_norm_eq_one (y w)).2 (hy w)
  exact Subgroup.le_of_maximal_isCompact hU hP Subgroup.le_normalizer_of_normal <|
    (Subgroup.mem_pi _).2 fun w _ ↦ subset_closure (Subgroup.mem_zpowers (y w))

/-- **A maximal compact subgroup of `∏_w 𝔾ₘ(K_w)` meets every connected component**: every family is
the product of a family of positive real numbers, which form a connected subgroup, and a family of
elements of absolute value one. -/
theorem connectedComponentOfOne_sup_eq_top_of_maximal_isCompact
    (hU : Maximal (fun U : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ↦
      IsCompact (U : Set (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w))) U) :
    Subgroup.connectedComponentOfOne (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ⊔ U = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  -- The path `t ↦ c t` leads through the positive real numbers from `1` to the absolute values
  -- of `x`.
  let r (t : ℝ) (w : InfinitePlace K) : ℝˣ :=
    Units.mk0 (Real.exp (t * Real.log ‖(pointsMulEquiv (x w) : w.Completion)‖)) (Real.exp_ne_zero _)
  let c (t : ℝ) (w : InfinitePlace K) : InfiniteLocalPoints K K[T;T⁻¹] w :=
    (pointsContinuousMulEquiv K w.Completion).symm (Units.map (algebraMap ℝ w.Completion) (r t w))
  have hc : Continuous c := by
    refine continuous_pi fun w ↦ (pointsContinuousMulEquiv K w.Completion).symm.continuous.comp ?_
    refine (Units.continuous_map (continuous_algebraMap ℝ w.Completion)).comp ?_
    exact Units.isEmbedding_val₀.continuous_iff.2
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  have hc0 : c 0 = 1 := by
    ext1 w
    have h : r 0 w = 1 := Units.ext (by simp [r])
    simp only [c, h, map_one, Pi.one_apply]
  have hc1 : c 1 ∈ Subgroup.connectedComponentOfOne (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) :=
    (isPreconnected_range hc).subset_connectedComponent ⟨0, hc0⟩ ⟨1, rfl⟩
  have hx : (c 1)⁻¹ * x ∈ U := mem_of_maximal_isCompact_of_forall_norm_eq_one hU fun w ↦ by
    have h0 : ‖(pointsMulEquiv (x w) : w.Completion)‖ ≠ 0 := norm_ne_zero_iff.2 (Units.ne_zero _)
    have hcw : pointsMulEquiv (c 1 w) = Units.map (algebraMap ℝ w.Completion) (r 1 w) :=
      (pointsContinuousMulEquiv_apply _).symm.trans (ContinuousMulEquiv.apply_symm_apply _ _)
    rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, hcw, Units.val_mul, norm_mul,
      Units.val_inv_eq_inv_val, norm_inv, Units.coe_map, MonoidHom.coe_ofClass, norm_algebraMap',
      Units.val_mk0, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_log (norm_pos_iff.2 (Units.ne_zero _)), inv_mul_cancel₀ h0]
  simpa using Subgroup.mul_mem_sup hc1 hx

end AdelicPoints

end TauCeti
