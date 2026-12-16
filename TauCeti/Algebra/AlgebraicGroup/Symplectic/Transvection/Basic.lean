/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Scheme
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection
import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion

/-!
# Symplectic transvections as morphisms of group schemes

For a fixed direction `v`, the matrices `1 + r v (vᵀ J)` form a natural
family of homomorphisms from the additive group to the symplectic group.
A vector pairing to one with `v` recovers the parameter from the matrix
entries, making the group-scheme morphism a closed immersion. Such a partner
exists for every nonzero direction over a field.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {m : ℕ}

namespace Symplectic

open GLSymplecticFin

variable (v : Fin (m + m) → R)

/-- The transvection subgroup on algebra-valued points, with direction extended from the base. -/
noncomputable def transvectionPoints {A : Type w} [CommRing A] [Algebra R A] :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R m →ₐ[R] A) :=
  (pointsMulEquiv R m (A := A)).symm.toMonoidHom.comp
    ((symplecticTransvectionHom (algebraMap R A ∘ v)).comp
      (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).toMonoidHom)

/-- The matrix of a transvection point is the standard transvection with the given parameter. -/
@[simp↓]
theorem pointsMulEquiv_transvectionPoints {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv R m (A := A) (transvectionPoints v p) =
      symplecticTransvection (algebraMap R A ∘ v) (AdditiveGroup.gaPointsMulEquiv p).toAdd := by
  simp [transvectionPoints, symplecticTransvectionHom_apply]

/-- Extending the value algebra of a transvection point amounts to extending the
additive parameter by the same algebra map. -/
theorem mapValue_transvectionPoints {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ (transvectionPoints v p) =
      transvectionPoints v (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) φ p) := by
  apply (pointsMulEquiv R m (A := B)).injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_transvectionPoints,
    pointsMulEquiv_transvectionPoints, map_symplecticTransvection,
    AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue]
  simp only [Function.comp_def, AlgHom.coe_toRingHom, AlgHom.commutes]

private noncomputable def transvectionPointsMap :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m) where
  app A := GrpCat.ofHom (transvectionPoints (A := A) v)
  naturality _ _ φ := by
    ext p
    exact (mapValue_transvectionPoints v φ.hom p).symm

/-- The pullback from the symplectic group to the additive group along the transvections. -/
noncomputable def transvectionCoordinateMap :
    coordinateHopfAlgebra R m ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.homOfPointsMap (transvectionPointsMap.{u, u} v)

/-- Over any value algebra, the coordinate map induces the transvection homomorphism. -/
@[simp↓]
theorem mapPointsFunctor_transvectionCoordinateMap_app (A : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (transvectionCoordinateMap v)).app A q =
      transvectionPoints v q := by
  rw [transvectionCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app]
  refine (mapValue_transvectionPoints v q.ofConv _).trans ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- The matrix induced by the transvection subgroup on a bundled value algebra. -/
@[simp↓]
theorem pointsMulEquiv_mapPointsFunctor_transvectionCoordinateMap_app (A : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    pointsMulEquiv R m (A := A)
        ((CommHopfAlgCat.Hom.mapPointsFunctor (transvectionCoordinateMap v)).app A q) =
      symplecticTransvection (algebraMap R A ∘ v)
        (AdditiveGroup.gaPointsMulEquiv q).toAdd := by
  rw [mapPointsFunctor_transvectionCoordinateMap_app]
  exact pointsMulEquiv_transvectionPoints v q

/-- Evaluating the transvection pullback at an additive point gives the matrix
with that point's scalar parameter. -/
@[simp↓]
theorem pointsMulEquiv_mapDomain_transvectionCoordinateMap {A : Type*} [CommRing A] [Algebra R A]
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv R m (A := A) (BialgHom.mapDomain (transvectionCoordinateMap v).hom q) =
      symplecticTransvection (algebraMap R A ∘ v)
        (AdditiveGroup.gaPointsMulEquiv q).toAdd := by
  have he : BialgHom.mapDomain (transvectionCoordinateMap v).hom q =
      (CommHopfAlgCat.Hom.mapPointsFunctor (transvectionCoordinateMap v)).app
        (CommAlgCat.of R A) q := by
    rw [BialgHom.mapDomain_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  rw [he]
  exact pointsMulEquiv_mapPointsFunctor_transvectionCoordinateMap_app v (CommAlgCat.of R A) q

private theorem transvection_entry {A : Type*} [CommRing A] [Algebra R A]
    (c : A) (i j : Fin (m + m)) :
    ((symplecticTransvection (algebraMap R A ∘ v) c).val.val i j) =
      (if i = j then 1 else 0) + c * algebraMap R A (v i * (v ᵥ* JFin m R) j) := by
  rw [map_mul, RingHom.map_vecMul, JFin_map]
  simp [coe_symplecticTransvection, Matrix.one_apply, vecMulVec_apply]

/-- Pulling a matrix entry back along the transvection subgroup gives a linear
polynomial in the universal additive parameter. -/
@[simp↓]
theorem transvectionCoordinateMap_apply_X (i j : Fin (m + m)) :
    (transvectionCoordinateMap v).hom
        ((coordinateMap R m).hom (GeneralLinear.coordinateHopfAlgebraAlgEquiv R (m + m)
          (GeneralLinear.coordinateRingMap R (m + m) (MvPolynomial.X (i, j))))) =
      (if i = j then 1 else 0) +
        SymmetricAlgebra.ι R R 1 * algebraMap R _ (v i * (v ᵥ* JFin m R) j) := by
  let A := AdditiveGroup.coordinateHopfAlgebra R
  let q : WithConv (A →ₐ[R] A) := toConv (AlgHom.id R A)
  -- Unwrap the universal point once, before applying it to either coordinate.
  have heval (a : A) : q.ofConv a = a :=
    (congrArg (fun f : A →ₐ[R] A ↦ f a) (ofConv_toConv (AlgHom.id R A))).trans
      (AlgHom.id_apply a)
  have hq : (AdditiveGroup.gaPointsMulEquiv q).toAdd = SymmetricAlgebra.ι R R 1 :=
    (AdditiveGroup.toAdd_gaPointsMulEquiv q).trans (heval _)
  have he (x : coordinateHopfAlgebra R m) :
      (transvectionCoordinateMap v).hom x =
        (BialgHom.mapDomain (transvectionCoordinateMap v).hom q).ofConv x :=
    ((BialgHom.mapDomain_apply_apply (transvectionCoordinateMap v).hom q x).trans (heval _)).symm
  rw [he, ← pointsMulEquiv_apply_entry, pointsMulEquiv_mapDomain_transvectionCoordinateMap,
    hq]
  exact transvection_entry v _ i j

private theorem smul_ι_mem_range (i j : Fin (m + m)) :
    (v i * (v ᵥ* JFin m R) j) • SymmetricAlgebra.ι R R 1 ∈
      (transvectionCoordinateMap v).hom.toAlgHom.range := by
  let f := (transvectionCoordinateMap v).hom.toAlgHom
  have he : (if i = j then 1 else 0) +
      SymmetricAlgebra.ι R R 1 * algebraMap R _ (v i * (v ᵥ* JFin m R) j) ∈ f.range :=
    ⟨_, transvectionCoordinateMap_apply_X v i j⟩
  have hδ : (if i = j then 1 else 0) ∈ f.range := by
    split
    · exact f.range.one_mem
    · exact f.range.zero_mem
  have hs := f.range.sub_mem he hδ
  rw [add_sub_cancel_left, mul_comm, ← Algebra.smul_def] at hs
  exact hs

/-- A vector with a symplectic partner of pairing one gives a surjective
coordinate map, over any commutative base ring. -/
theorem transvectionCoordinateMap_surjective_of_pairing_eq_one
    {u : Fin (m + m) → R} (hu : v ⬝ᵥ (JFin m R *ᵥ u) = 1) :
    Function.Surjective (transvectionCoordinateMap v).hom := by
  let f := (transvectionCoordinateMap v).hom.toAlgHom
  apply f.surjective_of_ι_one_mem_range
  have hr (i : Fin (m + m)) : v i • SymmetricAlgebra.ι R R 1 ∈ f.range := by
    have hu' := hu
    rw [dotProduct_mulVec] at hu'
    have h : (v i * ((v ᵥ* JFin m R) ⬝ᵥ u)) • SymmetricAlgebra.ι R R 1 ∈ f.range := by
      rw [dotProduct, Finset.mul_sum, Finset.sum_smul]
      exact Subalgebra.sum_mem _ fun j _ ↦ by
        rw [← mul_assoc, mul_comm _ (u j), mul_smul]
        exact f.range.smul_mem (smul_ι_mem_range v i j) _
    rwa [hu', mul_one] at h
  have h : (v ⬝ᵥ (JFin m R *ᵥ u)) • SymmetricAlgebra.ι R R 1 ∈ f.range := by
    rw [dotProduct, Finset.sum_smul]
    exact Subalgebra.sum_mem _ fun i _ ↦ by
      rw [mul_comm, mul_smul]
      exact f.range.smul_mem (hr i) _
  rwa [hu, one_smul] at h

/-- The transvection homomorphism from the additive group to the symplectic group. -/
noncomputable def transvection : AdditiveGroup.groupScheme R ⟶ groupScheme R m :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (transvectionCoordinateMap v).op ≫
    eqToHom (groupScheme_def R m).symm

private theorem isClosedImmersion_transvection_of_surjective
    (hs : Function.Surjective (transvectionCoordinateMap v).hom) :
    IsClosedImmersion (transvection v).hom.hom.left := by
  rw [transvection]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_comp_eqToHom_iff
    (AdditiveGroup.groupScheme_def R) (groupScheme_def R m) _).mpr hs

/-- Transvections in a direction admitting a partner of pairing one form a closed subgroup. -/
theorem isClosedImmersion_transvection_of_pairing_eq_one
    {u : Fin (m + m) → R} (hu : v ⬝ᵥ (JFin m R *ᵥ u) = 1) :
    IsClosedImmersion (transvection v).hom.hom.left :=
  isClosedImmersion_transvection_of_surjective v
    (transvectionCoordinateMap_surjective_of_pairing_eq_one v hu)

/-- For a nonzero vector over a field the transvection pullback is surjective. -/
theorem transvectionCoordinateMap_surjective {K : Type*} [Field K]
    {v : Fin (m + m) → K} (hv : v ≠ 0) :
    Function.Surjective (transvectionCoordinateMap v).hom := by
  have hn : (JFin m K).toBilin' v ≠ 0 := by
    intro h
    apply hv
    apply (nondegenerate_JFin (m := m) (R := K)).toBilin'.1 v
    intro y
    rw [h, LinearMap.zero_apply]
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp (Module.Dual.range_eq_top_of_ne_zero hn) 1
  rw [Matrix.toBilin'_apply'] at hu
  exact transvectionCoordinateMap_surjective_of_pairing_eq_one v hu

/-- Over a field, every nonzero direction gives a closed immersion of the additive group. -/
theorem isClosedImmersion_transvection {K : Type*} [Field K]
    {v : Fin (m + m) → K} (hv : v ≠ 0) :
    IsClosedImmersion (transvection v).hom.hom.left :=
  isClosedImmersion_transvection_of_surjective v (transvectionCoordinateMap_surjective hv)

private theorem groupSchemePointMulEquiv_comp_transvection (A : Type u) [CommRing A] [Algebra R A]
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AdditiveGroup.groupSchemePointMulEquiv A q ≫ (transvection v).hom.hom =
      groupSchemePointMulEquiv m A (transvectionPoints v q) := by
  rw [transvection, ← mapPointsFunctor_transvectionCoordinateMap_app v (CommAlgCat.of R A) q]
  exact CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain
    (R := R) A (groupScheme_def R m) (AdditiveGroup.groupScheme_def R)
      (groupSchemePointMulEquiv m A) (AdditiveGroup.groupSchemePointMulEquiv A)
      (groupSchemePointMulEquiv_apply_left m A)
      (AdditiveGroup.groupSchemePointMulEquiv_apply_left A)
      (transvectionCoordinateMap v) q

/-- On scheme-valued points the group-scheme morphism is the usual transvection matrix. -/
theorem schemePointsMulEquiv_transvection (A : Type u) [CommRing A] [Algebra R A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (AdditiveGroup.groupScheme R).X) :
    schemePointsMulEquiv m A (p ≫ (transvection v).hom.hom) =
      symplecticTransvection (algebraMap R A ∘ v)
        (AdditiveGroup.schemePointsMulEquiv A p).toAdd := by
  obtain ⟨q, rfl⟩ := (AdditiveGroup.groupSchemePointMulEquiv A).surjective p
  rw [groupSchemePointMulEquiv_comp_transvection, schemePointsMulEquiv_groupSchemePointMulEquiv,
    pointsMulEquiv_transvectionPoints, AdditiveGroup.schemePointsMulEquiv_groupSchemePointMulEquiv]

end Symplectic

end TauCeti
