/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.FiniteProduct
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Closed normal subgroups of finite products of symplectic groups

The coordinate Hopf algebra of a product of the groups `Sp₂ₘᵢ` represents tuples of
symplectic matrices over every coefficient algebra. If a closed normal subgroup has a
noncentral geometric point in its projection to each positive-rank factor, it equals the
whole product. This works in every characteristic, with arbitrary ranks and base field.
One may detect noncentrality over any reduced coefficient algebra, or over any coefficient
algebra when the subgroup is reduced.

For a reduced closed normal subgroup, it suffices that each positive-rank projection fails
to factor through the represented center. In characteristic zero Cartier's theorem establishes
the required reducedness for every closed subgroup.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.Symplectic.Product

open FiniteTypeCommHopfAlgCat (finiteProduct finiteProductPointsMulEquiv
  finiteProductPointsMulEquiv_apply includeFactor smooth_finiteProduct pointsFunctor)

/-- The actual affine coordinate Hopf algebra of the family of symplectic groups. -/
noncomputable abbrev coordinateHopfAlgebra (R : Type u) [CommRing R] {n : ℕ} (m : Fin n → ℕ) :=
  (finiteProduct R fun i =>
    FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m i))).obj

/-- The homomorphism of coordinate algebras representing projection to the specified factor. -/
noncomputable abbrev coordinateInclusion (R : Type u) [CommRing R] {n : ℕ} (m : Fin n → ℕ)
    (i : Fin n) : Symplectic.coordinateHopfAlgebra R (m i) ⟶ coordinateHopfAlgebra R m :=
  (includeFactor R (fun j =>
    FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m j))) i).hom

/-- Points of the symplectic product over every commutative coefficient algebra. -/
noncomputable def pointsMulEquiv (R : Type u) [CommRing R] {n : ℕ} (m : Fin n → ℕ)
    (A : Type v) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A) ≃*
      (∀ i, GLSymplecticFin (m i) A) :=
  (finiteProductPointsMulEquiv R (CommAlgCat.of R A)
    (fun i => FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m i)))).trans
      (MulEquiv.piCongrRight fun i => Symplectic.pointsMulEquiv R (m i))

/-- Each matrix in the tuple is the symplectic point obtained by restriction to its factor. -/
theorem pointsMulEquiv_apply (R : Type u) [CommRing R] {n : ℕ} (m : Fin n → ℕ)
    (A : Type v) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A))
    (i : Fin n) :
    pointsMulEquiv R m A p i = Symplectic.pointsMulEquiv R (m i) (A := A)
      (BialgHom.mapDomain (coordinateInclusion R m i).hom p) := by
  change Symplectic.pointsMulEquiv R (m i) (A := A)
    (finiteProductPointsMulEquiv R (CommAlgCat.of R A) (fun j =>
      FiniteTypeCommHopfAlgCat.of R (Symplectic.coordinateHopfAlgebra R (m j))) p i) = _
  apply congrArg (Symplectic.pointsMulEquiv R (m i) (A := A))
  rw [finiteProductPointsMulEquiv_apply]
  apply WithConv.ofConv_injective
  ext x
  rw [FiniteTypeCommHopfAlgCat.pointsFunctor_map_app_apply_apply,
    BialgHom.mapDomain_apply_apply, Quiver.Hom.unop_op]

/-- Mapping coefficient algebras acts on symplectic product points by the corresponding
entrywise matrix maps in every coordinate. -/
theorem pointsMulEquiv_mapValue (R : Type u) [CommRing R] {n : ℕ} (m : Fin n → ℕ)
    {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A))
    (i : Fin n) :
    pointsMulEquiv R m B (AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ p) i =
      GLSymplecticFin.map (m i) A (φ : A →+* B) (pointsMulEquiv R m A p i) := by
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply, BialgHom.mapDomain_mapValue_apply,
    Symplectic.pointsMulEquiv_mapValue]

/-- The subgroup of actual symplectic matrix tuples cut out by a Hopf ideal of the product. -/
noncomputable abbrev matrixSubgroup (k : Type u) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (K : Type v) [CommRing K] [Algebra k K] :
    Subgroup (∀ i, GLSymplecticFin (m i) K) :=
  (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m) I (CommAlgCat.of k K)).map
    (pointsMulEquiv k m K).toMonoidHom

/-- The projected subgroup is the matrix realization of the pointwise image of the
corresponding morphism from the closed subgroup to its factor. -/
theorem map_eval_matrixSubgroup (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (A : Type*) [CommRing A] [Algebra k A]
    (i : Fin n) :
    (matrixSubgroup k m I A).map (Pi.evalMonoidHom _ i) =
      (BialgHom.mapDomain (A := A)
        ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k m) I).hom.comp
          (coordinateInclusion k m i).hom)).range.map
          (Symplectic.pointsMulEquiv k (m i) (A := A)).toMonoidHom := by
  let H := coordinateHopfAlgebra k m
  let q := (CommHopfAlgCat.mkQuotient H I).hom
  let π := (coordinateInclusion k m i).hom
  let e := Symplectic.pointsMulEquiv k (m i) (A := A)
  have hπ : (Pi.evalMonoidHom _ i).comp (pointsMulEquiv k m A).toMonoidHom =
      e.toMonoidHom.comp (BialgHom.mapDomain (A := A) π) :=
    MonoidHom.ext fun p ↦ pointsMulEquiv_apply k m A p i
  have hq : (BialgHom.mapDomain (A := A) q).range =
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k A) :=
    SetLike.coe_injective (CommHopfAlgCat.range_mapDomain_mkQuotient H I (A := A))
  change ((CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k A)).map
    (pointsMulEquiv k m A).toMonoidHom).map _ =
      ((BialgHom.mapDomain (A := A) (q.comp π)).range).map e.toMonoidHom
  rw [Subgroup.map_map, hπ, BialgHom.mapDomain_comp, MonoidHom.range_comp,
    hq, Subgroup.map_map]

/-- Centrality of the projected matrix subgroup is centrality of the coordinate morphism's image. -/
private theorem map_eval_matrixSubgroup_le_center_iff
    (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (A : Type*) [CommRing A] [Algebra k A]
    (i : Fin n) :
    (matrixSubgroup k m I A).map (Pi.evalMonoidHom _ i) ≤ Subgroup.center _ ↔
      (BialgHom.mapDomain (A := A)
        ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k m) I).hom.comp
          (coordinateInclusion k m i).hom)).range ≤ Subgroup.center _ := by
  rw [map_eval_matrixSubgroup]
  let e := Symplectic.pointsMulEquiv k (m i) (A := A)
  rw [← Subgroup.map_center_eq e]
  exact Subgroup.map_le_map_iff_of_injective e.injective

/-- A closed normal subgroup of a product of symplectic groups with noncentral projections at
every positive-rank factor equals the whole group scheme. The projection hypothesis can be
tested on points over any single algebraically closed extension of the base field. -/
private theorem eq_bot_of_geometric_projections
    (k : Type u) [Field k] {n : ℕ} (m : Fin n → ℕ) (I : HopfIdeal k (coordinateHopfAlgebra k m))
    (hn : I.IsNormal) (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K]
    (hp : ∀ i, m i ≠ 0 → ¬ (matrixSubgroup k m I K).map (Pi.evalMonoidHom _ i) ≤
      Subgroup.center (GLSymplecticFin (m i) K)) : I = ⊥ := by
  classical
  let H := coordinateHopfAlgebra k m
  let S := CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K)
  let e := pointsMulEquiv k m K
  have hnormal := CommHopfAlgCat.quotientPointsSubgroup_normal H I hn (CommAlgCat.of k K)
  let _ : (matrixSubgroup k m I K).Normal := hnormal.map e.toMonoidHom e.surjective
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  have ha' : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ha
  have hperfect (i) : commutator (GLSymplecticFin (m i) K) = ⊤ :=
    GLSymplecticFin.commutator_eq_top ha'.1 (sq_ne_one_iff.mpr ha'.2)
  have hmatrix := GLSymplecticFin.eq_top_of_forall_not_map_eval_le_center
    hperfect (matrixSubgroup k m I K) hp
  have hS : S = ⊤ := Subgroup.map_injective e.injective
    (hmatrix.trans (Subgroup.map_equiv_top e).symm)
  let _ : Algebra.Smooth k H := smooth_finiteProduct k
    (fun j => FiniteTypeCommHopfAlgCat.of k (Symplectic.coordinateHopfAlgebra k (m j))) fun i =>
    (inferInstance : Algebra.Smooth k (Symplectic.coordinateHopfAlgebra k (m i)))
  let _ : IsReduced H := isReduced_of_smooth k H
  let _ : IsReduced (CommHopfAlgCat.quotient H (⊥ : HopfIdeal k H)) :=
    (Ideal.isRadical_iff_quotient_reduced (⊥ : Ideal H)).mp (Ideal.isRadical_bot (R := H))
  exact le_bot_iff.mp (HopfIdeal.le_of_quotientPointsSubgroup_le (K := K) (J := ⊥)
    (I := I) (le_top.trans hS.ge))

/-- It suffices to test noncentrality over any reduced coefficient algebra. When the subgroup
is itself reduced, including in characteristic zero, arbitrary coefficient algebras suffice. -/
theorem eq_bot_of_forall_not_map_eval_le_center
    (k : Type u) [Field k] {n : ℕ} (m : Fin n → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (hn : I.IsNormal)
    (A : Type v) [CommRing A] [Algebra k A]
    (hp : ∀ i, m i ≠ 0 → ¬ (matrixSubgroup k m I A).map (Pi.evalMonoidHom _ i) ≤
      Subgroup.center (GLSymplecticFin (m i) A))
    (hred : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) I) ∨ IsReduced A := by
      first
      | exact Or.inr inferInstance
      | exact Or.inl inferInstance
      | exact Or.inl ((fun {F : Type _} [Field F] [CharZero F]
        (H : _root_.CommHopfAlgCat F) [Algebra.FiniteType F H] =>
          show IsReduced H from HopfAlgebra.isReduced_of_charZero F H) _)) :
    I = ⊥ := by
  let K := AlgebraicClosure k
  apply eq_bot_of_geometric_projections k m I hn K
  intro i hi hc
  apply hp i hi
  let P := Symplectic.coordinateHopfAlgebra k (m i)
  let f := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k m) I).hom.comp
    (coordinateInclusion k m i).hom
  have hK := (map_eval_matrixSubgroup_le_center_iff k m I K i).mp hc
  let _ : IsReduced (K ⊗[k] P) := isReduced_of_smooth K _
  apply (map_eval_matrixSubgroup_le_center_iff k m I A i).mpr
  rintro _ ⟨p, rfl⟩
  have hmem : BialgHom.mapDomain f p ∈ CommHopfAlgCat.quotientPointsSubgroup P
      (CommHopfAlgCat.centerDefiningIdeal P) (CommAlgCat.of k A) := by
    apply (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr
    intro x hx
    rw [BialgHom.mapDomain_apply_apply]
    have hnil := CommHopfAlgCat.isNilpotent_map_of_mem_centerDefiningIdeal_of_forall_mem_center
      (P := P) (K := K) f.toAlgHom (fun q ↦ hK ⟨toConv q, BialgHom.mapDomain_apply f (toConv q)⟩) hx
    rcases hred with hQ | hA
    · have hx0 : f x = 0 := hnil.eq_zero
      exact (congrArg p.ofConv hx0).trans (map_zero _)
    · exact (hnil.map p.ofConv).eq_zero
  have hz := CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup P _
    (CommHopfAlgCat.isCentral_centerDefiningIdeal P) _ hmem
  exact Subgroup.mem_center_iff.mpr fun g ↦ (hz.commute g).symm

/-- A reduced closed normal subgroup whose projections to the positive-rank factors do not
factor through the represented centers is the full group scheme. In characteristic zero the
closed subgroup is reduced by Cartier's theorem. -/
theorem eq_bot_of_forall_centerDefiningIdeal_not_le_comap
    (k : Type u) [Field k] {n : ℕ} (m : Fin n → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (hn : I.IsNormal)
    (hp : ∀ i, m i ≠ 0 → ¬ CommHopfAlgCat.centerDefiningIdeal
      (Symplectic.coordinateHopfAlgebra k (m i)) ≤ I.comap (coordinateInclusion k m i).hom)
    (hred : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) I) := by
      first | infer_instance | exact (fun {F : Type _} [Field F] [CharZero F]
        (H : _root_.CommHopfAlgCat F) [Algebra.FiniteType F H] =>
          show IsReduced H from HopfAlgebra.isReduced_of_charZero F H) _) : I = ⊥ := by
  let K := AlgebraicClosure k
  let H := coordinateHopfAlgebra k m
  let Q := CommHopfAlgCat.quotient H I
  let q := CommHopfAlgCat.mkQuotient H I
  apply eq_bot_of_geometric_projections k m I hn K
  intro i hi hc
  apply hp i hi
  let P := Symplectic.coordinateHopfAlgebra k (m i)
  let π := coordinateInclusion k m i
  let f : P →ₐc[k] Q := q.hom.comp π.hom
  let _ : IsReduced (K ⊗[k] P) := isReduced_of_smooth K _
  have hcen := (map_eval_matrixSubgroup_le_center_iff k m I K i).mp hc
  intro x hx
  apply HopfIdeal.mem_comap.mpr
  apply HopfIdeal.mem_toIdeal.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hx0 : f x = 0 :=
    (CommHopfAlgCat.isNilpotent_map_of_mem_centerDefiningIdeal_of_forall_mem_center
      (P := P) (K := K) f.toAlgHom (fun p => hcen ⟨toConv p,
        BialgHom.mapDomain_apply f (toConv p)⟩) hx).eq_zero
  exact (CommHopfAlgCat.mkQuotient_apply H I (π.hom x)).symm.trans hx0

end TauCeti.Symplectic.Product
