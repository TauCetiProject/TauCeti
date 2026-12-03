/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Product.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Center
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Product
import TauCeti.Algebra.AlgebraicGroup.Center.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth

/-!
# Closed normal subgroups of finite symplectic products

Lawrence and Venkatesh use normality and the almost simplicity of the symplectic factors
in the proof of Theorem 8.1 of *Diophantine problems and p-adic period mappings*, §8.5,
p. 46 (arXiv:1807.02721v3). Commutators supported at a single coordinate, perfectness and
simplicity modulo the center give the result here in every characteristic. Noncentrality
can be tested over a different coefficient algebra for each positive-rank factor.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.Symplectic.Product

open FiniteTypeCommHopfAlgCat (smooth_piTensorProduct)

/-- Centrality of the projected matrix subgroup is centrality of the coordinate morphism's image. -/
private theorem map_eval_matrixSubgroup_le_center_iff
    (k : Type*) [CommRing k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (A : Type*) [CommRing A] [Algebra k A]
    (i : ι) :
    (matrixSubgroup k m I A).map (Pi.evalMonoidHom _ i) ≤ Subgroup.center _ ↔
      (BialgHom.mapDomain (A := A)
        ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k m) I).hom.comp
          (coordinateInclusion k m i).hom)).range ≤ Subgroup.center _ := by
  rw [map_eval_matrixSubgroup]
  let e := Symplectic.pointsMulEquiv k (m i) (A := A)
  rw [← Subgroup.map_center_eq e]
  exact Subgroup.map_le_map_iff_of_injective e.injective

/-- A normal closed subgroup gives a normal subgroup of matrix tuples over each value algebra. -/
theorem matrixSubgroup_normal (k : Type u) [CommRing k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (hn : I.IsNormal)
    (A : Type v) [CommRing A] [Algebra k A] : (matrixSubgroup k m I A).Normal := by
  rw [matrixSubgroup_def]
  exact (CommHopfAlgCat.quotientPointsSubgroup_normal _ _ hn (CommAlgCat.of k A)).map _
    (pointsMulEquiv k m A).surjective

/-- A closed normal subgroup of a product of symplectic groups with noncentral projections at
every positive-rank factor equals the whole group scheme. The projection hypothesis can be
tested on points over any single algebraically closed extension of the base field. -/
private theorem eq_bot_of_geometric_projections
    (k : Type u) [Field k] {ι : Type*} [Finite ι] (m : ι → ℕ)
      (I : HopfIdeal k (coordinateHopfAlgebra k m))
    (hn : I.IsNormal) (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K]
    (hp : ∀ i, m i ≠ 0 → ¬ (matrixSubgroup k m I K).map (Pi.evalMonoidHom _ i) ≤
      Subgroup.center (GLSymplecticFin (m i) K)) : I = ⊥ := by
  classical
  let H := coordinateHopfAlgebra k m
  let S := CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K)
  let e := pointsMulEquiv k m K
  have := matrixSubgroup_normal k m I hn K
  have hperfect (i) : commutator (GLSymplecticFin (m i) K) = ⊤ :=
    GLSymplecticFin.commutator_eq_top_of_infinite
  have hmatrix := GLSymplecticFin.eq_top_of_forall_not_map_eval_le_center
    hperfect (matrixSubgroup k m I K) hp
  rw [matrixSubgroup_def] at hmatrix
  have hS : S = ⊤ := Subgroup.map_injective e.injective
    (hmatrix.trans (Subgroup.map_equiv_top e).symm)
  let _ : Algebra.Smooth k H := smooth_piTensorProduct k
    (fun j => FiniteTypeCommHopfAlgCat.of k (Symplectic.coordinateHopfAlgebra k (m j))) fun i =>
    (inferInstance : Algebra.Smooth k (Symplectic.coordinateHopfAlgebra k (m i)))
  let _ : IsReduced H := isReduced_of_smooth k H
  let _ : IsReduced (CommHopfAlgCat.quotient H (⊥ : HopfIdeal k H)) :=
    (Ideal.isRadical_iff_quotient_reduced (⊥ : Ideal H)).mp (Ideal.isRadical_bot (R := H))
  exact le_bot_iff.mp (HopfIdeal.le_of_quotientPointsSubgroup_le (K := K) (J := ⊥)
    (I := I) (le_top.trans hS.ge))

/-- A closed normal subgroup is the full product if each positive-rank projection contains a
noncentral point. Each factor may use its own coefficient algebra. Either the subgroup or the
chosen coefficient algebra must be reduced for each test. -/
theorem eq_bot_of_forall_exists_noncentral_projection
    (k : Type u) [Field k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (hn : I.IsNormal)
    (hp : ∀ i, m i ≠ 0 → ∃ A : CommAlgCat.{v} k,
      (IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) I) ∨ IsReduced A) ∧
        ¬ (matrixSubgroup k m I A).map (Pi.evalMonoidHom _ i) ≤
          Subgroup.center (GLSymplecticFin (m i) A)) : I = ⊥ := by
  let K := AlgebraicClosure k
  apply eq_bot_of_geometric_projections k m I hn K
  intro i hi hc
  obtain ⟨A, hred, hA⟩ := hp i hi
  apply hA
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
    have hnil := AlgHom.isNilpotent_map_of_mem_centerDefiningIdeal_of_forall_mem_center
      (P := P) (K := K) f.toAlgHom (fun q ↦ hK ⟨toConv q, BialgHom.mapDomain_apply f (toConv q)⟩) hx
    rcases hred with hQ | hA
    · have hx0 : f x = 0 := hnil.eq_zero
      exact (congrArg p.ofConv hx0).trans (map_zero _)
    · exact (hnil.map p.ofConv).eq_zero
  have hz := CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup P _
    (CommHopfAlgCat.isCentral_centerDefiningIdeal P) _ hmem
  exact Subgroup.mem_center_iff.mpr fun g ↦ (hz.commute g).symm

/-- A closed normal subgroup is the full product if all its positive-rank projections contain
a noncentral point over one coefficient algebra. A reduced coefficient algebra suffices, and
any coefficient algebra suffices when the subgroup is reduced. -/
theorem eq_bot_of_forall_not_map_eval_le_center
    (k : Type u) [Field k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (hn : I.IsNormal)
    (A : Type v) [CommRing A] [Algebra k A]
    (hp : ∀ i, m i ≠ 0 → ¬ (matrixSubgroup k m I A).map (Pi.evalMonoidHom _ i) ≤
      Subgroup.center (GLSymplecticFin (m i) A))
    (hred : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) I) ∨ IsReduced A := by
      first
      | exact Or.inr inferInstance
      | exact Or.inl inferInstance
      | apply Or.inl
        exact (fun {F : Type _} [Field F] [CharZero F] (Q : _root_.CommHopfAlgCat F)
          [Algebra.FiniteType F Q] => TauCeti.HopfAlgebra.isReduced_of_charZero F Q) _) :
    I = ⊥ := by
  exact eq_bot_of_forall_exists_noncentral_projection k m I hn
    (fun i hi => ⟨CommAlgCat.of k A, hred, hp i hi⟩)

/-- A reduced closed normal subgroup whose projections to the positive-rank factors do not
factor through the represented centers is the full group scheme. In characteristic zero the
closed subgroup is reduced by Cartier's theorem. -/
theorem eq_bot_of_forall_centerDefiningIdeal_not_le_comap
    (k : Type u) [Field k] {ι : Type*} [Finite ι] (m : ι → ℕ)
    (I : HopfIdeal k (coordinateHopfAlgebra k m)) (hn : I.IsNormal)
    (hp : ∀ i, m i ≠ 0 → ¬ CommHopfAlgCat.centerDefiningIdeal
      (Symplectic.coordinateHopfAlgebra k (m i)) ≤ I.comap (coordinateInclusion k m i).hom)
    (hred : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) I) := by
      first
      | infer_instance
      | exact (fun {F : Type _} [Field F] [CharZero F] (Q : _root_.CommHopfAlgCat F)
          [Algebra.FiniteType F Q] => TauCeti.HopfAlgebra.isReduced_of_charZero F Q) _) :
    I = ⊥ := by
  let H := coordinateHopfAlgebra k m
  let Q := CommHopfAlgCat.quotient H I
  let q := CommHopfAlgCat.mkQuotient H I
  apply eq_bot_of_forall_exists_noncentral_projection k m I hn
  intro i hi
  refine ⟨CommAlgCat.of k Q, Or.inl hred, ?_⟩
  intro hc
  apply hp i hi
  let P := Symplectic.coordinateHopfAlgebra k (m i)
  let π := coordinateInclusion k m i
  let f : P →ₐc[k] Q := q.hom.comp π.hom
  have hc' := (map_eval_matrixSubgroup_le_center_iff k m I Q i).mp hc
  let p := BialgHom.mapDomain f (toConv (AlgHom.id k Q))
  have hpoint := (Symplectic.isCentralPoint_iff_mem_center hi p).mpr (hc' ⟨_, rfl⟩)
  have hmem := (CommHopfAlgCat.mem_centerPointsSubgroup_iff P (CommAlgCat.of k Q) p).mpr hpoint
  intro x hx
  apply HopfIdeal.mem_comap.mpr
  apply (CommHopfAlgCat.mkQuotient_eq_zero_iff H I (π.hom x)).mp
  have hx0 := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff P
    (CommHopfAlgCat.centerDefiningIdeal P)
    (CommAlgCat.of k Q) p).mp hmem x hx
  simpa only [p, BialgHom.mapDomain_apply_apply, WithConv.ofConv_toConv, AlgHom.id_apply,
    f, BialgHom.comp_apply] using hx0

end TauCeti.Symplectic.Product
