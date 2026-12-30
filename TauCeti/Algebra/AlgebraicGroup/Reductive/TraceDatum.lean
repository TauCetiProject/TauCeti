/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Faithful
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.MatrixComodule
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.TraceForm
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.HopfAlgebra.BaseChange
import TauCeti.RingTheory.TensorProduct.DirectLimitFG

/-!
# Faithful representations with nondegenerate trace form over a ring

Over an algebraically closed field, a reduced affine group of finite type has trivial unipotent
radical as soon as it has a faithful completely reducible representation, and complete reducibility
follows from the nondegeneracy of the trace pairing on the algebra spanned by the values of the
representation. This file expresses these two conditions over an arbitrary base ring `R` by finitely
many identities, in the structure `TauCeti.FaithfulTraceDatum`. A faithful trace datum can be
extended along every homomorphism `R → S`, so it gives a completely reducible faithful
representation on every geometric fibre at once.

Conversely, let `H` be a flat Hopf algebra of finite type over a ring `A`. If `H` has a faithful
trace datum after extension of scalars to a large `A`-algebra `L`, for example an algebraically
closed field, then it already has one over some finitely generated `A`-subalgebra of `L`. This is
what makes the triviality of the unipotent radical spread out from the geometric generic fibre. Over
an algebraically closed field of characteristic zero, a reductive group has a faithful trace datum,
because its faithful representations are completely reducible.

## Main declarations

* `TauCeti.FaithfulTraceDatum`: a faithful representation together with points at which the trace
  form is nondegenerate.
* `TauCeti.FaithfulTraceDatum.nonempty_baseChange`: extension of scalars.
* `TauCeti.FaithfulTraceDatum.exists_fg_nonempty`: descent to a finitely generated subring.
* `TauCeti.FaithfulTraceDatum.unipotentRadicalDefiningIdeal_eq_augmentation`: a reduced group over
  an algebraically closed field with a faithful trace datum has trivial unipotent radical.
* `TauCeti.FaithfulTraceDatum.nonempty_of_reductive`: reductive groups over algebraically closed
  fields of characteristic zero have faithful trace data.
-/

public section

open CategoryTheory Module
open scoped TensorProduct

namespace TauCeti

universe u

/-- A *faithful trace datum* for a commutative Hopf algebra `H` over `R` is a faithful
representation of the affine group scheme `Spec H` on `Rⁿ`, given by its matrix, together with
finitely many points that detect the complete reducibility of the representation on every fibre: the
matrix is a combination of its values at the points, with functions on the group as coefficients,
and the Gram matrix of the traces of products of two of these values is invertible.

All conditions are identities between finitely many elements, so a faithful trace datum can be
extended along ring homomorphisms (`FaithfulTraceDatum.nonempty_baseChange`). For a flat Hopf
algebra of finite type, the existence of a faithful trace datum descends to a finitely generated
subring (`FaithfulTraceDatum.exists_fg_nonempty`). -/
structure FaithfulTraceDatum (R H : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] where
  /-- The dimension of the representation. -/
  n : ℕ
  /-- The matrix of the representation. -/
  matrix : Matrix (Fin n) (Fin n) H
  /-- The matrix is multiplicative. -/
  comul_matrix : ∀ i j, Coalgebra.comul (R := R) (matrix i j) = ∑ k, matrix i k ⊗ₜ[R] matrix k j
  /-- The matrix is the identity at the identity section. -/
  counit_matrix : ∀ i j, Coalgebra.counit (R := R) (matrix i j) = if i = j then 1 else 0
  /-- The representation is faithful: its matrix and the inverse matrix generate `H`. -/
  adjoin_eq_top : Algebra.adjoin R (Set.range (fun q : Fin n × Fin n ↦ matrix q.1 q.2) ∪
    Set.range (fun q : Fin n × Fin n ↦ HopfAlgebra.antipode R (matrix q.1 q.2))) = ⊤
  /-- The number of points. -/
  r : ℕ
  /-- The points, defined over the base. -/
  point : Fin r → H →ₐ[R] R
  /-- The coefficients of the combination of values at the points. -/
  coeff : Fin r → H
  /-- The matrix is a combination of its values at the points. -/
  sum_point_smul_coeff : ∀ i j, ∑ l, point l (matrix i j) • coeff l = matrix i j
  /-- The Gram matrix of the trace pairing on the values at the points is invertible. -/
  isUnit_det : IsUnit (Matrix.of fun l m ↦
    (matrix.map (point l) * matrix.map (point m)).trace).det

namespace FaithfulTraceDatum

/-- **Faithful trace data can be extended along ring homomorphisms.** If `H` has a faithful trace
datum over `R`, then `S ⊗[R] H` has one over `S`, for every `R`-algebra `S`. -/
theorem nonempty_baseChange {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (D : FaithfulTraceDatum R H) (S : Type u) [CommRing S] [Algebra R S] :
    Nonempty (FaithfulTraceDatum S (S ⊗[R] H)) := ⟨{
    n := D.n
    matrix := D.matrix.map (1 ⊗ₜ[R] ·)
    comul_matrix i j := by
      simp [D.comul_matrix, TensorProduct.tmul_sum]
    counit_matrix i j := by
      rw [Matrix.map_apply, TensorProduct.counit_tmul, D.counit_matrix]
      simp
    adjoin_eq_top := by
      have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := S) _ D.adjoin_eq_top
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp] at h
      convert h using 5
      · simp
      · simp [TensorProduct.antipode_def]
    r := D.r
    point l := Algebra.TensorProduct.lift (.id S S) ((Algebra.ofId R S).comp (D.point l))
      fun _ _ ↦ .all _ _
    coeff l := 1 ⊗ₜ D.coeff l
    sum_point_smul_coeff i j := by
      conv_rhs => rw [Matrix.map_apply, ← D.sum_point_smul_coeff i j, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp
    isUnit_det := by
      have h := D.isUnit_det.map (algebraMap R S)
      rw [RingHom.map_det] at h
      convert h using 2
      ext l m
      simp [Matrix.trace, Matrix.mul_apply] }⟩

section Descent

section Tower
variable {A A' L H : Type*} [CommRing A] [CommRing A'] [CommRing L] [Algebra A A'] [Algebra A L]
  [Algebra A' L] [IsScalarTower A A' L] [CommRing H] [HopfAlgebra A H]

variable (A A' L H) in
/-- Extension of scalars `A' ⊗[A] H → L ⊗[A] H` along `A' → L`. -/
private noncomputable def towerMap : A' ⊗[A] H →ₐ[A'] L ⊗[A] H :=
  Algebra.TensorProduct.map (Algebra.ofId A' L) (.id A H)

@[simp]
private theorem towerMap_tmul (a : A') (h : H) :
    towerMap A A' L H (a ⊗ₜ h) = algebraMap A' L a ⊗ₜ h := by
  simp [towerMap, Algebra.ofId_apply]

private theorem towerMap_eq_rTensor (x : A' ⊗[A] H) :
    towerMap A A' L H x = (IsScalarTower.toAlgHom A A' L).toLinearMap.rTensor H x := by
  induction x with
  | tmul a h => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem towerMap_injective [Module.Flat A H] (h : Function.Injective (algebraMap A' L)) :
    Function.Injective (towerMap A A' L H) := by
  rw [funext towerMap_eq_rTensor]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ h

end Tower

/-- An element of `L ⊗[A] H` is defined over every subalgebra of `L` containing a suitable finite
set. -/
private theorem exists_finset_forall_mem_range_towerMap {A L H : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [CommRing H] [HopfAlgebra A H] (z : L ⊗[A] H) :
    ∃ t : Finset L, ∀ A' : Subalgebra A L, (t : Set L) ⊆ A' →
      z ∈ Set.range (towerMap A A' L H) := by
  obtain ⟨t, ht⟩ := TensorProduct.Algebra.exists_finset_mem_range_rTensor (R := A) z
  refine ⟨t, fun A' h ↦ ?_⟩
  obtain ⟨x, hx⟩ := ht A' h
  have hval : IsScalarTower.toAlgHom A A' L = A'.val := by ext; simp
  exact ⟨x, by rw [towerMap_eq_rTensor, hval, hx]⟩

section Subalgebra

variable {A L H : Type u} [CommRing A] [CommRing L] [Algebra A L] [CommRing H] [HopfAlgebra A H]
  {A' : Subalgebra A L}

/-- A point of `L ⊗[A] H` that takes values in `A'` on generators of `H` comes from a point of
`A' ⊗[A] H`. -/
private theorem exists_algebraMap_apply_eq {t : Set H} (ht : Algebra.adjoin A t = ⊤)
    (φ : L ⊗[A] H →ₐ[L] L) (hφ : ∀ h ∈ t, φ (1 ⊗ₜ h) ∈ A') :
    ∃ p : A' ⊗[A] H →ₐ[A'] A', ∀ x, algebraMap A' L (p x) = φ (towerMap A A' L H x) := by
  let ψ : H →ₐ[A] L := (φ.restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hψ (h : H) : ψ h ∈ A' :=
    (Algebra.adjoin_le (S := A'.comap ψ) hφ) (ht.ge trivial)
  refine ⟨Algebra.TensorProduct.lift (.id A' A') (ψ.codRestrict A' hψ) fun _ _ ↦ .all _ _,
    fun x ↦ ?_⟩
  induction x with
  | tmul a h =>
    have : towerMap A A' L H (a ⊗ₜ h) = algebraMap A' L a • ((1 : L) ⊗ₜ h) := by
      simp [TensorProduct.smul_tmul']
    rw [this, map_smul, smul_eq_mul]
    simp [ψ, Subalgebra.algebraMap_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Module.Flat A H] (D : FaithfulTraceDatum L (L ⊗[A] H))

/-- The entries of a matrix over `A'`, together with their antipodes, generate `A' ⊗[A] H` if they
do so over `L`, with coefficients in `A'` for generators of `H`. -/
private theorem adjoin_eq_top_of_towerMap_eq {Y : Fin D.n → Fin D.n → A' ⊗[A] H}
    (hY : ∀ i k, towerMap A A' L H (Y i k) = D.matrix i k)
    {t : Set H} (ht : Algebra.adjoin A t = ⊤)
    (hgen : ∀ h ∈ t, (1 : L) ⊗ₜ[A] h ∈ Algebra.adjoin A'
      (Set.range (fun q : Fin D.n × Fin D.n ↦ D.matrix q.1 q.2) ∪
        Set.range (fun q : Fin D.n × Fin D.n ↦ HopfAlgebra.antipode L (D.matrix q.1 q.2)))) :
    Algebra.adjoin A' (Set.range (fun q : Fin D.n × Fin D.n ↦ Y q.1 q.2) ∪
      Set.range (fun q : Fin D.n × Fin D.n ↦ HopfAlgebra.antipode A' (Y q.1 q.2))) = ⊤ := by
  set N := Algebra.adjoin (A := A' ⊗[A] H) A' _ with hN
  -- The generators of the subalgebra `N` map onto the generators over `L`.
  have himg : N.map (towerMap A A' L H) = Algebra.adjoin A'
      (Set.range (fun q : Fin D.n × Fin D.n ↦ D.matrix q.1 q.2) ∪
        Set.range (fun q : Fin D.n × Fin D.n ↦ HopfAlgebra.antipode L (D.matrix q.1 q.2))) := by
    rw [hN, AlgHom.map_adjoin, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    congr 3 <;> funext q
    · exact hY _ _
    · rw [Function.comp_apply, ← hY, towerMap_eq_rTensor, towerMap_eq_rTensor,
        TensorProduct.antipode_rTensor]
  rw [eq_top_iff, ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := A') t ht,
    Algebra.adjoin_le_iff]
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨x, hx, hxh⟩ := himg.ge (hgen h hh)
  have : x = 1 ⊗ₜ h := towerMap_injective Subtype.val_injective (hxh.trans (by simp))
  have hx' : (1 : A') ⊗ₜ[A] h ∈ N := this ▸ hx
  exact hx'

/-- The matrix over `A'` is multiplicative, since it is so over `L`. -/
private theorem comul_eq_sum_of_towerMap_eq {Y : Fin D.n → Fin D.n → A' ⊗[A] H}
    (hY : ∀ i k, towerMap A A' L H (Y i k) = D.matrix i k) (i k : Fin D.n) :
    Coalgebra.comul (R := A') (Y i k) = ∑ l, Y i l ⊗ₜ[A'] Y l k := by
  let e := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A A' H L
  have he (y : A' ⊗[A] H) : e (1 ⊗ₜ y) = towerMap A A' L H y := by
    induction y with
    | tmul a h => simp [e, Algebra.smul_def]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  -- Over `L` the formula is the one of `D`, read through `L ⊗[A'] (A' ⊗[A] H) ≃ L ⊗[A] H`.
  have h : Coalgebra.comul (R := L) ((1 : L) ⊗ₜ[A'] Y i k) =
      ∑ l, ((1 : L) ⊗ₜ[A'] Y i l) ⊗ₜ[L] ((1 : L) ⊗ₜ[A'] Y l k) := by
    refine (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).injective ?_
    have hc := CoalgHomClass.map_comp_comul_apply e ((1 : L) ⊗ₜ[A'] Y i k)
    rw [he, hY, D.comul_matrix] at hc
    refine Eq.trans hc ?_
    simp [he, hY]
  refine Module.Flat.tensorProduct_mk_injective (R := A') (S := L) _
    ((TensorProduct.AlgebraTensorModule.distribBaseChange A' L _ _).injective ?_)
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, ← Coalgebra.baseChange_comul_tmul, h,
    TensorProduct.tmul_sum, map_sum]
  simp

/-- If the constituents of a faithful trace datum for `L ⊗[A] H` are defined over `A'`, then
`A' ⊗[A] H` has a faithful trace datum. -/
private theorem nonempty_of_towerMap_eq {Y : Fin D.n → Fin D.n → A' ⊗[A] H}
    (hY : ∀ i k, towerMap A A' L H (Y i k) = D.matrix i k)
    {c : Fin D.r → A' ⊗[A] H}
    (hc : ∀ l, towerMap A A' L H (c l) = D.coeff l) {p : Fin D.r → A' ⊗[A] H →ₐ[A'] A'}
    (hp : ∀ l x, algebraMap A' L (p l x) = D.point l (towerMap A A' L H x))
    (hgen : Algebra.adjoin A' (Set.range (fun q : Fin D.n × Fin D.n ↦ Y q.1 q.2) ∪
      Set.range (fun q : Fin D.n × Fin D.n ↦ HopfAlgebra.antipode A' (Y q.1 q.2))) = ⊤)
    {d : A'} (hd : (Matrix.of fun l m ↦
      (D.matrix.map (D.point l) * D.matrix.map (D.point m)).trace).det * algebraMap A' L d = 1) :
    Nonempty (FaithfulTraceDatum A' (A' ⊗[A] H)) := by
  have hL : Function.Injective (algebraMap A' L) := Subtype.val_injective
  refine ⟨{
    n := D.n
    matrix := Matrix.of Y
    comul_matrix := comul_eq_sum_of_towerMap_eq D hY
    counit_matrix := fun i k ↦ hL ?_
    adjoin_eq_top := hgen
    r := D.r
    point := p
    coeff := c
    sum_point_smul_coeff := fun i k ↦ towerMap_injective hL ?_
    isUnit_det := .of_mul_eq_one d (hL ?_) }⟩
  · have h := LinearMap.counit_rTensor (IsScalarTower.toAlgHom A A' L).toLinearMap (Y i k)
    rw [← towerMap_eq_rTensor, hY, D.counit_matrix] at h
    refine h.symm.trans ?_
    split_ifs <;> simp
  · rw [map_sum, Matrix.of_apply, hY, ← D.sum_point_smul_coeff i k]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, hc, ← hY i k, ← hp, algebraMap_smul]
  · have hG : (algebraMap A' L).mapMatrix (Matrix.of fun l m ↦
        ((Matrix.of Y).map (p l) * (Matrix.of Y).map (p m)).trace) = Matrix.of fun l m ↦
          (D.matrix.map (D.point l) * D.matrix.map (D.point m)).trace := by
      ext l m
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
        Matrix.of_apply, map_sum, map_mul, hp, hY]
    rw [map_mul, RingHom.map_det, hG, map_one, hd]

end Subalgebra

/-- **Faithful trace data descend to finitely generated subrings.** Let `H` be a flat Hopf algebra
of finite type over `A`, and let `L` be an `A`-algebra. If `L ⊗[A] H` has a faithful trace datum,
then so does `A' ⊗[A] H` for some finitely generated `A`-subalgebra `A'` of `L`. -/
theorem exists_fg_nonempty {A L H : Type u} [CommRing A] [CommRing L]
    [Algebra A L] [CommRing H] [HopfAlgebra A H] [Algebra.FiniteType A H] [Module.Flat A H]
    (D : FaithfulTraceDatum L (L ⊗[A] H)) :
    ∃ A' : Subalgebra A L, A'.FG ∧ Nonempty (FaithfulTraceDatum A' (A' ⊗[A] H)) := by
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType A H).out
  -- Each of the data is defined over every subalgebra containing suitable finitely many scalars.
  choose t₁ hY using fun q : Fin D.n × Fin D.n ↦
    exists_finset_forall_mem_range_towerMap (A := A) (D.matrix q.1 q.2)
  choose t₂ hc using fun l ↦ exists_finset_forall_mem_range_towerMap (A := A) (D.coeff l)
  choose t₃ hgen using fun h : t ↦ Algebra.exists_finset_forall_mem_adjoin.{u, u, u}
    (x := 1 ⊗ₜ h.val) (D.adjoin_eq_top.ge trivial)
  obtain ⟨d, hd⟩ := D.isUnit_det.exists_right_inv
  let s : Set L := (⋃ q, ↑(t₁ q)) ∪ (⋃ l, ↑(t₂ l)) ∪ (⋃ h, ↑(t₃ h)) ∪
    insert d (Set.range fun q : Fin D.r × t ↦ D.point q.1 (1 ⊗ₜ q.2.val))
  have hs : s.Finite := (((Set.finite_iUnion fun q ↦ (t₁ q).finite_toSet).union
    (Set.finite_iUnion fun l ↦ (t₂ l).finite_toSet)).union
      (Set.finite_iUnion fun h ↦ (t₃ h).finite_toSet)).union ((Set.finite_range _).insert _)
  let A' := Algebra.adjoin A s
  have hsA : s ⊆ A' := Algebra.subset_adjoin
  simp only [s, Set.union_subset_iff, Set.iUnion_subset_iff, Set.insert_subset_iff,
    Set.range_subset_iff] at hsA
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, hdA, hp⟩ := hsA
  choose Y hY using fun i k ↦ hY (i, k) A' (h₁ (i, k))
  choose c hc using fun l ↦ hc l A' (h₂ l)
  choose p hp using fun l ↦ exists_algebraMap_apply_eq (A' := A') ht (D.point l) fun h hh ↦
    hp (l, ⟨h, hh⟩)
  exact ⟨A', Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩, nonempty_of_towerMap_eq D hY hc hp
    (adjoin_eq_top_of_towerMap_eq D hY ht fun h hh ↦ hgen ⟨h, hh⟩ A' fun x hx ↦
      ⟨⟨x, h₃ ⟨h, hh⟩ hx⟩, Subalgebra.algebraMap_apply _ _⟩)
    (d := ⟨d, hdA⟩) hd⟩

end Descent

section Field

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **A faithful trace datum kills the unipotent radical.** A reduced affine group of finite type
over an algebraically closed field of any characteristic that carries a faithful trace datum has
trivial unipotent radical, because the representation of the datum is faithful and completely
reducible. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    [IsReduced H] (D : FaithfulTraceDatum k H) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  have hcomul := (Comodule.map_comul_iff k D.matrix).mpr D.comul_matrix
  have hcounit := Comodule.counit_basisFun_of_map_counit k D.matrix
    ((Comodule.map_counit_iff k D.matrix).mpr D.counit_matrix)
  let : Comodule k H (Fin D.n → k) := Comodule.matrixComodule k D.matrix hcomul hcounit
  have hY : Comodule.coefficientMatrix (C := H) (Pi.basisFun k (Fin D.n)) = D.matrix :=
    Comodule.coefficientMatrix_matrixComodule k D.matrix hcomul hcounit
  exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_isFaithful k H _
    (Comodule.isCompletelyReducible_of_det_trace_ne_zero (Pi.basisFun k (Fin D.n)) D.point D.coeff
      (by rw [hY]; exact D.sum_point_smul_coeff) (by rw [hY]; exact D.isUnit_det.ne_zero))
    (Comodule.isFaithful_matrixComodule D.matrix hcomul hcounit D.adjoin_eq_top)

/-- **Reductive groups in characteristic zero carry faithful trace data**: a reductive group over an
algebraically closed field of characteristic zero has a faithful trace datum. -/
theorem nonempty_of_reductive [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) : Nonempty (FaithfulTraceDatum k H) := by
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := hM.finite
  let b := finBasis k M
  -- A faithful representation is completely reducible, so the trace criterion applies to it.
  obtain ⟨r, g, c, hc, hdet⟩ := (Comodule.isCompletelyReducible_of_reductive hH
    (M := M)).exists_det_trace_ne_zero b
  refine ⟨{
    n := finrank k M
    matrix := Comodule.coefficientMatrix (C := H) b
    comul_matrix := Comodule.comul_coefficientMatrix_eq_sum b
    counit_matrix := Comodule.counit_coefficientMatrix b
    adjoin_eq_top := ?_
    r := r
    point := g
    coeff := c
    sum_point_smul_coeff := hc
    isUnit_det := hdet.isUnit }⟩
  have hle : Comodule.matrixCoefficientSubalgebra (R := k) (C := H) (M := M) ≤
      Algebra.adjoin k (Set.range fun q : Fin (finrank k M) × Fin (finrank k M) ↦
        Comodule.coefficientMatrix (C := H) b q.1 q.2) := by
    refine Comodule.matrixCoefficientSubalgebra_le fun φ m ↦ ?_
    exact b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem
      (P := Subalgebra.toSubmodule (Algebra.adjoin k (Set.range fun q : Fin (finrank k M) ×
        Fin (finrank k M) ↦ Comodule.coefficientMatrix (C := H) b q.1 q.2)))
      (fun i j ↦ Algebra.subset_adjoin ⟨(i, j), rfl⟩) (Comodule.matrixCoefficient_mem_submodule φ m)
  refine eq_top_iff.mpr (((Comodule.isFaithful_iff_matrixCoefficientSubalgebra_sup_antipode_eq_top
    b).mp hM).ge.trans (sup_le (hle.trans (Algebra.adjoin_mono Set.subset_union_left)) ?_))
  refine (Subalgebra.map_mono hle).trans ?_
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  exact Algebra.adjoin_mono Set.subset_union_right

end Field

end FaithfulTraceDatum

end TauCeti
