/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Faithful
import Mathlib.RingTheory.Adjoin.FG
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.MatrixComodule
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.TraceForm
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Faithful representations with nondegenerate trace form over a ring

Over an algebraically closed field, a reduced affine group of finite type has trivial unipotent
radical as soon as it has a faithful completely reducible representation, and complete reducibility
follows from the nondegeneracy of the trace pairing on the algebra spanned by the values of the
representation. This file expresses these two conditions over an arbitrary base ring `R` by finitely
many identities, in the structure `TauCeti.FaithfulTraceDatum`. A faithful trace datum can be
extended along every homomorphism `R → S`, so it gives a completely reducible faithful
representation on every geometric fibre at once.

Conversely, a faithful trace datum over a large ring, for example over an algebraically closed
field, is already defined over a finitely generated subring. This is what makes the triviality of
the unipotent radical spread out from the geometric generic fibre.

## Main declarations

* `TauCeti.FaithfulTraceDatum`: a faithful representation together with points at which the trace
  form is nondegenerate.
* `TauCeti.FaithfulTraceDatum.baseChange`: extension of scalars.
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
extended along ring homomorphisms and descends to a finitely generated subring. -/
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

/-- The scalar extension of a faithful trace datum. -/
noncomputable def baseChange {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (D : FaithfulTraceDatum R H) (S : Type u) [CommRing S] [Algebra R S] :
    FaithfulTraceDatum S (S ⊗[R] H) where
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
    simp [Matrix.trace, Matrix.mul_apply]

section Descent

/-- An element of the subalgebra generated by a set over `L` already lies in the subalgebra
generated over every sufficiently large subring of `L`. -/
private theorem exists_fg_forall_le_mem_adjoin {A L Z : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [CommRing Z] [Algebra L Z] {S : Set Z} {z : Z} (hz : z ∈ Algebra.adjoin L S) :
    ∃ A₀ : Subalgebra A L, A₀.FG ∧ ∀ A' : Subalgebra A L, A₀ ≤ A' → z ∈ Algebra.adjoin A' S := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨⊥, Subalgebra.fg_bot, fun _ _ ↦ Algebra.subset_adjoin hx⟩
  | algebraMap l =>
    exact ⟨Algebra.adjoin A {l}, ⟨{l}, by simp⟩, fun A' h ↦
      (Algebra.adjoin A' S).algebraMap_mem ⟨l, h (Algebra.self_mem_adjoin_singleton A l)⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨A₁, h₁, hx⟩ := hx
    obtain ⟨A₂, h₂, hy⟩ := hy
    exact ⟨A₁ ⊔ A₂, h₁.sup h₂, fun A' h ↦
      add_mem (hx A' (le_sup_left.trans h)) (hy A' (le_sup_right.trans h))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A₁, h₁, hx⟩ := hx
    obtain ⟨A₂, h₂, hy⟩ := hy
    exact ⟨A₁ ⊔ A₂, h₁.sup h₂, fun A' h ↦
      mul_mem (hx A' (le_sup_left.trans h)) (hy A' (le_sup_right.trans h))⟩

/-- Finitely many conditions that hold at every sufficiently large subalgebra hold simultaneously.
-/
private theorem exists_fg_forall_of_finite {A L ι : Type*} [CommRing A] [CommRing L] [Algebra A L]
    [Finite ι] {P : ι → Subalgebra A L → Prop}
    (h : ∀ i, ∃ A₀ : Subalgebra A L, A₀.FG ∧ ∀ A' : Subalgebra A L, A₀ ≤ A' → P i A') :
    ∃ A₀ : Subalgebra A L, A₀.FG ∧ ∀ A' : Subalgebra A L, A₀ ≤ A' → ∀ i, P i A' := by
  have := Fintype.ofFinite ι
  choose B hB hP using h
  exact ⟨Finset.univ.sup B, Finset.sup_induction Subalgebra.fg_bot (fun _ ha _ hb ↦ ha.sup hb)
    fun i _ ↦ hB i, fun A' h i ↦ hP i A' ((Finset.le_sup (Finset.mem_univ i)).trans h)⟩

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

private theorem towerMap_injective [Module.Flat A H] (h : Function.Injective (algebraMap A' L)) :
    Function.Injective (towerMap A A' L H) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := H)
    (IsScalarTower.toAlgHom A A' L).toLinearMap h

private theorem antipode_towerMap (x : A' ⊗[A] H) : HopfAlgebra.antipode L (towerMap A A' L H x) =
    towerMap A A' L H (HopfAlgebra.antipode A' x) := by
  induction x with
  | tmul a h => simp [TensorProduct.antipode_def]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem counit_towerMap (x : A' ⊗[A] H) : Coalgebra.counit (R := L) (towerMap A A' L H x) =
    algebraMap A' L (Coalgebra.counit (R := A') x) := by
  induction x with
  | tmul a h =>
    simp [TensorProduct.counit_tmul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

open TensorProduct.AlgebraTensorModule in
/-- A formula for the comultiplication over `A'` can be checked over an extension of `A'`. -/
private theorem comul_eq_sum_of_comul_towerMap_eq_sum [Module.Flat A H]
    (hL : Function.Injective (algebraMap A' L)) {ι : Type*} (s : Finset ι) {x : A' ⊗[A] H}
    {u v : ι → A' ⊗[A] H} (h : Coalgebra.comul (R := L) (towerMap A A' L H x) =
      ∑ i ∈ s, towerMap A A' L H (u i) ⊗ₜ[L] towerMap A A' L H (v i)) :
    Coalgebra.comul (R := A') x = ∑ i ∈ s, u i ⊗ₜ[A'] v i := by
  let f : A' →ₗ[A] L := (IsScalarTower.toAlgHom A A' L).toLinearMap
  have hf : Function.Injective (f.rTensor (H ⊗[A] H)) :=
    Module.Flat.rTensor_preserves_injective_linearMap f hL
  refine (distribBaseChange A A' H H).symm.injective (hf ((distribBaseChange A L H H).injective ?_))
  have h₀ (y : A' ⊗[A] H) : f.rTensor (H ⊗[A] H) ((Coalgebra.comul (R := A)).baseChange A' y) =
      (Coalgebra.comul (R := A)).baseChange L (towerMap A A' L H y) := by
    induction y with
    | tmul a h => simp [f]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁ : distribBaseChange A L H H (f.rTensor _ ((distribBaseChange A A' H H).symm
      (Coalgebra.comul (R := A') x))) = Coalgebra.comul (R := L) (towerMap A A' L H x) := by
    simp only [Coalgebra.baseChange_comul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, h₀]
  have h₂ (u v : A' ⊗[A] H) : distribBaseChange A L H H (f.rTensor _
      ((distribBaseChange A A' H H).symm (u ⊗ₜ v))) =
        towerMap A A' L H u ⊗ₜ[L] towerMap A A' L H v := by
    induction u with
    | tmul a h =>
      induction v with
      | tmul a' h' =>
        rw [distribBaseChange_symm_tmul, LinearMap.rTensor_tmul, distribBaseChange_tmul,
          towerMap_tmul, towerMap_tmul, TensorProduct.tmul_eq_smul_one_tmul (algebraMap A' L a') h',
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul]
        simp [f, mul_comm]
      | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
    | add u w hu hw => simp only [TensorProduct.add_tmul, map_add, hu, hw]
  rw [h₁, h, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (h₂ _ _).symm

end Tower

/-- An element of `L ⊗[A] H` is defined over every sufficiently large subalgebra of `L`. -/
private theorem exists_fg_forall_le_mem_range_towerMap {A L H : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [CommRing H] [HopfAlgebra A H] (z : L ⊗[A] H) :
    ∃ A₀ : Subalgebra A L, A₀.FG ∧ ∀ A' : Subalgebra A L, A₀ ≤ A' →
      z ∈ Set.range (towerMap A A' L H) := by
  induction z with
  | tmul l h =>
    refine ⟨Algebra.adjoin A {l}, ⟨{l}, by simp⟩, fun A' hA' ↦
      ⟨⟨l, hA' (Algebra.self_mem_adjoin_singleton A l)⟩ ⊗ₜ h, ?_⟩⟩
    rw [towerMap_tmul]
    rfl
  | add x y hx hy =>
    obtain ⟨A₁, h₁, hx⟩ := hx
    obtain ⟨A₂, h₂, hy⟩ := hy
    refine ⟨A₁ ⊔ A₂, h₁.sup h₂, fun A' h ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hx A' (le_sup_left.trans h)
    obtain ⟨y, rfl⟩ := hy A' (le_sup_right.trans h)
    exact ⟨x + y, map_add _ _ _⟩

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
    simp only [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_mul]
    rfl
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
    · exact (antipode_towerMap _).symm.trans (congrArg _ (hY _ _))
  rw [eq_top_iff, ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := A') t ht,
    Algebra.adjoin_le_iff]
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨x, hx, hxh⟩ := himg.ge (hgen h hh)
  have : x = 1 ⊗ₜ h := towerMap_injective Subtype.val_injective (hxh.trans (by simp))
  have hx' : (1 : A') ⊗ₜ[A] h ∈ N := this ▸ hx
  exact hx'

/-- A faithful trace datum over `L` whose constituents are defined over `A'` comes from one over
`A'`. -/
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
    comul_matrix := fun i k ↦ comul_eq_sum_of_comul_towerMap_eq_sum hL _ ?_
    counit_matrix := fun i k ↦ hL ?_
    adjoin_eq_top := hgen
    r := D.r
    point := p
    coeff := c
    sum_point_smul_coeff := fun i k ↦ towerMap_injective hL ?_
    isUnit_det := .of_mul_eq_one d (hL ?_) }⟩
  · simp only [Matrix.of_apply, hY, D.comul_matrix]
  · rw [← counit_towerMap, Matrix.of_apply, hY, D.counit_matrix]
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

/-- **A faithful trace datum descends to a finitely generated subring.** Let `H` be a flat Hopf
algebra of finite type over `A`, and let `L` be an `A`-algebra. Every faithful trace datum for
`L ⊗[A] H` comes from data over a finitely generated `A`-subalgebra of `L`. -/
theorem exists_fg_nonempty {A L H : Type u} [CommRing A] [CommRing L]
    [Algebra A L] [CommRing H] [HopfAlgebra A H] [Algebra.FiniteType A H] [Module.Flat A H]
    (D : FaithfulTraceDatum L (L ⊗[A] H)) :
    ∃ A' : Subalgebra A L, A'.FG ∧ Nonempty (FaithfulTraceDatum A' (A' ⊗[A] H)) := by
  classical
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType A H).out
  -- Collect a finitely generated subalgebra over which all the data are defined.
  obtain ⟨A₁, h₁, hY⟩ := exists_fg_forall_of_finite (ι := Fin D.n × Fin D.n) fun q ↦
    exists_fg_forall_le_mem_range_towerMap (A := A) (D.matrix q.1 q.2)
  obtain ⟨A₂, h₂, hc⟩ := exists_fg_forall_of_finite fun l ↦
    exists_fg_forall_le_mem_range_towerMap (A := A) (D.coeff l)
  obtain ⟨A₃, h₃, hgen⟩ := exists_fg_forall_of_finite (ι := t) fun h ↦
    exists_fg_forall_le_mem_adjoin (A := A) (z := 1 ⊗ₜ h.val) (D.adjoin_eq_top.ge trivial)
  obtain ⟨d, hd⟩ := D.isUnit_det.exists_right_inv
  let A₄ : Subalgebra A L := Algebra.adjoin A
    (insert d (Set.range fun q : Fin D.r × t ↦ D.point q.1 (1 ⊗ₜ q.2.val)))
  have h₄ : A₄.FG := Subalgebra.fg_def.mpr ⟨_, (Set.finite_range _).insert _, rfl⟩
  let A' := A₁ ⊔ A₂ ⊔ A₃ ⊔ A₄
  have hA₄ : A₄ ≤ A' := le_sup_right
  choose Y hY using fun i k ↦
    hY A' (le_sup_left.trans (le_sup_left.trans le_sup_left)) (i, k)
  choose c hc using hc A' (le_sup_right.trans (le_sup_left.trans le_sup_left))
  choose p hp using fun l ↦ exists_algebraMap_apply_eq (A' := A') ht (D.point l) fun h hh ↦
    hA₄ (Algebra.subset_adjoin (.inr ⟨(l, ⟨h, hh⟩), rfl⟩))
  exact ⟨A', ((h₁.sup h₂).sup h₃).sup h₄, nonempty_of_towerMap_eq D hY hc hp
    (adjoin_eq_top_of_towerMap_eq D hY ht fun h hh ↦
      hgen A' (le_sup_right.trans le_sup_left) ⟨h, hh⟩)
    (d := ⟨d, hA₄ (Algebra.subset_adjoin (.inl rfl))⟩) hd⟩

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

/-- **Reductive groups in characteristic zero carry faithful trace data.** Every faithful
representation of a reductive group over an algebraically closed field of characteristic zero is
completely reducible, so it can be completed to a faithful trace datum. -/
theorem nonempty_of_reductive [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) : Nonempty (FaithfulTraceDatum k H) := by
  have : Algebra.Smooth k H := hH.smooth
  have : IsReduced H := isReduced_of_smooth k H
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := hM.finite
  let b := finBasis k M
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
