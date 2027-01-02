/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.BaseChange
public import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Data.Matrix.Composition
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.CentralSimple.End
import TauCeti.Algebra.CentralSimple.Wedderburn
import TauCeti.RingTheory.Semisimple.EndAlgebra
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# The index of a central simple algebra

Every finite-dimensional central simple algebra `A` over a field `K` has a Wedderburn
presentation

`A ≃ₐ[K] Matrix (Fin n) (Fin n) D`

for a finite-dimensional central division algebra `D`. The division algebra is unique up to ring
isomorphism, and the matrix size `n` is unique. This file defines `TauCeti.Algebra.index K A` to be
the degree of one such `D`, then proves that every presentation computes the same number. Thus the
definition exposes no choice to its users.

The two numerical invariants of a presentation satisfy

`deg K A = n * index K A`.

The index is `1` exactly when `A` is split. Combining the construction with the maximal-subfield
theorem gives the index its arithmetic meaning: every central simple algebra has a finite separable
splitting field whose degree over `K` is exactly its index. Conversely, the index divides the degree
of every splitting field, separable or not, so the index is the least degree of a finite splitting
field.

## Main results

* `TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix`: the index is the degree of the division
  algebra in any Wedderburn presentation.
* `TauCeti.Algebra.deg_eq_mul_index_of_algEquiv_matrix`: the degree is the product of the matrix
  size and the index.
* `TauCeti.Algebra.isSplittingField_self_iff_index_eq_one`: a central simple algebra is split over
  its base field exactly when its index is one.
* `TauCeti.Algebra.exists_isSplittingField_finrank_eq_index`: every central simple algebra has a
  finite separable splitting field of degree its index.
* `TauCeti.Algebra.IsSplittingField.index_dvd_finrank`: the index divides the degree of every
  splitting field.
* `TauCeti.Algebra.isSplittingField_matrix_iff`: a field splits a positive-size matrix algebra over
  `A` exactly when it splits `A`.
* `TauCeti.Algebra.index_baseChange_dvd`: scalar extension replaces the index by a divisor.
* `TauCeti.Algebra.finrank_of_isSimpleModule`: the simple module has dimension
  `deg K A * index K A`.
* `TauCeti.Algebra.deg_moduleEnd_of_isSimpleModule`: the endomorphism algebra of the simple module
  has degree `index K A`.
* `TauCeti.Algebra.deg_mul_index_dvd_finrank`: `deg K A * index K A` divides the dimension of
  every module.

## References

See P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Section 2.4, and
R. S. Pierce, *Associative Algebras*, Chapter 13.
-/

public section

namespace TauCeti

open Module
open scoped TensorProduct

universe u v

namespace Algebra

attribute [local instance] Algebra.IsCentral.matrix

private structure WedderburnData (K : Type*) [Field K] (A : Type u) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] where
  matrixSize : ℕ
  matrixSize_neZero : NeZero matrixSize
  divisionAlgebra : Type u
  divisionRing : DivisionRing divisionAlgebra
  algebra : Algebra K divisionAlgebra
  isCentral : Algebra.IsCentral K divisionAlgebra
  finiteDimensional : FiniteDimensional K divisionAlgebra
  equiv : A ≃ₐ[K] Matrix (Fin matrixSize) (Fin matrixSize) divisionAlgebra

private theorem nonempty_wedderburnData (K : Type*) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    Nonempty (WedderburnData K A) := by
  obtain ⟨n, hn, D, hD, hDalg, hDcentral, hDfinite, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  exact ⟨⟨n, hn, D, hD, hDalg, hDcentral, hDfinite, e⟩⟩

private noncomputable def wedderburnData (K : Type*) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    WedderburnData K A :=
  Classical.choice (nonempty_wedderburnData K A)

variable (K : Type*) [Field K] (A : Type u) [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- The **index** of a finite-dimensional central simple algebra: the degree of the central
division algebra in a Wedderburn presentation.

Although the definition chooses a presentation, `TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix`
shows that every presentation gives the same value. -/
noncomputable def index : ℕ :=
  let W := wedderburnData K A
  let _ := W.divisionRing
  let _ := W.algebra
  deg K W.divisionAlgebra

variable {K A}

/-- **A Wedderburn presentation computes the index.** If `A` is `n × n` matrices over a
finite-dimensional central division algebra `D`, then the index of `A` is `deg K D`.

This is the characteristic property of `TauCeti.Algebra.index`; later results use it instead of
unfolding the choice made in the definition. -/
theorem index_eq_deg_of_algEquiv_matrix {n : ℕ} [NeZero n] {D : Type*} [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D]
    (e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D) : index K A = deg K D := by
  let W := wedderburnData K A
  let _ := W.divisionRing
  let _ := W.algebra
  let _ := W.isCentral
  let _ := W.finiteDimensional
  let _ := W.matrixSize_neZero
  have hsize : W.matrixSize = n :=
    (wedderburn_data_unique W.equiv.toRingEquiv e.toRingEquiv).1
  have hW := deg_eq_mul_deg_of_algEquiv_matrix W.equiv
  have hD := deg_eq_mul_deg_of_algEquiv_matrix e
  rw [hsize] at hW
  -- Unfold `index` here to expose the chosen Wedderburn division algebra.  The public
  -- presentation-independent rewrite proved by this theorem is not yet available.
  change deg K W.divisionAlgebra = deg K D
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne n)) (hW.symm.trans hD)

/-- **The degree read from a Wedderburn presentation.** If `A ≃ Mₙ(D)`, then
`deg K A = n * index K A`. -/
theorem deg_eq_mul_index_of_algEquiv_matrix {n : ℕ} [NeZero n] {D : Type*} [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D]
    (e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D) : deg K A = n * index K A := by
  rw [deg_eq_mul_deg_of_algEquiv_matrix e, index_eq_deg_of_algEquiv_matrix e]

/-- The index is invariant under isomorphism of central simple `K`-algebras. -/
theorem index_eq_of_algEquiv {B : Type v} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (e : A ≃ₐ[K] B) : index K A = index K B := by
  let W := wedderburnData K A
  let _ := W.divisionRing
  let _ := W.algebra
  let _ := W.isCentral
  let _ := W.finiteDimensional
  let _ := W.matrixSize_neZero
  exact (index_eq_deg_of_algEquiv_matrix W.equiv).trans
    (index_eq_deg_of_algEquiv_matrix (e.symm.trans W.equiv)).symm

/-- Passing to a positive-size full matrix algebra does not change the index. -/
@[simp]
theorem index_matrix (n : ℕ) [NeZero n] :
    index K (Matrix (Fin n) (Fin n) A) = index K A := by
  let W := wedderburnData K A
  let _ := W.divisionRing
  let _ := W.algebra
  let _ := W.isCentral
  let _ := W.finiteDimensional
  let _ := W.matrixSize_neZero
  let _ : NeZero (n * W.matrixSize) := inferInstance
  let e : Matrix (Fin n) (Fin n) A ≃ₐ[K]
      Matrix (Fin (n * W.matrixSize)) (Fin (n * W.matrixSize)) W.divisionAlgebra :=
    (W.equiv.mapMatrix (m := Fin n)).trans <|
      (Matrix.compAlgEquiv (Fin n) (Fin W.matrixSize) W.divisionAlgebra K).trans <|
        Matrix.reindexAlgEquiv K W.divisionAlgebra finProdFinEquiv
  exact (index_eq_deg_of_algEquiv_matrix e).trans
    (index_eq_deg_of_algEquiv_matrix W.equiv).symm

/-- The index of a central division algebra is its degree. -/
@[simp]
theorem index_eq_deg_of_divisionRing (D : Type u) [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] : index K D = deg K D :=
  (index_matrix (K := K) (A := D) 1).symm.trans
    (index_eq_deg_of_algEquiv_matrix (AlgEquiv.refl :
      Matrix (Fin 1) (Fin 1) D ≃ₐ[K] Matrix (Fin 1) (Fin 1) D))

variable (K A)

/-- The index of a central simple algebra is positive. -/
theorem index_pos : 0 < index K A := by
  let W := wedderburnData K A
  let _ := W.divisionRing
  let _ := W.algebra
  let _ := W.isCentral
  let _ := W.finiteDimensional
  let _ := W.matrixSize_neZero
  rw [index_eq_deg_of_algEquiv_matrix W.equiv]
  exact deg_pos K W.divisionAlgebra

/-- The index of a central simple algebra is nonzero. -/
@[simp]
theorem index_ne_zero : index K A ≠ 0 :=
  (index_pos K A).ne'

/-- The index divides the degree of a central simple algebra. -/
theorem index_dvd_deg : index K A ∣ deg K A := by
  let W := wedderburnData K A
  let _ := W.divisionRing
  let _ := W.algebra
  let _ := W.isCentral
  let _ := W.finiteDimensional
  let _ := W.matrixSize_neZero
  refine ⟨W.matrixSize, ?_⟩
  rw [deg_eq_mul_index_of_algEquiv_matrix W.equiv, mul_comm]

/-- The index is at most the degree of a central simple algebra. -/
theorem index_le_deg : index K A ≤ deg K A :=
  Nat.le_of_dvd (deg_pos K A) (index_dvd_deg K A)

/-- **A central simple algebra is split over its base field exactly when its index is one.** -/
theorem isSplittingField_self_iff_index_eq_one :
    IsSplittingField K A K ↔ index K A = 1 := by
  constructor
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := (isSplittingField_self_iff K A).1 h
    have hn : n ≠ 0 := by
      intro hn
      have hrank := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_matrix, Fintype.card_fin, hn, zero_mul] at hrank
      simp only [zero_mul] at hrank
      exact Module.finrank_pos.ne' hrank
    let _ : NeZero n := ⟨hn⟩
    rw [index_eq_deg_of_algEquiv_matrix e, deg_self]
  · intro hindex
    let W := wedderburnData K A
    let _ := W.divisionRing
    let _ := W.algebra
    let _ := W.isCentral
    let _ := W.finiteDimensional
    let _ := W.matrixSize_neZero
    have hdeg : deg K W.divisionAlgebra = 1 :=
      (index_eq_deg_of_algEquiv_matrix W.equiv).symm.trans hindex
    have hfinrank : finrank K W.divisionAlgebra = 1 := by
      rw [← deg_sq K W.divisionAlgebra, hdeg, one_pow]
    let dToK : W.divisionAlgebra ≃ₐ[K] K :=
      (AlgEquiv.ofBijective (_root_.Algebra.ofId K W.divisionAlgebra)
        (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hfinrank)).symm
    exact (isSplittingField_self_iff K A).2
      ⟨W.matrixSize, ⟨W.equiv.trans (AlgEquiv.mapMatrix dToK)⟩⟩

/-- Over an algebraically closed field every central simple algebra has index one. -/
theorem index_eq_one_of_isAlgClosed [IsAlgClosed K] : index K A = 1 :=
  (isSplittingField_self_iff_index_eq_one K A).1
    (isSplittingField_of_isSepClosed K A K)

/-- Over a finite field every central simple algebra has index one. -/
theorem index_eq_one_of_finite [Finite K] : index K A = 1 :=
  (isSplittingField_self_iff_index_eq_one K A).1
    (isSplittingField_self_of_finite K A)

/-- **Every central simple algebra has a finite separable splitting field of degree its index.**

Choose `A ≃ Mₙ(D)`, take a separable maximal subfield `L` of `D`, and use that `L` splits `D`. It
then splits `Mₙ(D)`, hence `A`, while `finrank K L = deg K D = index K A`. -/
theorem exists_isSplittingField_finrank_eq_index :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      _root_.Algebra.IsSeparable K L ∧ finrank K L = index K A ∧ IsSplittingField K A L := by
  let W := wedderburnData K A
  let _ := W.divisionRing
  let _ := W.algebra
  let _ := W.isCentral
  let _ := W.finiteDimensional
  let _ := W.matrixSize_neZero
  obtain ⟨L, hLfield, hLalg, -, hLfinite, hLsep, hLdegree, hsplit⟩ :=
    exists_isSplittingField_isSeparable_finrank_eq_deg K W.divisionAlgebra
  let _ : Field L := hLfield
  let _ : Algebra K L := hLalg
  refine ⟨L, inferInstance, inferInstance, hLfinite, hLsep, ?_, ?_⟩
  · rw [hLdegree, index_eq_deg_of_algEquiv_matrix W.equiv]
  · exact IsSplittingField.of_algEquiv K _ L W.equiv.symm
      (IsSplittingField.matrix K W.divisionAlgebra L hsplit W.matrixSize)

/-! ### Every splitting field has degree divisible by the index -/

variable {K A}

/-- **A field splitting a full matrix algebra over `A` splits `A`.** The size `n` must be
positive: every field splits the zero algebra `Matrix (Fin 0) (Fin 0) A`. -/
theorem IsSplittingField.of_matrix {L : Type*} [Field L] [Algebra K L] {n : ℕ} [NeZero n]
    (h : IsSplittingField K (Matrix (Fin n) (Fin n) A) L) : IsSplittingField K A L := by
  -- `L ⊗[K] A` has index one over `L`: `Mₙ(L ⊗[K] A) ≃ L ⊗[K] Mₙ(A)` is split, and passing to a
  -- matrix algebra does not change the index.
  have hsplit : index L (L ⊗[K] Matrix (Fin n) (Fin n) A) = 1 :=
    (isSplittingField_self_iff_index_eq_one L _).1
      ((isSplittingField_baseChange_self_iff K _ L).2 h)
  rw [← isSplittingField_baseChange_self_iff, isSplittingField_self_iff_index_eq_one,
    ← index_matrix (K := L) n, ← index_eq_of_algEquiv (matrixCoeffBaseChangeAlgEquiv K L (Fin n) A),
    hsplit]

/-- A field splits a positive-size full matrix algebra over `A` exactly when it splits `A`. -/
@[simp]
theorem isSplittingField_matrix_iff {L : Type*} [Field L] [Algebra K L] (n : ℕ) [NeZero n] :
    IsSplittingField K (Matrix (Fin n) (Fin n) A) L ↔ IsSplittingField K A L :=
  ⟨IsSplittingField.of_matrix, fun h ↦ h.matrix K A L n⟩

/-- **The index divides the degree of every splitting field.** If `L` splits the central simple
algebra `A`, then `index K A ∣ finrank K L`.

No finiteness or separability of `L / K` is assumed; when `L / K` is infinite, `finrank K L = 0`
and the statement holds trivially. Together with
`TauCeti.Algebra.exists_isSplittingField_finrank_eq_index`, this makes the index the least degree
of a finite splitting field. -/
theorem IsSplittingField.index_dvd_finrank {L : Type*} [Field L] [Algebra K L]
    (h : IsSplittingField K A L) : index K A ∣ finrank K L := by
  -- Write `A ≃ Mₙ(D)`; then `L` splits the division algebra `D`, whose degree is the index.
  obtain ⟨n, _, D, _, _, _, _, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  rw [index_eq_deg_of_algEquiv_matrix e]
  exact (h.of_algEquiv K A L e).of_matrix.deg_dvd_finrank

/-- The index is at most the degree of every finite splitting field. -/
theorem IsSplittingField.index_le_finrank {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (h : IsSplittingField K A L) : index K A ≤ finrank K L :=
  Nat.le_of_dvd Module.finrank_pos h.index_dvd_finrank

/-- **The index drops to a divisor under scalar extension**: for a field extension `L/K`, the index
of `L ⊗[K] A` divides the index of `A`. -/
theorem index_baseChange_dvd (L : Type*) [Field L] [Algebra K L] :
    index L (L ⊗[K] A) ∣ index K A := by
  -- Write `A ≃ Mₙ(D)`; then `L ⊗[K] A ≃ Mₙ(L ⊗[K] D)`, whose index divides the degree of `D`.
  obtain ⟨n, _, D, _, _, _, _, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  rw [index_eq_deg_of_algEquiv_matrix e, ← deg_baseChange K L D,
    index_eq_of_algEquiv ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := L)) e).trans
      (matrixCoeffBaseChangeAlgEquiv K L (Fin n) D)), index_matrix]
  exact index_dvd_deg L (L ⊗[K] D)

section Modules

variable (K A)

/-- **The dimension of the simple module.** Over a central simple `K`-algebra `A`, the simple module
has dimension `deg K A * index K A`. -/
theorem finrank_of_isSimpleModule (S : Type*) [AddCommGroup S] [Module K S] [Module A S]
    [IsScalarTower K A S] [IsSimpleModule A S] : finrank K S = deg K A * index K A := by
  obtain ⟨n, _, D, _, _, _, _, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  -- The columns `Dⁿ` are a simple module over `A ≃ Mₙ(D)`, so they are isomorphic to `S`.
  let _ : Module A (Fin n → D) := Module.compHom _ (e : A →+* Matrix (Fin n) (Fin n) D)
  have : IsScalarTower K A (Fin n → D) := e.toAlgHom.isScalarTower_compHom
  have : RingHomSurjective (e : A →+* Matrix (Fin n) (Fin n) D) := ⟨e.surjective⟩
  let l : (Fin n → D) →ₛₗ[(e : A →+* Matrix (Fin n) (Fin n) D)] (Fin n → D) :=
    { AddMonoidHom.id _ with map_smul' := fun _ _ ↦ rfl }
  have : IsSimpleModule A (Fin n → D) :=
    (l.isSimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule A S (Fin n → D)
  rw [(φ.restrictScalars K).finrank_eq,
    deg_eq_mul_index_of_algEquiv_matrix e, index_eq_deg_of_algEquiv_matrix e,
    finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← deg_sq K D, sq, mul_assoc]

/-- **The degree of the endomorphism algebra of the simple module.** For a simple module `S` over a
finite-dimensional central simple `K`-algebra `A`, the degree of `Module.End A S` is the index of
`A`. -/
@[simp]
theorem deg_moduleEnd_of_isSimpleModule (S : Type*) [AddCommGroup S] [Module K S] [Module A S]
    [IsScalarTower K A S] [IsSimpleModule A S] : deg K (Module.End A S) = index K A := by
  classical
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have : Module.Finite K S := Module.Finite.trans A S
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨e⟩ := IsSimpleRing.nonempty_algEquiv_matrix_mulOpposite_end K (R := A) (M := S)
  have : NeZero (finrank K S) := ⟨finrank_pos.ne'⟩
  have : NeZero (finrank K A) := ⟨finrank_pos.ne'⟩
  have := isCentral_moduleEnd K A S
  rw [← index_matrix (K := K) (A := A) (finrank K S), index_eq_deg_of_algEquiv_matrix e]
  exact deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K).finrank_eq

/-- **The dimension of a module over a central simple algebra** `A` is a multiple of
`deg K A * index K A`. For an infinite-dimensional module, `finrank` is zero. -/
theorem deg_mul_index_dvd_finrank (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] : deg K A * index K A ∣ finrank K M := by
  by_cases hM : FiniteDimensional K M
  · have : IsArtinianRing A := IsArtinianRing.of_finite K A
    have : Module.Finite A M := .of_restrictScalars_finite K A M
    obtain ⟨S, _⟩ := IsSemisimpleModule.exists_simple_submodule A A
    obtain ⟨n, ⟨φ⟩⟩ := (IsIsotypicOfType.of_isSimpleRing A S M).linearEquiv_fun
    rw [(φ.restrictScalars K).finrank_eq, finrank_pi_fintype, Finset.sum_const,
      finrank_of_isSimpleModule K A S]
    exact Dvd.intro_left _ rfl
  · rw [finrank_of_not_finite hM]
    exact dvd_zero _

end Modules

end Algebra

end TauCeti
