/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Index
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Invariant
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Period

/-!
# Classification of central simple algebras over a local field

Let `K` be a nonarchimedean local field. The local invariant
`TauCeti.ClassFieldTheory.invMap K : Br K ≃+ ℚ/ℤ` classifies the Brauer classes of `K`. This file
classifies the central simple algebras themselves, by their degree and their invariant.

The link between the two is the index, the degree of the division algebra in a Brauer class: it is
the order of the invariant, that is, the denominator of an element of `ℚ/ℤ`. Over every field the
period of a class divides its index (`TauCeti.BrauerGroup.orderOf_mk_dvd_index`). Conversely, if
the invariant of a class has order `n`, then the unramified extension of `K` of degree `n` splits
the class, so the index divides `n`.

So the invariants that occur in degree `n ≥ 1` are the elements of `(1/n)ℤ/ℤ`, each for exactly one
algebra up to isomorphism. The algebra of degree `n` with invariant `r/d` in lowest terms is
`M_m(D)` with `D` a central division algebra of degree `d` and `n = m * d`.

## Main results

* `BrauerGroup.index_eq_addOrderOf_invMap`, `CSA.index_eq_addOrderOf_invMap`: the index of a Brauer
  class, or of a central simple algebra, is the order of its local invariant.
* `BrauerGroup.orderOf_eq_index_of_isNonarchimedeanLocalField`: the period of a Brauer class of a
  nonarchimedean local field is its index.
* `TauCeti.CSA.nonempty_algEquiv_iff_deg_eq_and_invMap_eq`: two central simple algebras are
  isomorphic exactly when they have the same degree and the same invariant.
* `TauCeti.CSA.exists_deg_eq_and_invMap_eq_iff`: an element `x` of `ℚ/ℤ` is the invariant of a
  central simple algebra of degree `n ≥ 1` exactly when `n • x = 0`.
* `AddCircle.exists_divisionAlgebra_invMap_eq`: every `x` in `ℚ/ℤ` is the invariant
  of a central division algebra, of dimension the square of the order of `x`.
* `CSA.deg_eq_mul_addOrderOf_invMap_of_algEquiv_matrix`: if `A ≃ M_m(D)` for a division
  ring `D`, then the degree of `A` is `m` times the order of the invariant of `A`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
* I. Reiner, *Maximal Orders*, §§31–32.
* The local period–index and division algebra arguments follow the number field proofs
  `BrauerGroup.orderOf_eq_index` and
  `TauCeti.ClassFieldTheory.exists_divisionAlgebra_of_sum_eq_zero`.
-/

public section

noncomputable section

open TauCeti TauCeti.ClassFieldTheory
open TauCeti.BrauerGroup (mk)

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

namespace BrauerGroup

/-- **Period equals index over a nonarchimedean local field**: the order of a Brauer class is the
degree of its division algebra. -/
theorem orderOf_eq_index_of_isNonarchimedeanLocalField (x : BrauerGroup.{0, 0} K) :
    orderOf x = x.index := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
  rw [index_mk]
  have hdvd := TauCeti.BrauerGroup.orderOf_mk_dvd_index A
  refine Nat.dvd_antisymm hdvd ?_
  -- The unramified extension of degree the period splits `A`.
  have hn : orderOf (mk A) ≠ 0 := ne_zero_of_dvd_ne_zero (Algebra.index_ne_zero K A) hdvd
  have hzero : orderOf (mk A) • Additive.ofMul (mk A) = 0 := by
    rw [← ofMul_pow, pow_orderOf_eq_one, ofMul_one]
  have hsplit : Algebra.IsSplittingField K A
      (unramifiedExtension K (SeparableClosure K) (orderOf (mk A))) := by
    rw [TauCeti.BrauerGroup.isSplittingField_iff_finrank_nsmul_invMap_eq_zero,
      finrank_unramifiedExtension hn, ← map_nsmul, ← map_nsmul, hzero]
    simp
  simpa only [finrank_unramifiedExtension hn] using hsplit.index_dvd_finrank

/-- **The index of a Brauer class of a nonarchimedean local field is the order of its local
invariant**, the denominator of an element of `ℚ/ℤ`. -/
theorem index_eq_addOrderOf_invMap (x : BrauerGroup.{0, 0} K) :
    x.index = addOrderOf (invMap K (brauerGroupEquivBr K (.ofMul x))) := by
  rw [AddEquiv.addOrderOf_eq, AddEquiv.addOrderOf_eq, addOrderOf_ofMul_eq_orderOf,
    orderOf_eq_index_of_isNonarchimedeanLocalField]

end BrauerGroup

namespace CSA

/-- **The index of a central simple algebra over a nonarchimedean local field is the order of its
local invariant.** -/
theorem index_eq_addOrderOf_invMap (A : CSA.{0, 0} K) :
    Algebra.index K A =
      addOrderOf (invMap K (brauerGroupEquivBr K (.ofMul (TauCeti.BrauerGroup.mk A)))) := by
  rw [← BrauerGroup.index_mk, BrauerGroup.index_eq_addOrderOf_invMap]

/-- **The degree and local invariant determine the matrix size.** If a central simple algebra
`A` over a nonarchimedean local field is isomorphic to the `m × m` matrices over a division ring,
then the degree of `A` is `m` times the order of the local invariant of `A`. -/
theorem deg_eq_mul_addOrderOf_invMap_of_algEquiv_matrix (A : CSA.{0, 0} K) {m : ℕ}
    {D : Type*} [DivisionRing D] [Algebra K D]
    (e : A ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    Algebra.deg K A =
      m * addOrderOf (invMap K (brauerGroupEquivBr K (.ofMul (TauCeti.BrauerGroup.mk A)))) := by
  obtain ⟨n, _, E, _, _, _, _, _, ⟨f⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  have hsize := (TauCeti.wedderburn_data_unique f.toRingEquiv e.toRingEquiv).1
  rw [Algebra.deg_eq_mul_index_of_algEquiv_matrix f, hsize, index_eq_addOrderOf_invMap]

end CSA

namespace TauCeti.CSA

/-- **Central simple algebras over a nonarchimedean local field are classified by degree and
invariant**: two of them are isomorphic over `K` exactly when they have the same degree and the
same local invariant. -/
theorem nonempty_algEquiv_iff_deg_eq_and_invMap_eq {A B : _root_.CSA.{0, 0} K} :
    Nonempty (A ≃ₐ[K] B) ↔ Algebra.deg K A = Algebra.deg K B ∧
      invMap K (brauerGroupEquivBr K (.ofMul (TauCeti.BrauerGroup.mk A))) =
        invMap K (brauerGroupEquivBr K (.ofMul (TauCeti.BrauerGroup.mk B))) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨Algebra.deg_eq_of_algEquiv e, ?_⟩, fun ⟨hdeg, hinv⟩ ↦ ?_⟩
  · rw [TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv e]
  · have hmk : TauCeti.BrauerGroup.mk A = TauCeti.BrauerGroup.mk B :=
      Additive.ofMul.injective ((brauerGroupEquivBr K).injective ((invMap K).injective hinv))
    refine TauCeti.BrauerGroup.nonempty_algEquiv_of_mk_eq_mk_of_finrank_eq hmk ?_
    rw [← Algebra.deg_sq, hdeg, Algebra.deg_sq]

/-- **The invariants of the central simple algebras of degree `n`**: for `n ≥ 1`, an element `x` of
`ℚ/ℤ` is the local invariant of a central simple algebra of degree `n` over `K` exactly when
`n • x = 0`. By `TauCeti.CSA.nonempty_algEquiv_iff_deg_eq_and_invMap_eq` the algebra is unique up to
isomorphism. -/
theorem exists_deg_eq_and_invMap_eq_iff {n : ℕ} (hn : n ≠ 0) {x : AddCircle (1 : ℚ)} :
    (∃ A : _root_.CSA.{0, 0} K, Algebra.deg K A = n ∧
      invMap K (brauerGroupEquivBr K (.ofMul (TauCeti.BrauerGroup.mk A))) = x) ↔ n • x = 0 := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨A, rfl, rfl⟩
    exact _root_.CSA.index_eq_addOrderOf_invMap A ▸ Algebra.index_dvd_deg K A
  · intro h
    obtain ⟨y, rfl⟩ := ((brauerGroupEquivBr K).trans (invMap K)).surjective x
    obtain ⟨A, hA, hdeg⟩ := BrauerGroup.exists_mk_eq_and_deg_eq_of_index_dvd (x := y.toMul) hn
      (BrauerGroup.index_eq_addOrderOf_invMap y.toMul ▸ h)
    exact ⟨A, hdeg, by rw [hA, ofMul_toMul, AddEquiv.trans_apply]⟩

end TauCeti.CSA

namespace AddCircle

/-- **Every element of `ℚ/ℤ` is the invariant of a central division algebra**: for `x` in `ℚ/ℤ`
there is a finite-dimensional central division algebra over the nonarchimedean local field `K` with
local invariant `x`, and its dimension is the square of the order of `x`. -/
theorem exists_divisionAlgebra_invMap_eq (x : AddCircle (1 : ℚ)) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D),
      Module.finrank K D = addOrderOf x ^ 2 ∧
        invMap K (brauerGroupEquivBr K (.ofMul (TauCeti.BrauerGroup.mk (CSA.of K D)))) = x := by
  obtain ⟨y, rfl⟩ := ((brauerGroupEquivBr K).trans (invMap K)).surjective x
  obtain ⟨D, _, _, _, _, hD⟩ := BrauerGroup.exists_eq_mk_centralDivisionRing K y.toMul
  have hinv : invMap K (brauerGroupEquivBr K (.ofMul (TauCeti.BrauerGroup.mk (CSA.of K D)))) =
      (brauerGroupEquivBr K).trans (invMap K) y := by
    rw [← hD, ofMul_toMul, AddEquiv.trans_apply]
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, ?_, hinv⟩
  rw [← hinv, ← _root_.CSA.index_eq_addOrderOf_invMap]
  exact (Algebra.deg_sq K D).symm.trans
    (congrArg (· ^ 2) (Algebra.index_eq_deg_of_divisionRing D).symm)

end AddCircle
