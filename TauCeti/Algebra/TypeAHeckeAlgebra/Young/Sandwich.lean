/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Nonvanishing
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.DoubleCoset
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.BaseChange
import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Distinguished
import TauCeti.GroupTheory.Perm.Parabolic.Intersection
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# The equal-shape row-column sandwich

For a Young diagram `μ`, let `x` be the row symmetrizer in row-reading order and `y` the
column antisymmetrizer in column-reading order. Write `d` for the permutation carrying
column reading to row reading. Every product `x h y` is a scalar multiple of `x T_d y`.
Its scalar is its PBW coordinate at `d`, since that coordinate of `x T_d y` is one.

This integral rank-one calculation is the sandwich input to the Specht submodule theorem.
It holds over arbitrary commutative rings, even when the two Hecke roots coincide. The
argument first works over the Laurent polynomial domain over the integers, where a
row-column collision forces zero, and then specializes the PBW identities. No quantum
integer or difference of eigenvalues is inverted in the resulting identity.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau StandardYoungTableau BraidGroup

variable {R : Type*} [CommRing R] {q : Rˣ} (μ : YoungDiagram)

private theorem distinguished_sandwich_eq_zero [IsDomain R]
    (hq : (q : R) + ↑q⁻¹ ≠ 0) {d : Equiv.Perm (Fin μ.card)}
    (hr : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) d⁻¹)
    (hc : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) d)
    (hd : d ≠ relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) :
    parabolicEigenSum (permCoxeterSystem μ.card)
        (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
        (q : R) * Tw q (permCoxeterSystem μ.card) d *
      parabolicEigenSum (permCoxeterSystem μ.card)
        (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R)) = 0 := by
  let cs := permCoxeterSystem μ.card
  -- Every other distinguished double coset has a row-column collision.
  have hn : ¬Function.Injective (fun k =>
      (rowIndex (rowSuperstandard μ).toTableau k,
        colIndex (colSuperstandard μ).toTableau (d⁻¹ k))) := by
    intro hinj
    have hrow : levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau) =
        youngParabolicSet (shapePartition μ) := by
      ext i
      simp only [mem_levelParabolicSet, mem_youngParabolicSet_iff, rowIndex_rowSuperstandard,
        Fin.val_inj]
    have he := (injective_rowIndex_colIndex_iff_eq_relabelPerm
      (by simpa only [hrow] using hr)
      (by simpa only [inv_inv] using hc)).mp hinj
    exact hd (by simpa only [inv_inv, relabelPerm_inv] using congrArg Inv.inv he)
  obtain ⟨i, hi, j, hj, hij⟩ :=
    exists_mul_transposition_eq_transposition_mul_of_isMinimalCosetRep_of_not_injective
      monotone_rowIndex_rowSuperstandard monotone_colIndex_colSuperstandard hr
      (by simpa only [inv_inv] using hc) hn
  have hcomm : T q i * Tw q cs d = Tw q cs d * T q j := by
    rw [T_mul_Tw_of_not_isLeftDescent cs
      (by simpa only [cs.isRightDescent_inv_iff] using cs.isMinimalCosetRep_iff.mp hr i hi),
      Tw_mul_T_of_not_isRightDescent cs (cs.isMinimalCosetRep_iff.mp hc j hj)]
    congr 1
    simpa only [mul_inv_rev, inv_inv, cs, permCoxeterSystem_simple, transposition_eq_swap,
      Equiv.swap_inv] using congrArg Inv.inv hij
  let x := parabolicEigenSum (q := q) cs
      (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) (q : R)
  let y := parabolicEigenSum (q := q) cs
    (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))
  have he : (q : R) • (x * Tw q cs d * y) = -(↑q⁻¹ : R) • (x * Tw q cs d * y) := by
    calc
      _ = (x * T q i) * Tw q cs d * y := by
        rw [parabolicEigenSum_mul_T cs _ (by simp [sub_mul]) hi, smul_mul_assoc,
          smul_mul_assoc]
      _ = x * (Tw q cs d * T q j) * y := by rw [mul_assoc x, hcomm]
      _ = _ := by
        rw [mul_assoc, mul_assoc, T_mul_parabolicEigenSum cs _ (by simp [sub_mul]) hj,
          mul_smul_comm, mul_smul_comm, ← mul_assoc]
  have hz : ((q : R) + ↑q⁻¹) • (x * Tw q cs d * y) = 0 := by
    rw [add_smul, he, neg_smul, neg_add_cancel]
  exact (smul_eq_zero.mp hz).resolve_left hq

private theorem exists_sandwich_Tw_eq_smul_of_domain [IsDomain R]
    (hq : (q : R) + ↑q⁻¹ ≠ 0) (w : Equiv.Perm (Fin μ.card)) :
    ∃ r : R,
      parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
          (q : R) * Tw q (permCoxeterSystem μ.card) w *
        parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R)) =
      r • (parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
          (q : R) * Tw q (permCoxeterSystem μ.card)
            (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) *
        parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))) := by
  obtain ⟨d, hr, hc, k, l, he⟩ := exists_parabolicEigenSum_mul_Tw_mul_eq_smul
    (q := q) (a := (q : R)) (b := -(↑q⁻¹ : R))
    (permCoxeterSystem μ.card) (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
    (levelParabolicSet (colIndex (colSuperstandard μ).toTableau))
    (by simp [sub_mul]) (by simp [sub_mul]) w
  by_cases hd : d = relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau
  · exact ⟨_, hd ▸ he⟩
  · refine ⟨0, ?_⟩
    rw [he, distinguished_sandwich_eq_zero μ hq hr hc hd, smul_zero, zero_smul]

private theorem exists_sandwich_Tw_eq_smul (w : Equiv.Perm (Fin μ.card)) :
    ∃ r : R,
      parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
          (q : R) * Tw q (permCoxeterSystem μ.card) w *
        parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R)) =
      r • (parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
          (q : R) * Tw q (permCoxeterSystem μ.card)
            (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) *
        parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))) := by
  -- Specialize an identity over the universal integral coefficient ring, rather than
  -- cancel the eigenvalue difference in the target ring.
  let U := LaurentPolynomial ℤ
  let v := LaurentPolynomial.genericUnit ℤ
  have hv : (v : U) + ↑v⁻¹ ≠ 0 := by
    intro h
    have he := congrArg (laurentEval (R := ℤ) (1 : ℤˣ)) h
    rw [map_add, LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv,
      laurentEval_T, laurentEval_T] at he
    norm_num at he
  obtain ⟨r, hr⟩ := exists_sandwich_Tw_eq_smul_of_domain (q := v) μ hv w
  let f : U →+* R := (laurentEval (R := ℤ) q).toRingHom
  let : Algebra U R := f.toAlgebra
  have hvq : algebraMap U R v = (q : R) := laurentEval_genericUnit q
  have hvi : algebraMap U R ↑v⁻¹ = (↑q⁻¹ : R) := by
    rw [LaurentPolynomial.genericUnit_inv, RingHom.algebraMap_toAlgebra]
    exact (laurentEval_T (R := ℤ) q (-1)).trans (by simp)
  refine ⟨f r, ?_⟩
  have he := congrArg (map μ.card hvq) hr
  simp only [map_mul, map_Tw, map_parabolicEigenSum, map_smul] at he
  rw [hvq, map_neg, hvi] at he
  rw [← algebraMap_smul R r] at he
  exact he

private theorem exists_row_column_sandwich_eq_smul (h : TypeAHeckeAlgebra R q μ.card) :
    ∃ r : R,
      parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
          (q : R) * h *
        parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R)) =
      r • (parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau))
          (q : R) * Tw q (permCoxeterSystem μ.card)
            (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) *
        parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))) := by
  classical
  let x := parabolicEigenSum (q := q) (permCoxeterSystem μ.card)
    (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) (q : R)
  let y := parabolicEigenSum (q := q) (permCoxeterSystem μ.card)
    (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))
  let z := x * Tw q (permCoxeterSystem μ.card)
    (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) * y
  have hm (w : Equiv.Perm (Fin μ.card)) :
      x * Tw q (permCoxeterSystem μ.card) w * y ∈ Submodule.span R {z} := by
    obtain ⟨r, hr⟩ := exists_sandwich_Tw_eq_smul (q := q) μ w
    exact Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩
  have hh : x * h * y ∈ Submodule.span R {z} := by
    rw [← (basisTw q (permCoxeterSystem μ.card)).sum_repr h]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, coe_basisTw]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hm w)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hh
  exact ⟨r, hr.symm⟩

variable {μ}

/-- An equal-shape row-column sandwich is its distinguished PBW coordinate times the
reading-tableau sandwich. This integral formula includes repeated-root parameters. -/
theorem row_column_sandwich_eq_smul (h : TypeAHeckeAlgebra R q μ.card) :
    parabolicEigenSum (permCoxeterSystem μ.card)
        (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) (q : R) * h *
      parabolicEigenSum (permCoxeterSystem μ.card)
        (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R)) =
      (basisTw q (permCoxeterSystem μ.card)).repr
        (parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) (q : R) * h *
          parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R)))
        (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) •
        (parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) (q : R) *
          Tw q (permCoxeterSystem μ.card)
            (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) *
          parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))) := by
  obtain ⟨r, hr⟩ := exists_row_column_sandwich_eq_smul (q := q) μ h
  have hc := basisTw_repr_row_column_sandwich (q := q)
    (rowSuperstandard μ) (colSuperstandard μ) (q : R) (-(↑q⁻¹ : R))
  have hr' := congrArg (fun z => (basisTw q (permCoxeterSystem μ.card)).repr z
    (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau)) hr
  rw [map_smul, Finsupp.smul_apply, hc, smul_eq_mul, mul_one] at hr'
  rw [hr']
  exact hr

/-- The image of the equal-shape row-column sandwich operator is exactly the free line
spanned by its reading-tableau sandwich. Its generator has distinguished PBW coordinate one. -/
theorem range_row_column_sandwich :
    LinearMap.range
      ((LinearMap.mulRight R
        (parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R)))).comp
        (LinearMap.mulLeft R
          (parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) (q : R)))) =
      Submodule.span R
        {parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (rowIndex (rowSuperstandard μ).toTableau)) (q : R) *
          Tw q (permCoxeterSystem μ.card)
            (relabelPerm (colSuperstandard μ).toTableau (rowSuperstandard μ).toTableau) *
          parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))} := by
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, (row_column_sandwich_eq_smul h).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact ⟨_, rfl⟩

end TauCeti.TypeAHeckeAlgebra
