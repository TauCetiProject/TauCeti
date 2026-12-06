/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Product

/-!
# Multi-place Schur matrices and representations of products of general linear groups

For a finite family of places `v : ι`, row counts `N' v, N v : ℕ`, Young diagrams `μ v`, and
matrices `z v : Matrix (Fin (N' v)) (Fin (N v)) R` over a commutative ring `R`, the **product
Schur matrix** `TauCeti.DualWeylModule.prodSchurMatrix μ z` is the Kronecker product over `v : ι`
of the one-place Schur matrices `schurMatrix (μ v) (z v)`: its `(T, U)`-entry is
`∏ v, schurMatrix (μ v) (z v) (T v) (U v)`.

Twisting by `∏ v, det (g v) ^ (e v)` for `e : ι → ℤ` gives the group homomorphism
`TauCeti.DualWeylModule.prodSchurRep μ e` from `∀ v, GL (Fin (N v)) R` to
`GL (∀ v, BoundedSSYT (N v) (μ v)) R`, whose trace is `TauCeti.DualWeylModule.prodSchurChar N μ e`
(`TauCeti.DualWeylModule.trace_prodSchurRep`).

## Main declarations

* `TauCeti.DualWeylModule.prodSchurMatrix` and `TauCeti.DualWeylModule.prodSchurMatrix_apply`:
  the multi-place Schur matrix with entries `∏ v, schurMatrix (μ v) (z v) (T v) (U v)`.
* `TauCeti.DualWeylModule.prodSchurMatrix_map`: base change along a ring homomorphism.
* `TauCeti.DualWeylModule.prodSchurMatrix_one`: the identity family maps to `1`.
* `TauCeti.DualWeylModule.prodSchurMatrix_mul`: multiplicativity in the matrix family.
* `TauCeti.DualWeylModule.prodSchurMatrix_smul`: multihomogeneity under per-place scalar scaling.
* `TauCeti.DualWeylModule.prodSchurMatrix_diagonal`: action of diagonal matrix families.
* `TauCeti.DualWeylModule.continuous_prodSchurMatrix`: continuity over a topological ring.
* `TauCeti.DualWeylModule.prodSchurMatrixHom` and `TauCeti.DualWeylModule.prodSchurMatrixHom_apply`:
  multiplicative homomorphism on square matrix families.
* `TauCeti.DualWeylModule.prodSchurRep` and `TauCeti.DualWeylModule.coe_prodSchurRep_apply`:
  the determinant-twisted representation of `∀ v, GL (Fin (N v)) R`.
* `TauCeti.DualWeylModule.trace_prodSchurRep`: the trace of `prodSchurRep μ e g` equals
  `prodSchurChar N μ e g`.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
* K. Akin, D. A. Buchsbaum, J. Weyman, *Schur functors and Schur complexes*,
  Adv. Math. **44** (1982), 207–278.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC),
`grh/src/Lib/GLn/SchurModule/SchurMatrix.lean` (`New.schur_apply_eq_prod`, `New.schur_map`,
`New.schur_one`, `New.schur_mul_left`, `New.schur_smul`, `New.schur_diagonal`,
`New.continuous_schur`, `New.weylRep`).
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The **multi-place Schur matrix**: the Kronecker product over `v : ι` of the one-place Schur
matrices `schurMatrix (μ v) (z v)`. -/
noncomputable def prodSchurMatrix {N' N : ι → ℕ} (μ : ι → YoungDiagram)
    (z : ∀ v, Matrix (Fin (N' v)) (Fin (N v)) R) :
    Matrix (∀ v, BoundedSSYT (N' v) (μ v)) (∀ v, BoundedSSYT (N v) (μ v)) R :=
  Matrix.of fun T U => ∏ v, schurMatrix (μ v) (z v) (T v) (U v)

/-- Entrywise formula for `prodSchurMatrix`. -/
@[simp]
theorem prodSchurMatrix_apply {N' N : ι → ℕ} (μ : ι → YoungDiagram)
    (z : ∀ v, Matrix (Fin (N' v)) (Fin (N v)) R)
    (T : ∀ v, BoundedSSYT (N' v) (μ v)) (U : ∀ v, BoundedSSYT (N v) (μ v)) :
    prodSchurMatrix μ z T U = ∏ v, schurMatrix (μ v) (z v) (T v) (U v) :=
  (rfl)

/-- **Base change.** Applying a ring homomorphism entrywise commutes with `prodSchurMatrix`. -/
theorem prodSchurMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) {N' N : ι → ℕ}
    (μ : ι → YoungDiagram) (z : ∀ v, Matrix (Fin (N' v)) (Fin (N v)) R) :
    (prodSchurMatrix μ z).map φ = prodSchurMatrix μ (fun v => (z v).map φ) := by
  ext T U
  simp [map_prod, schurMatrix_map]

/-- The multi-place Schur matrix of the identity family is the identity matrix. -/
@[simp]
theorem prodSchurMatrix_one {N : ι → ℕ} (μ : ι → YoungDiagram)
    [DecidableEq (∀ v, BoundedSSYT (N v) (μ v))] :
    prodSchurMatrix μ (fun v => (1 : Matrix (Fin (N v)) (Fin (N v)) R)) = 1 := by
  classical
  ext T U
  simp only [prodSchurMatrix_apply, schurMatrix_one, Matrix.one_apply]
  by_cases h : T = U
  · subst h; simp
  · simp only [ite_eq_right_iff.mpr fun h' => absurd h' h]
    obtain ⟨v, hv⟩ : ∃ v, T v ≠ U v := by
      by_contra hall
      exact h (funext fun v => not_ne_iff.mp fun hne => hall ⟨v, hne⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right_iff.mpr fun h' => absurd h' hv)

/-- **Multiplicativity.** The multi-place Schur matrix of a factorwise product `g v * z v` is the
matrix product of the multi-place Schur matrices. -/
theorem prodSchurMatrix_mul [DecidableEq ι] {N'' N' N : ι → ℕ} (μ : ι → YoungDiagram)
    (g : ∀ v, Matrix (Fin (N'' v)) (Fin (N' v)) R)
    (z : ∀ v, Matrix (Fin (N' v)) (Fin (N v)) R) :
    prodSchurMatrix μ (fun v => g v * z v) = prodSchurMatrix μ g * prodSchurMatrix μ z := by
  ext T U
  simp only [prodSchurMatrix_apply, schurMatrix_mul, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

/-- **Multihomogeneity.** Scaling place `v` by `t v` multiplies `prodSchurMatrix` by
`∏ v, t v ^ (μ v).card`. -/
@[simp]
theorem prodSchurMatrix_smul {N' N : ι → ℕ} (μ : ι → YoungDiagram) (t : ι → R)
    (z : ∀ v, Matrix (Fin (N' v)) (Fin (N v)) R) :
    prodSchurMatrix μ (fun v => t v • z v) =
      (∏ v, t v ^ (μ v).card) • prodSchurMatrix μ z := by
  ext T U
  simp [Finset.prod_mul_distrib]

/-- **Diagonal matrices act diagonally.** The multi-place Schur matrix of a diagonal family is
diagonal with entries `∏ v, ∏ a, x v a ^ BoundedSSYT.weight (U v) a`. -/
theorem prodSchurMatrix_diagonal {N : ι → ℕ} (μ : ι → YoungDiagram)
    [DecidableEq (∀ v, BoundedSSYT (N v) (μ v))] (x : ∀ v, Fin (N v) → R) :
    prodSchurMatrix μ (fun v => diagonal (x v)) =
      diagonal fun U => ∏ v, ∏ a, x v a ^ BoundedSSYT.weight (U v) a := by
  classical
  ext T U
  simp only [prodSchurMatrix_apply, schurMatrix_diagonal, diagonal_apply]
  by_cases h : T = U
  · subst h; simp
  · simp only [ite_eq_right_iff.mpr fun h' => absurd h' h]
    obtain ⟨v, hv⟩ : ∃ v, T v ≠ U v := by
      by_contra hall
      exact h (funext fun v => not_ne_iff.mp fun hne => hall ⟨v, hne⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right_iff.mpr fun h' => absurd h' hv)

/-- Over a topological commutative ring, `prodSchurMatrix μ` is continuous. -/
theorem continuous_prodSchurMatrix [TopologicalSpace R] [IsTopologicalSemiring R] {N' N : ι → ℕ}
    (μ : ι → YoungDiagram) :
    Continuous fun z : ∀ v, Matrix (Fin (N' v)) (Fin (N v)) R => prodSchurMatrix μ z := by
  refine continuous_matrix fun T U => ?_
  have h (v : ι) : Continuous fun z : ∀ v, Matrix (Fin (N' v)) (Fin (N v)) R =>
      schurMatrix (μ v) (z v) (T v) (U v) :=
    ((continuous_apply (U v)).comp ((continuous_apply (T v)).comp
      ((continuous_schurMatrix (R := R) (μ v)).comp (continuous_apply v))))
  simp_rw [prodSchurMatrix_apply]
  fun_prop

/-- The multiplicative homomorphism `prodSchurMatrixHom` on families of square matrices. -/
noncomputable def prodSchurMatrixHom [DecidableEq ι] {N : ι → ℕ} (μ : ι → YoungDiagram)
    [DecidableEq (∀ v, BoundedSSYT (N v) (μ v))] :
    (∀ v, Matrix (Fin (N v)) (Fin (N v)) R) →*
      Matrix (∀ v, BoundedSSYT (N v) (μ v)) (∀ v, BoundedSSYT (N v) (μ v)) R where
  toFun := prodSchurMatrix μ
  map_one' := prodSchurMatrix_one μ
  map_mul' := prodSchurMatrix_mul μ

/-- Evaluation of `prodSchurMatrixHom`. -/
@[simp]
theorem prodSchurMatrixHom_apply [DecidableEq ι] {N : ι → ℕ} (μ : ι → YoungDiagram)
    [DecidableEq (∀ v, BoundedSSYT (N v) (μ v))]
    (g : ∀ v, Matrix (Fin (N v)) (Fin (N v)) R) :
    prodSchurMatrixHom μ g = prodSchurMatrix μ g :=
  (rfl)

/-- The **multi-place representation of weight `(μ, e)`** of `∀ v, GL (Fin (N v)) R`:
`g ↦ (∏ v, det (g v) ^ e v) • prodSchurMatrix μ g`. -/
noncomputable def prodSchurRep [DecidableEq ι] {N : ι → ℕ} (μ : ι → YoungDiagram) (e : ι → ℤ)
    [DecidableEq (∀ v, BoundedSSYT (N v) (μ v))] :
    (∀ v, GL (Fin (N v)) R) →* GL (∀ v, BoundedSSYT (N v) (μ v)) R :=
  MonoidHom.toHomUnits
    { toFun g :=
        (∏ v, ((GeneralLinearGroup.det (g v) ^ e v : Rˣ) : R)) •
          prodSchurMatrix μ (fun v => (g v : Matrix _ _ R))
      map_one' := by simp
      map_mul' g h := by
        simp only [Pi.mul_apply, map_mul, mul_zpow, Units.val_mul, Finset.prod_mul_distrib,
          prodSchurMatrix_mul, smul_mul_smul_comm] }

/-- Matrix coercion of `prodSchurRep`. -/
@[simp]
theorem coe_prodSchurRep_apply [DecidableEq ι] {N : ι → ℕ} (μ : ι → YoungDiagram) (e : ι → ℤ)
    [DecidableEq (∀ v, BoundedSSYT (N v) (μ v))] (g : ∀ v, GL (Fin (N v)) R) :
    (prodSchurRep μ e g :
        Matrix (∀ v, BoundedSSYT (N v) (μ v)) (∀ v, BoundedSSYT (N v) (μ v)) R) =
      (∏ v, ((GeneralLinearGroup.det (g v) ^ e v : Rˣ) : R)) •
        prodSchurMatrix μ (fun v => (g v : Matrix _ _ R)) :=
  (rfl)

/-- **Trace of the product representation.** The trace of `prodSchurRep μ e g` equals the
factorwise product character `prodSchurChar N μ e g`. -/
theorem trace_prodSchurRep [DecidableEq ι] {N : ι → ℕ} (μ : ι → YoungDiagram) (e : ι → ℤ)
    [DecidableEq (∀ v, BoundedSSYT (N v) (μ v))] [∀ v, DecidableEq (BoundedSSYT (N v) (μ v))]
    (g : ∀ v, GL (Fin (N v)) R) :
    trace (prodSchurRep μ e g :
        Matrix (∀ v, BoundedSSYT (N v) (μ v)) (∀ v, BoundedSSYT (N v) (μ v)) R) =
      prodSchurChar N μ e g := by
  rw [coe_prodSchurRep_apply, prodSchurChar_def, trace_smul]
  simp only [trace, diag_apply, prodSchurMatrix_apply, coe_schurRep_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

end TauCeti.DualWeylModule
