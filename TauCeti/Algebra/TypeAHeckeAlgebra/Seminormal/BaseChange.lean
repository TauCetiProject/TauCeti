/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split

/-!
# Coefficient change of seminormal blocks and Young projectors

Extending a coefficient field preserves the tableau matrices of the seminormal representation.
The split decomposition consequently commutes with coefficient change, with the partition and
tableau labels fixed. In particular, both primitive path idempotents and central Young
idempotents map to the corresponding idempotents over the larger field.

These identities allow Young summands defined over the reals to be compared with their complex
counterparts, including at parameter one, without identifying different coefficient algebras
by definitional equality.

## References

* P. N. Hoefsmit, *Representations of Hecke algebras of finite groups with BN-pairs of classical
  type*, PhD thesis, University of British Columbia (1974), for the seminormal coefficients.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3, for the tableau idempotents.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {K L : Type*} [Field K] [Field L]

variable [Algebra K L] {q : Kˣ} {q' : Lˣ} (h : algebraMap K L q = q')

/-- Extending coefficients applies the coefficient embedding to every entry of a seminormal
matrix, in the same standard-tableau basis. -/
theorem toMatrixAlgEquiv'_seminormalRep_map (μ : YoungDiagram)
    (hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    (hμ' : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q' : L) ^ 2) d ≠ 0)
    (x : TypeAHeckeAlgebra K q μ.card) :
    LinearMap.toMatrixAlgEquiv' (seminormalRep q' μ hμ' (map μ.card h x)) =
      (LinearMap.toMatrixAlgEquiv' (seminormalRep q μ hμ x)).map (algebraMap K L) := by
  classical
  have hi : algebraMap K L (↑q⁻¹ : K) = (↑q'⁻¹ : L) := by
    simpa only [Units.val_inv_eq_inv_val, map_inv₀] using congrArg Inv.inv h
  have heq :
      ((LinearMap.toMatrixAlgEquiv'.toAlgHom.comp (seminormalRep q' μ hμ')).restrictScalars K).comp
          (map μ.card h) =
        ((Algebra.ofId K L).mapMatrix).comp
          (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp (seminormalRep q μ hμ)) := by
    apply hom_ext
    intro i
    apply Matrix.ext
    intro U V
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, map_T,
      AlgEquiv.toAlgHom_apply, LinearMap.toMatrixAlgEquiv'_apply,
      AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.ofId_apply]
    simp only [seminormalRep_T_apply, map_mul, map_add, map_pow, h, hi,
      map_seminormalDiag]
    simp only [Pi.single_apply]
    split_ifs <;> simp [h]
  exact DFunLike.congr_fun heq x

variable {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
  (hn' : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q' : L) ^ 2) d ≠ 0)

/-- The split decomposition commutes with extension of the coefficient field, retaining
the same shape and tableau labels in every matrix block. -/
theorem seminormalPiEquiv_map (x : TypeAHeckeAlgebra K q n) (μ : n.Partition) :
    seminormalPiEquiv hn' (map n h x) μ =
      (seminormalPiEquiv hn x μ).map (algebraMap K L) := by
  rw [seminormalPiEquiv_apply, seminormalPiEquiv_apply, ← map_cast]
  exact toMatrixAlgEquiv'_seminormalRep_map h _ _ _ _

/-- Coefficient extension preserves each primitive Young path idempotent, with its tableau
label unchanged. -/
@[simp]
theorem map_seminormalPathIdempotent
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    map n h (seminormalPathIdempotent hn t) = seminormalPathIdempotent hn' t := by
  classical
  apply (seminormalPiEquiv hn').injective
  funext μ
  rw [seminormalPiEquiv_map h hn hn']
  simp only [seminormalPiEquiv_seminormalPathIdempotent]
  apply Matrix.ext
  intro U V
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp only [map_zero, map_one]

/-- Coefficient extension preserves each central Young idempotent, with its partition
label unchanged. -/
@[simp]
theorem map_seminormalCentralIdempotent (μ : n.Partition) :
    map n h (seminormalCentralIdempotent hn μ) = seminormalCentralIdempotent hn' μ := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent,
    ← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent]
  simp only [map_sum, map_seminormalPathIdempotent h hn hn']

end TauCeti.TypeAHeckeAlgebra
