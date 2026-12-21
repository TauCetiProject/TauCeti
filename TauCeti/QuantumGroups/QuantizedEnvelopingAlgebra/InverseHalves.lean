/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading

/-!
# The halves of `U` over the half algebra of the inverse braiding

Let `U = QuantizedEnvelopingAlgebra D q` with `q ≠ 0`, and let `χ` be the bicharacter of `D`. The
half algebras of `χ` and `χ⁻¹` are identified by `θᵢ ↦ θᵢ` (`halfEquivInv`), so the half algebra
`f'` of `χ⁻¹` also maps to the two halves of `U`, by `θᵢ ↦ Eᵢ` and `θᵢ ↦ Fᵢ`. The skew derivatives
`Lᵢ`, `Rᵢ` of `f'` differ from those of the half algebra of `χ`. In terms of them the commutators
with the generators are, for `cᵢ = (qᵢ - qᵢ⁻¹)⁻¹`,

`Eᵢ x⁻ - x⁻ Eᵢ = cᵢ (Rᵢ(x)⁻ Kᵢ - Kᵢ⁻¹ Lᵢ(x)⁻)`,
`x⁺ Fᵢ - Fᵢ x⁺ = cᵢ (Kᵢ Lᵢ(x)⁺ - Rᵢ(x)⁺ Kᵢ⁻¹)`.

These are the forms that match the adjunctions for Lusztig's form of `χ⁻¹` with norms `cᵢ`, as used
for the quantum Casimir and the quasi-`R`-matrix.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalfInv`,
  `TauCeti.QuantizedEnvelopingAlgebra.negativeHalfInv`: the maps `x ↦ x⁺` and `x ↦ x⁻` on the half
  algebra of `χ⁻¹`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.e_mul_negativeHalfInv`,
  `TauCeti.QuantizedEnvelopingAlgebra.positiveHalfInv_mul_f`: the commutators with `Eᵢ` and `Fᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} (hq : q ≠ 0)

local notation "H'" => Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)

/-- The map `θᵢ ↦ Eᵢ` to `U` from the half algebra of the inverse braiding. -/
noncomputable def positiveHalfInv : H' →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  (positiveHalf D q).comp (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq)).symm

/-- The map `θᵢ ↦ Fᵢ` to `U` from the half algebra of the inverse braiding. -/
noncomputable def negativeHalfInv : H' →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  (negativeHalf D q).comp (halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq)).symm

variable {D}

theorem positiveHalfInv_apply (x : H') :
    positiveHalfInv D hq x = positiveHalf D q ((halfEquivInv (cartanBraiding_symm D q)
      (cartanBraiding_symm D q⁻¹) (cartanBraiding_inv_mul_cancel D hq)).symm x) := (rfl)

theorem negativeHalfInv_apply (x : H') :
    negativeHalfInv D hq x = negativeHalf D q ((halfEquivInv (cartanBraiding_symm D q)
      (cartanBraiding_symm D q⁻¹) (cartanBraiding_inv_mul_cancel D hq)).symm x) := (rfl)

@[simp]
theorem positiveHalfInv_halfMk (x : FreeAlgebra K ι) :
    positiveHalfInv D hq (halfMk _ (cartanBraiding_symm D q⁻¹) x) =
      FreeAlgebra.lift K (e D q) x := by
  simp [positiveHalfInv_apply]

@[simp]
theorem negativeHalfInv_halfMk (x : FreeAlgebra K ι) :
    negativeHalfInv D hq (halfMk _ (cartanBraiding_symm D q⁻¹) x) =
      FreeAlgebra.lift K (f D q) x := by
  simp [negativeHalfInv_apply]

@[simp]
theorem positiveHalfInv_generator (i : ι) :
    positiveHalfInv D hq (halfGenerator _ (cartanBraiding_symm D q⁻¹) i) = e D q i := by
  simp [positiveHalfInv_apply]

@[simp]
theorem negativeHalfInv_generator (i : ι) :
    negativeHalfInv D hq (halfGenerator _ (cartanBraiding_symm D q⁻¹) i) = f D q i := by
  simp [negativeHalfInv_apply]

/-- `x⁺` has degree `ν` if `x` has multidegree `ν`. -/
theorem positiveHalfInv_mem_gradedPiece {ν : ι →₀ ℕ} {x : H'}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q⁻¹) ν) :
    positiveHalfInv D hq x ∈
      gradedPiece D q (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) :=
  positiveHalf_mem_gradedPiece (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx)

/-- `x⁻` has degree `-ν` if `x` has multidegree `ν`. -/
theorem negativeHalfInv_mem_gradedPiece {ν : ι →₀ ℕ} {x : H'}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q⁻¹) ν) :
    negativeHalfInv D hq x ∈
      gradedPiece D q (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) :=
  negativeHalf_mem_gradedPiece (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx)

omit [DecidableEq ι] in
private theorem cartanBraiding_inv_eq (i j : ι) :
    cartanBraiding D q⁻¹ i j = q ^ (-D.pairing (D.root j) (D.simpleTorus i)) := by
  rw [cartanBraiding_symm, cartanBraiding_apply, D.pairing_root_simpleTorus, inv_pow, inv_zpow,
    ← zpow_neg, ← zpow_natCast q, ← zpow_mul, mul_neg]

/-- `Eᵢ x⁻ = x⁻ Eᵢ + (qᵢ - qᵢ⁻¹)⁻¹ (Rᵢ(x)⁻ Kᵢ - Kᵢ⁻¹ Lᵢ(x)⁻)`, with the skew derivatives of the
inverse braiding. -/
theorem e_mul_negativeHalfInv (i : ι) (x : H') :
    e D q i * negativeHalfInv D hq x = negativeHalfInv D hq x * e D q i +
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (negativeHalfInv D hq (halfRemoveRight _ (cartanBraiding_symm D q⁻¹) i x) * simpleK D q i -
          simpleKInv D q i *
            negativeHalfInv D hq (halfRemove _ (cartanBraiding_symm D q⁻¹) i x)) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  have := lift_mul_sub_mul_lift (χ := cartanBraiding D q⁻¹) (e := f D q) (k := i)
    (κ := simpleK D q i) (κ' := simpleKInv D q i) (f := e D q i)
    (c := -(q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹)
    (fun j => by rw [simpleK_def, k_mul_f, cartanBraiding_inv_eq])
    (fun j => by rw [simpleKInv_def, f_mul_k, cartanBraiding_inv_eq, map_neg])
    (fun j => by
      split_ifs with hij
      · subst hij
        rw [neg_smul, ← neg_eq_iff_eq_neg, neg_sub, e_mul_f_sub_f_mul_e_self]
      · rw [← neg_eq_zero, neg_sub, e_mul_f_sub_f_mul_e_of_ne _ _ hij]) x
  simp only [halfRemove_halfMk, halfRemoveRight_halfMk, negativeHalfInv_halfMk]
  rw [neg_smul, sub_eq_iff_eq_add] at this
  rw [this]
  abel

/-- `x⁺ Fᵢ = Fᵢ x⁺ + (qᵢ - qᵢ⁻¹)⁻¹ (Kᵢ Lᵢ(x)⁺ - Rᵢ(x)⁺ Kᵢ⁻¹)`, with the skew derivatives of the
inverse braiding. -/
theorem positiveHalfInv_mul_f (i : ι) (x : H') :
    positiveHalfInv D hq x * f D q i = f D q i * positiveHalfInv D hq x +
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (simpleK D q i * positiveHalfInv D hq (halfRemove _ (cartanBraiding_symm D q⁻¹) i x) -
          positiveHalfInv D hq (halfRemoveRight _ (cartanBraiding_symm D q⁻¹) i x) *
            simpleKInv D q i) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  have := lift_mul_sub_mul_lift (χ := cartanBraiding D q⁻¹) (e := e D q) (k := i)
    (κ := simpleKInv D q i) (κ' := simpleK D q i) (f := f D q i)
    (c := -(q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹)
    (fun j => by rw [simpleKInv_def, k_mul_e, cartanBraiding_inv_eq, map_neg])
    (fun j => by rw [simpleK_def, e_mul_k, cartanBraiding_inv_eq])
    (fun j => by
      split_ifs with hij
      · subst hij
        rw [e_mul_f_sub_f_mul_e_self, neg_smul, ← smul_neg, neg_sub]
      · rw [e_mul_f_sub_f_mul_e_of_ne _ _ (Ne.symm hij)]) x
  simp only [halfRemove_halfMk, halfRemoveRight_halfMk, positiveHalfInv_halfMk]
  rw [neg_smul, sub_eq_iff_eq_add] at this
  rw [this, ← smul_neg, neg_sub, add_comm]

end TauCeti.QuantizedEnvelopingAlgebra
