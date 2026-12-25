/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import TauCeti.Algebra.TrivSqZeroExt.Dual.Basic
import TauCeti.LinearAlgebra.PerfectPairing.Prod

/-!
# Perfectness of the trace pairing on a trivial extension

Under restriction to the two summands the adjoint of the product pairing sends
`(a, f)` to `(f, eval a)`. Thus the pairing is perfect exactly when the algebra
is reflexive over the base. This distinguishes perfectness from the nondegeneracy
already guaranteed by projectivity.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061](https://arxiv.org/abs/1612.00061),
  §3, for the finite-dimensional case.
-/

public section

open scoped TauCeti.DualBimodule
open Module Function

namespace TrivSqZeroExt

variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]

/-- The associative pairing defined by the canonical trace. -/
def dualPairing : LinearMap.BilinForm k (TrivSqZeroExt A (Dual k A)) :=
  (LinearMap.mul k _).compr₂ (dualTrace k A)

/-- Express the canonical pairing in the form used for Frobenius functionals. -/
theorem dualPairing_def :
    dualPairing k A = (LinearMap.mul k _).compr₂ (dualTrace k A) := (rfl)

variable {k A}

theorem dualPairing_apply (x y : TrivSqZeroExt A (Dual k A)) :
    dualPairing k A x y = dualTrace k A (x * y) := (rfl)

/-- Associativity of the product pairing. -/
theorem dualPairing_mul_assoc (x y z : TrivSqZeroExt A (Dual k A)) :
    dualPairing k A (x * y) z = dualPairing k A x (y * z) := by
  rw [dualPairing_apply, dualPairing_apply, mul_assoc]

/-- Exchanging the summands identifies the trace pairing with the standard dual pairing. -/
theorem dualPairing_eq_dualProd (x y : TrivSqZeroExt A (Dual k A)) :
    dualPairing k A x y = LinearMap.dualProd k A (x.snd, x.fst) (y.snd, y.fst) := by
  simp only [dualPairing_apply, dualTrace_mul, LinearMap.dualProd_apply_apply, add_comm]

/-- The trace pairing on a trivial extension is symmetric. -/
theorem isSymm_dualPairing : (dualPairing k A).IsSymm := by
  constructor
  intro x y
  rw [dualPairing_eq_dualProd, dualPairing_eq_dualProd]
  exact (LinearMap.isSymm_dualProd k A).eq _ _

@[simp]
theorem flip_dualPairing : LinearMap.flip (dualPairing k A) = dualPairing k A :=
  LinearMap.BilinForm.isSymm_iff_flip.mp isSymm_dualPairing

/-- The trace pairing is nondegenerate exactly when the dual detects zero. -/
theorem nondegenerate_dualPairing_iff :
    (dualPairing k A).Nondegenerate ↔ LinearMap.ker (Dual.eval k A) = ⊥ := by
  rw [← isFrobeniusFunctional_dualTrace_iff, LinearMap.isFrobeniusFunctional_iff]
  simp only [LinearMap.BilinForm.Nondegenerate, LinearMap.Nondegenerate,
    LinearMap.SeparatingLeft, LinearMap.SeparatingRight, dualPairing_apply]

@[simp]
theorem dualPairing_inl_right (x : TrivSqZeroExt A (Dual k A)) (a : A) :
    dualPairing k A x (inl a) = x.snd a := by
  rw [dualPairing_apply, dualTrace_mul_inl]

@[simp]
theorem dualPairing_inr_right (x : TrivSqZeroExt A (Dual k A)) (f : Dual k A) :
    dualPairing k A x (inr f) = f x.fst := by
  rw [dualPairing_apply, dualTrace_mul_inr]

@[simp]
theorem dualPairing_inl_left (a : A) (x : TrivSqZeroExt A (Dual k A)) :
    dualPairing k A (inl a) x = x.snd a := by
  rw [dualPairing_apply, dualTrace_inl_mul]

@[simp]
theorem dualPairing_inr_left (f : Dual k A) (x : TrivSqZeroExt A (Dual k A)) :
    dualPairing k A (inr f) x = f x.fst := by
  rw [dualPairing_apply, dualTrace_inr_mul]

/-- Restricting a represented functional to the two summands recovers the dual
coordinate and the image of the algebra coordinate in the double dual. -/
theorem dualPairing_eq_iff (x : TrivSqZeroExt A (Dual k A))
    (φ : Dual k (TrivSqZeroExt A (Dual k A))) :
    dualPairing k A x = φ ↔ (∀ a, x.snd a = φ (inl a)) ∧ (∀ f, f x.fst = φ (inr f)) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hl, hr⟩
    exact TrivSqZeroExt.linearMap_ext (fun a => (dualPairing_inl_right x a).trans (hl a))
      (fun f => (dualPairing_inr_right x f).trans (hr f))

/-- The two summands as explicit linear coordinates. -/
private def dualCoordinates (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] :
    TrivSqZeroExt A (Dual k A) ≃ₗ[k] A × Dual k A where
  toFun x := (x.fst, x.snd)
  invFun y := inl y.1 + inr y.2
  left_inv := inl_fst_add_inr_snd_eq
  right_inv y := by simp
  map_add' x y := by simp
  map_smul' c x := by simp

private theorem dualCoordinates_apply (x : TrivSqZeroExt A (Dual k A)) :
    dualCoordinates k A x = (x.fst, x.snd) := (rfl)

/-- In these coordinates the adjoint exchanges the summands and applies evaluation
to the algebra coordinate. -/
private theorem dualPairing_eq_comp :
    ⇑(dualPairing k A) =
      (dualCoordinates k A).dualMap.toEquiv ∘
      (dualProdDualEquivDual k A (Dual k A)).toEquiv ∘
      Prod.map id (Dual.eval k A) ∘ (Equiv.prodComm A (Dual k A)) ∘
      (dualCoordinates k A).toEquiv := by
  funext x
  refine LinearMap.ext fun y => ?_
  rw [dualPairing_apply, dualTrace_mul]
  have h := LinearMap.compl₁₂_fst_add_compl₁₂_snd_eq_dualProdDualEquivDual_comp_prodMap
    (LinearMap.id : Dual k A →ₗ[k] A →ₗ[k] k) (Dual.eval k A)
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, LinearEquiv.dualMap_apply,
    dualCoordinates_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun h (x.snd, x.fst)) (y.fst, y.snd)

/-- Injectivity of the adjoint detects injectivity of evaluation. -/
theorem injective_dualPairing_iff :
    Injective (dualPairing k A) ↔ Injective (Dual.eval k A) := by
  rw [dualPairing_eq_comp, Equiv.comp_injective, Equiv.comp_injective,
    ← Function.comp_assoc, Equiv.injective_comp, Equiv.injective_comp,
    Prod.map_injective, and_iff_right injective_id]

/-- The adjoint is onto precisely when every element of the double dual is evaluation. -/
theorem surjective_dualPairing_iff :
    Surjective (dualPairing k A) ↔ Surjective (Dual.eval k A) := by
  rw [dualPairing_eq_comp, Equiv.comp_surjective, Equiv.comp_surjective,
    ← Function.comp_assoc, Equiv.surjective_comp, Equiv.surjective_comp,
    Prod.map_surjective, and_iff_right surjective_id]

/-- The canonical trace pairing is perfect precisely over a reflexive algebra. -/
theorem isPerfPair_dualPairing_iff :
    (dualPairing k A).IsPerfPair ↔ IsReflexive k A := by
  have hb : Bijective (dualPairing k A) ↔ Bijective (Dual.eval k A) :=
    and_congr injective_dualPairing_iff surjective_dualPairing_iff
  constructor
  · intro h
    exact ⟨hb.mp (LinearMap.IsPerfPair.bijective_left _)⟩
  · intro h
    have he := hb.mpr (bijective_dual_eval k A)
    exact ⟨he, by rwa [flip_dualPairing]⟩

instance [IsReflexive k A] : (dualPairing k A).IsPerfPair :=
  isPerfPair_dualPairing_iff.mpr inferInstance

variable [IsReflexive k A]

/-- Restricting to the algebra summand gives the dual coordinate of the inverse. -/
@[simp]
theorem snd_dualPairing_toPerfPair_symm_apply (φ : Dual k (TrivSqZeroExt A (Dual k A))) (a : A) :
    ((dualPairing k A).toPerfPair.symm φ).snd a = φ (inl a) :=
  ((dualPairing_eq_iff ..).mp ((dualPairing k A).apply_symm_toPerfPair_self φ)).1 a

/-- The algebra coordinate of the inverse represents the restriction to the dual summand. -/
@[simp]
theorem apply_fst_dualPairing_toPerfPair_symm (φ : Dual k (TrivSqZeroExt A (Dual k A)))
    (f : Dual k A) :
    f ((dualPairing k A).toPerfPair.symm φ).fst = φ (inr f) :=
  ((dualPairing_eq_iff ..).mp ((dualPairing k A).apply_symm_toPerfPair_self φ)).2 f

/-- The two restrictions give an explicit inverse to the equivalence with the dual. -/
theorem dualPairing_toPerfPair_symm_apply (φ : Dual k (TrivSqZeroExt A (Dual k A))) :
    (dualPairing k A).toPerfPair.symm φ =
      inl ((evalEquiv k A).symm (φ.comp ((inrHom A (Dual k A)).restrictScalars k))) +
      inr (φ.comp (inlAlgHom k A (Dual k A)).toLinearMap) := by
  apply TrivSqZeroExt.ext
  · rw [fst_add, fst_inl, fst_inr, add_zero, LinearEquiv.eq_symm_apply, evalEquiv_apply]
    exact LinearMap.ext fun f => apply_fst_dualPairing_toPerfPair_symm φ f
  · simp only [snd_add, snd_inl, snd_inr, zero_add]
    exact LinearMap.ext fun a => snd_dualPairing_toPerfPair_symm_apply φ a

end TrivSqZeroExt
