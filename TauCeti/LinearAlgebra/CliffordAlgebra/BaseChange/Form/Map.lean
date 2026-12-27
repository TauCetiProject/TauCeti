/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Equiv
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star

/-!
# The functor `A ↦ C(q_A)` on commutative algebras

Let `q` be a quadratic form on `R^n`, and for a commutative `R`-algebra `A` let
`q_A = QuadraticForm.baseChangeForm q A` be the form on `A^n` with the same coefficients. A morphism
`φ : A → B` of commutative `R`-algebras induces a morphism of `R`-algebras `C(q_A) → C(q_B)`,
`CliffordAlgebra.baseChangeFormMap q φ`, which is `φ` on the scalars and applies `φ` to the
coordinates of the vectors. Under the isomorphisms `CliffordAlgebra.baseChangeFormEquiv` it is
`φ ⊗ C(q)`. It commutes with the grade involution, with reversion and with Clifford conjugation, and
preserves the even part (`CliffordAlgebra.baseChangeFormMap_mem_even`). Nothing is assumed of `2`.

Unlike `CliffordAlgebra.baseChangeHom`, which is the case `A = R` up to the identification of the
equal forms `q_R` and `q`, it needs no algebra structure of `B` over `A` and no comparison of
`(q_A)_B` with `q_B`. This is the form in which the functors of points `A ↦ GSpin(q_A)` and
`A ↦ GPin(q_A)` use it.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for Clifford algebras of quadratic spaces
  over a ring and their base change.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

open QuadraticForm (baseChangeForm)

variable {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] (q : QuadraticForm R (n → R))
  {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)

/-- **The morphism `C(q_A) → C(q_B)` induced by `φ : A → B`**: it is `φ` on scalars and applies `φ`
to the coordinates of vectors. -/
noncomputable def baseChangeFormMap :
    CliffordAlgebra (baseChangeForm q A) →ₐ[R] CliffordAlgebra (baseChangeForm q B) :=
  (((baseChangeFormEquiv q B).toAlgHom.restrictScalars R).comp
    (Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)))).comp
      ((baseChangeFormEquiv q A).symm.toAlgHom.restrictScalars R)

variable {q}

/-- `baseChangeFormMap` is `φ ⊗ C(q)` under the isomorphisms `A ⊗[R] C(q) ≃ C(q_A)`. -/
theorem baseChangeFormMap_apply (x : CliffordAlgebra (baseChangeForm q A)) :
    baseChangeFormMap q φ x =
      baseChangeFormEquiv q B (Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q))
        ((baseChangeFormEquiv q A).symm x)) := by
  simp [baseChangeFormMap]

/-- `baseChangeFormMap` sends `a • x_A` to `φ(a) • x_B`. -/
theorem baseChangeFormMap_smul_baseChangeHom (a : A) (x : CliffordAlgebra q) :
    baseChangeFormMap q φ (a • baseChangeHom q A x) = φ a • baseChangeHom q B x := by
  rw [baseChangeFormMap_apply, map_smul, baseChangeFormEquiv_symm_baseChangeHom,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, baseChangeFormEquiv_tmul]

/-- `baseChangeFormMap` sends the image of `x ∈ C(q)` to the image of `x`. -/
@[simp]
theorem baseChangeFormMap_baseChangeHom (x : CliffordAlgebra q) :
    baseChangeFormMap q φ (baseChangeHom q A x) = baseChangeHom q B x := by
  simpa using baseChangeFormMap_smul_baseChangeHom φ 1 x

/-- `baseChangeFormMap` is `φ` on scalars. -/
@[simp]
theorem baseChangeFormMap_algebraMap (a : A) :
    baseChangeFormMap q φ (algebraMap A _ a) = algebraMap B _ (φ a) := by
  simpa [Algebra.algebraMap_eq_smul_one] using baseChangeFormMap_smul_baseChangeHom φ a 1

/-- `baseChangeFormMap` is semilinear along `φ`. -/
@[simp]
theorem baseChangeFormMap_smul (a : A) (x : CliffordAlgebra (baseChangeForm q A)) :
    baseChangeFormMap q φ (a • x) = φ a • baseChangeFormMap q φ x := by
  rw [Algebra.smul_def, map_mul, baseChangeFormMap_algebraMap, Algebra.smul_def]

/-- `baseChangeFormMap` applies `φ` to the coordinates of vectors. -/
@[simp]
theorem baseChangeFormMap_ι (m : n → A) :
    baseChangeFormMap q φ (ι (baseChangeForm q A) m) = ι (baseChangeForm q B) (φ ∘ m) := by
  rw [ι_eq_sum_smul_baseChangeHom, ι_eq_sum_smul_baseChangeHom, map_sum]
  simp only [baseChangeFormMap_smul_baseChangeHom, Function.comp_apply]

/-- To prove a property of `C(q_A)`, it is enough to prove it for the elements `a • x_A` with
`x ∈ C(q)` and for sums. -/
theorem baseChangeForm_induction {motive : CliffordAlgebra (baseChangeForm q A) → Prop}
    (smul : ∀ (a : A) (x : CliffordAlgebra q), motive (a • baseChangeHom q A x))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (x : CliffordAlgebra (baseChangeForm q A)) : motive x := by
  obtain ⟨y, rfl⟩ := (baseChangeFormEquiv q A).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul a x => simpa only [baseChangeFormEquiv_tmul] using smul a x
  | add x y hx hy => simpa only [map_add] using add _ _ hx hy

/-- `baseChangeFormMap` preserves the parity-`i` part. -/
theorem baseChangeFormMap_mem_evenOdd {i : ZMod 2} {x : CliffordAlgebra (baseChangeForm q A)}
    (hx : x ∈ evenOdd (baseChangeForm q A) i) :
    baseChangeFormMap q φ x ∈ evenOdd (baseChangeForm q B) i := by
  induction x, hx using evenOdd_induction with
  | range_ι_pow v hv =>
    obtain rfl | rfl := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) i
    · rw [ZMod.val_zero, pow_zero, Submodule.mem_one] at hv
      obtain ⟨a, rfl⟩ := hv
      rw [baseChangeFormMap_algebraMap]
      exact SetLike.algebraMap_mem_graded _ _
    · rw [ZMod.val_one, pow_one] at hv
      obtain ⟨m, rfl⟩ := hv
      rw [baseChangeFormMap_ι]
      exact ι_mem_evenOdd_one _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul, baseChangeFormMap_ι, baseChangeFormMap_ι]
    simpa only [zero_add] using SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero _ _ _) hx

/-- `baseChangeFormMap` preserves the even part. -/
theorem baseChangeFormMap_mem_even {x : CliffordAlgebra (baseChangeForm q A)}
    (hx : x ∈ even (baseChangeForm q A)) :
    baseChangeFormMap q φ x ∈ even (baseChangeForm q B) := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hx ⊢
  exact baseChangeFormMap_mem_evenOdd φ hx

/-- `baseChangeFormMap` commutes with the grade involution. -/
@[simp]
theorem baseChangeFormMap_involute (x : CliffordAlgebra (baseChangeForm q A)) :
    baseChangeFormMap q φ (involute x) = involute (baseChangeFormMap q φ x) := by
  induction x using baseChangeForm_induction with
  | smul a x =>
    rw [map_smul involute, ← baseChangeHom_involute, baseChangeFormMap_smul_baseChangeHom,
      baseChangeFormMap_smul_baseChangeHom, map_smul involute, baseChangeHom_involute]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `baseChangeFormMap` commutes with reversion. -/
@[simp]
theorem baseChangeFormMap_reverse (x : CliffordAlgebra (baseChangeForm q A)) :
    baseChangeFormMap q φ (reverse x) = reverse (baseChangeFormMap q φ x) := by
  induction x using baseChangeForm_induction with
  | smul a x =>
    rw [map_smul reverse, ← baseChangeHom_reverse, baseChangeFormMap_smul_baseChangeHom,
      baseChangeFormMap_smul_baseChangeHom, map_smul reverse, baseChangeHom_reverse]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `baseChangeFormMap` commutes with Clifford conjugation. -/
@[simp]
theorem baseChangeFormMap_star (x : CliffordAlgebra (baseChangeForm q A)) :
    baseChangeFormMap q φ (star x) = star (baseChangeFormMap q φ x) := by
  rw [star_def, star_def, baseChangeFormMap_reverse, baseChangeFormMap_involute]

/-- **Functoriality**: the identity of `A` induces the identity of `C(q_A)`. -/
@[simp]
theorem baseChangeFormMap_id : baseChangeFormMap q (AlgHom.id R A) = AlgHom.id R _ := by
  ext x
  induction x using baseChangeForm_induction with
  | smul a x => rw [baseChangeFormMap_smul_baseChangeHom, AlgHom.id_apply, AlgHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Functoriality**: `C(q_A) → C(q_B) → C(q_C)` is induced by the composite `A → B → C`. -/
@[simp]
theorem baseChangeFormMap_baseChangeFormMap {C : Type*} [CommRing C] [Algebra R C]
    (ψ : B →ₐ[R] C) (x : CliffordAlgebra (baseChangeForm q A)) :
    baseChangeFormMap q ψ (baseChangeFormMap q φ x) = baseChangeFormMap q (ψ.comp φ) x := by
  induction x using baseChangeForm_induction with
  | smul a x => simp only [baseChangeFormMap_smul_baseChangeHom, AlgHom.comp_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end CliffordAlgebra
