/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Adjacent divided differences on multivariate polynomials

`TauCeti.simpleReflectionDividedDifference` is the type-A operator obtained by transporting
`SymmetricAlgebra.dividedDifference` along `SymmetricAlgebra.equivMvPolynomial` for the
coordinate basis. The denominator is regular by `TauCeti.isRegular_X_sub_X`.

`TauCeti.X_sub_X_mul_simpleReflectionDividedDifference` gives the denominator multiplication
identity, and `TauCeti.simpleReflectionDividedDifference_eq_iff` characterizes the exact
quotient. The rules `TauCeti.simpleReflectionDividedDifference_C` and
`TauCeti.simpleReflectionDividedDifference_X` evaluate the operator on constants and variables.
`TauCeti.simpleReflectionDividedDifference_sq_zero` states that it squares to zero over any
commutative coefficient ring.
-/

public section

namespace TauCeti

open MvPolynomial _root_.SymmetricAlgebra

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The type-A divided difference `(f - sᵢ f) / (X i.castSucc - X i.succ)`,
where `sᵢ` transposes the variables at `i.castSucc` and `i.succ`. The quotient is exact. -/
noncomputable def simpleReflectionDividedDifference (i : Fin (n + 1)) :
    Module.End k (MvPolynomial (Fin (n + 2)) k) :=
  let a := i.castSucc
  let b := i.succ
  let B := Pi.basisFun k (Fin (n + 2))
  have hab : a ≠ b := ne_of_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl)
  let σ := (LinearEquiv.funCongrLeft k k (Equiv.swap a b)).toLinearMap
  have hσ : ∀ m, m - σ m ∈ k ∙ (B a - B b) := by
    intro m
    refine Submodule.mem_span_singleton.2 ⟨m a - m b, ?_⟩
    ext j
    by_cases hja : j = a
    · subst j
      simp [σ, B, Pi.basisFun_apply, hab]
    by_cases hjb : j = b
    · subst j
      simp [σ, B, Pi.basisFun_apply, hab.symm]
    · simp [σ, B, Pi.basisFun_apply, hja, hjb,
        Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hℓ : IsLeftRegular (SymmetricAlgebra.ι k _ (B a - B b)) := by
    let e := equivMvPolynomial B
    have hreg : IsLeftRegular (X a - X b : MvPolynomial _ k) :=
      (isRegular_X_sub_X hab).left
    intro p q hpq
    apply e.injective
    apply hreg
    simpa only [e, map_mul, map_sub, LinearMap.map_sub, equivMvPolynomial_ι_apply]
      using congrArg e hpq
  (SymmetricAlgebra.equivMvPolynomial B).toLinearEquiv.conjAlgEquiv k
    (SymmetricAlgebra.dividedDifference σ (B a - B b) hσ hℓ)

/-- Multiplying the adjacent divided difference by its denominator gives the difference
between the input and the polynomial with the adjacent variables exchanged. -/
@[simp]
theorem X_sub_X_mul_simpleReflectionDividedDifference (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 2)) k) :
    (X i.castSucc - X i.succ) * simpleReflectionDividedDifference i p =
      p - rename (Equiv.swap i.castSucc i.succ) p := by
  let B := Pi.basisFun k (Fin (n + 2))
  let s := Equiv.swap i.castSucc i.succ
  let σ := (LinearEquiv.funCongrLeft k k s).toLinearMap
  let e := equivMvPolynomial B
  have hB (j : Fin (n + 2)) : σ (B j) = B (s j) := by
    ext l
    simp [σ, B, Pi.basisFun_apply, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Pi.single_apply, s, Equiv.swap_apply_eq_iff]
  have hrename : e.toAlgHom.comp ((map k σ).comp e.symm.toAlgHom) = rename s := by
    exact MvPolynomial.algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e, equivMvPolynomial_symm_X,
        map_apply_ι, hB, equivMvPolynomial_ι_apply, rename_X]
  have hp : e (map k σ (e.symm p)) = rename s p := AlgHom.congr_fun hrename p
  rw [simpleReflectionDividedDifference]
  simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AlgEquiv.coe_toLinearEquiv, AlgEquiv.coe_symm_toLinearEquiv]
  have hden : e (ι k _ (B i.castSucc - B i.succ)) = X i.castSucc - X i.succ := by
    simp only [e, map_sub, equivMvPolynomial_ι_apply]
  rw [← hden, ← map_mul]
  calc
    _ = e (e.symm p - map k σ (e.symm p)) :=
      congrArg e (ι_mul_dividedDifference (e.symm p))
    _ = _ := by rw [map_sub, e.apply_symm_apply, hp]

/-- The adjacent divided difference is the unique polynomial satisfying the denominator
multiplication identity. -/
theorem simpleReflectionDividedDifference_eq_iff (i : Fin (n + 1))
    {p q : MvPolynomial (Fin (n + 2)) k} :
    simpleReflectionDividedDifference i p = q ↔
      (X i.castSucc - X i.succ) * q = p - rename (Equiv.swap i.castSucc i.succ) p := by
  have h := X_sub_X_mul_simpleReflectionDividedDifference i p
  refine ⟨fun hq ↦ hq ▸ h, fun hq ↦ ?_⟩
  have hreg : IsLeftRegular (X i.castSucc - X i.succ : MvPolynomial _ k) :=
    (isRegular_X_sub_X (ne_of_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl))).left
  exact hreg (h.trans hq.symm)

/-- The adjacent divided difference vanishes on coefficient constants. -/
@[simp]
theorem simpleReflectionDividedDifference_C (i : Fin (n + 1)) (c : k) :
    simpleReflectionDividedDifference i (C c) = 0 := by
  rw [simpleReflectionDividedDifference_eq_iff]
  simp

/-- On a variable, the adjacent divided difference gives `1` at the first swapped index,
`-1` at the second, and `0` elsewhere. -/
@[simp]
theorem simpleReflectionDividedDifference_X (i : Fin (n + 1)) (j : Fin (n + 2)) :
    simpleReflectionDividedDifference i (X j : MvPolynomial _ k) =
      if j = i.castSucc then 1 else if j = i.succ then -1 else 0 := by
  rw [simpleReflectionDividedDifference_eq_iff]
  by_cases ha : j = i.castSucc
  · subst j
    simp
  by_cases hb : j = i.succ
  · subst j
    simp [ha, neg_sub]
  · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- The type-A polynomial divided difference for an adjacent transposition squares to zero. -/
theorem simpleReflectionDividedDifference_sq_zero (i : Fin (n + 1)) :
    (simpleReflectionDividedDifference (k := k) i) ^ 2 = 0 := by
  have hinv : Function.Involutive
      (LinearEquiv.funCongrLeft k k (Equiv.swap i.castSucc i.succ)) := by
    intro m
    ext j
    exact congrArg m (Equiv.swap_apply_self i.castSucc i.succ j)
  rw [simpleReflectionDividedDifference, ← map_pow, ← map_zero
    ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k _)).toLinearEquiv.conjAlgEquiv k)]
  exact congrArg _ (SymmetricAlgebra.dividedDifference_sq_zero hinv)

end TauCeti
