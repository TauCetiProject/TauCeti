/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Neuromanifold.Reparametrization
public import TauCeti.Geometry.Neuromanifold.Scalar

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Examples.Geometry.Neuromanifold.Transport

/-!
# Examples: fibres, classes and reparametrizations of two real scalar models

Two real scalar models `ℝ → (ℝ → ℝ)` show how realized functions, fibres and parameter
equivalence behave: the linear model `w ↦ (x ↦ w x)` and the squared model `w ↦ (x ↦ w² x)`.
Their fibres and classes are computed from the lemmas `fiber_mul_mul` and `parameterSetoid_mul_iff`
on general scalar models.

* Fibres. The fibre of the linear model over `x ↦ 2x` is `{2}` (`fiber_mul_two`). Comparing
  functions only on the sample `{0}` would put every parameter in that fibre
  (`fiber_mul_precomp_zero_two`). The fibre of the squared model over `x ↦ 4x` is `{-2, 2}`
  (`fiber_sq_mul_four`). Its fibre over `x ↦ -x` is empty (`fiber_sq_mul_neg`), because the
  squared model does not realize that function (`neg_notMem_realizedFunctions_sq_mul`).
* Classes and factorization. Parameters of the squared model are equivalent exactly when they
  agree up to sign (`parameterSetoid_sq_mul_iff`), so the classes are the pairs `{w, -w}`
  (`setOf_parameterSetoid_sq_mul`). The absolute value factors uniquely through the
  parametrization (`existsUnique_comp_parametrization_sq_mul_eq_abs`), while the identity does not
  factor through it (`not_exists_comp_parametrization_sq_mul_eq_id`).
* Reparametrization. The squared model is the linear model reparametrized by `u ↦ u²`. It
  realizes exactly the functions `x ↦ t x` with `t ≥ 0` (`realizedFunctions_sq_mul_eq_image`), a
  proper subset of those of the linear model (`realizedFunctions_mul_comp_sq_ssubset`), since
  `u ↦ u²` is not surjective. Its fibre over `x ↦ 4x` is the preimage under `u ↦ u²` of the fibre
  `{4}` of the linear model (`fiber_mul_comp_sq_four`).
* Restriction. Restricting the linear model to the parameters `[0, ∞)` gives the same functions
  `x ↦ t x` with `t ≥ 0` as the reparametrization
  (`realizedFunctions_domRestrict_mul_Ici_eq_comp_sq`). Restricting the squared model to
  `[0, ∞)` keeps all of its functions (`realizedFunctions_domRestrict_sq_mul_Ici`) and makes its
  realization map injective (`domRestrict_sq_mul_Ici_injective`), so the restricted fibres are
  trivial.
-/

public section

namespace TauCeti.Neuromanifold

/-! ### Fibres -/

/-- The fibre of the real scalar linear model `w ↦ (x ↦ w x)` over `x ↦ 2x` is `{2}`. -/
theorem fiber_mul_two :
    fiber (fun w x : ℝ => w * x) (fun x => 2 * x) = {2} := by
  rw [fiber_mul_mul (fun w : ℝ => w), Set.preimage_id']

/-- Comparing the functions of the real scalar linear model only on the sample `{0}` makes every
parameter realize the restriction of `x ↦ 2x`: the fibre is all of `ℝ`, not `{2}`. -/
theorem fiber_mul_precomp_zero_two :
    fiber (fun w : ℝ => (fun x : ℝ => w * x) ∘ ((↑) : ({0} : Set ℝ) → ℝ))
      ((fun x : ℝ => 2 * x) ∘ (↑)) = Set.univ :=
  Set.eq_univ_of_forall fun w => (mem_fiber _ _ w).2 <|
    (parameterSetoid_iff _ w 2).1 <| Setoid.eq_top_iff.1 parameterSetoid_precomp_zero_eq_top w 2

/-- The real numbers with square `4` are `-2` and `2`. -/
private theorem preimage_sq_four : (fun u : ℝ => u ^ 2) ⁻¹' {4} = {-2, 2} := by
  ext u
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    show (4 : ℝ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg, or_comm]

/-- The fibre of the real model `w ↦ (x ↦ w² x)` over `x ↦ 4x` is `{-2, 2}`. -/
theorem fiber_sq_mul_four :
    fiber (fun w x : ℝ => w ^ 2 * x) (fun x => 4 * x) = {-2, 2} := by
  rw [fiber_mul_mul, preimage_sq_four]

/-- The real model `w ↦ (x ↦ w² x)` does not realize `x ↦ -x`: its value at `1` would be a
square equal to `-1`. -/
theorem neg_notMem_realizedFunctions_sq_mul :
    (fun x : ℝ => -x) ∉ realizedFunctions (fun w x : ℝ => w ^ 2 * x) := by
  rw [mem_realizedFunctions]
  rintro ⟨w, hw⟩
  have h := congrFun hw 1
  simp only [mul_one] at h
  nlinarith [sq_nonneg w]

/-- The fibre of the real model `w ↦ (x ↦ w² x)` over the unrealized function `x ↦ -x` is
empty. -/
theorem fiber_sq_mul_neg :
    fiber (fun w x : ℝ => w ^ 2 * x) (fun x => -x) = ∅ :=
  (fiber_eq_empty_iff _ _).2 neg_notMem_realizedFunctions_sq_mul

/-! ### Classes and factorization -/

/-- Two parameters of the real model `w ↦ (x ↦ w² x)` are equivalent exactly when they agree up to
sign. -/
theorem parameterSetoid_sq_mul_iff (w v : ℝ) :
    parameterSetoid (fun w x : ℝ => w ^ 2 * x) w v ↔ w = v ∨ w = -v := by
  rw [parameterSetoid_mul_iff, sq_eq_sq_iff_eq_or_eq_neg]

/-- The parameter classes of the real model `w ↦ (x ↦ w² x)` are the pairs `{w, -w}`. -/
theorem setOf_parameterSetoid_sq_mul (w : ℝ) :
    {v | parameterSetoid (fun w x : ℝ => w ^ 2 * x) v w} = {w, -w} := by
  ext v
  rw [Set.mem_ofPred_eq, parameterSetoid_sq_mul_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The absolute value of the parameter factors uniquely through the parametrization of the real
model `w ↦ (x ↦ w² x)`: it is constant on the classes `{w, -w}`. -/
theorem existsUnique_comp_parametrization_sq_mul_eq_abs :
    ∃! k : realizedFunctions (fun w x : ℝ => w ^ 2 * x) → ℝ,
      k ∘ parametrization (fun w x : ℝ => w ^ 2 * x) = fun w => |w| :=
  (existsUnique_factor_iff _ _).2 fun w v h =>
    abs_eq_abs.2 ((parameterSetoid_sq_mul_iff w v).1 ((parameterSetoid_iff _ w v).2 h))

/-- The identity of `ℝ` does not factor through the parametrization of the real model
`w ↦ (x ↦ w² x)`: it separates `1` and `-1`, which realize the same function. -/
theorem not_exists_comp_parametrization_sq_mul_eq_id :
    ¬∃ k : realizedFunctions (fun w x : ℝ => w ^ 2 * x) → ℝ,
      k ∘ parametrization (fun w x : ℝ => w ^ 2 * x) = id := by
  rintro ⟨k, hk⟩
  have h : parametrization (fun w x : ℝ => w ^ 2 * x) 1 =
      parametrization (fun w x : ℝ => w ^ 2 * x) (-1) :=
    (parametrization_eq_iff _ _ _).2 <| (parameterSetoid_iff _ _ _).1 <|
      (parameterSetoid_sq_mul_iff 1 (-1)).2 (Or.inr (by norm_num))
  have h₁ := congrFun hk 1
  have h₂ := congrFun hk (-1)
  rw [Function.comp_apply, id_eq] at h₁ h₂
  rw [h, h₂] at h₁
  norm_num at h₁

/-! ### Reparametrization and restriction -/

/-- The real model `w ↦ (x ↦ w² x)` is the scalar linear model reparametrized by `u ↦ u²`. -/
private theorem mul_comp_sq :
    ((fun w x : ℝ => w * x) ∘ fun u : ℝ => u ^ 2) = fun u x : ℝ => u ^ 2 * x := (rfl)

/-- The real model `w ↦ (x ↦ w² x)` realizes exactly the functions `x ↦ t x` with `t ≥ 0`. -/
theorem realizedFunctions_sq_mul_eq_image :
    realizedFunctions (fun w x : ℝ => w ^ 2 * x) = (fun t x : ℝ => t * x) '' Set.Ici 0 := by
  ext g
  rw [mem_realizedFunctions]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w ^ 2, sq_nonneg w, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨√t, by simp only [Real.sq_sqrt ht]⟩

/-- Reparametrizing the real scalar linear model by `u ↦ u²`, which is not surjective, loses
functions: `x ↦ -x` is realized before the reparametrization but not after it. -/
theorem realizedFunctions_mul_comp_sq_ssubset :
    realizedFunctions ((fun w x : ℝ => w * x) ∘ fun u : ℝ => u ^ 2) ⊂
      realizedFunctions (fun w x : ℝ => w * x) := by
  refine (realizedFunctions_comp_subset _ _).ssubset_of_not_subset fun h => ?_
  rw [mul_comp_sq] at h
  exact neg_notMem_realizedFunctions_sq_mul
    (h ((mem_realizedFunctions _ _).2 ⟨-1, funext fun x => neg_one_mul x⟩))

/-- The fibre over `x ↦ 4x` of the real scalar linear model reparametrized by `u ↦ u²` is the
preimage under `u ↦ u²` of the fibre `{4}` of the linear model, the set `{-2, 2}`. -/
theorem fiber_mul_comp_sq_four :
    fiber ((fun w x : ℝ => w * x) ∘ fun u : ℝ => u ^ 2) (fun x => 4 * x) = {-2, 2} := by
  rw [fiber_comp, fiber_mul_mul (fun w : ℝ => w), Set.preimage_id', preimage_sq_four]

/-- Restricting the real scalar linear model to the parameters `[0, ∞)` realizes the same
functions as reparametrizing it by `u ↦ u²`: the functions `x ↦ t x` with `t ≥ 0`. -/
theorem realizedFunctions_domRestrict_mul_Ici_eq_comp_sq :
    realizedFunctions ((Set.Ici (0 : ℝ)).domRestrict fun w x : ℝ => w * x) =
      realizedFunctions ((fun w x : ℝ => w * x) ∘ fun u : ℝ => u ^ 2) := by
  rw [realizedFunctions_domRestrict, mul_comp_sq, realizedFunctions_sq_mul_eq_image]

/-- Restricting the real model `w ↦ (x ↦ w² x)` to the parameters `[0, ∞)` keeps all of its
realized functions: the fibre through `w` contains `|w|`. -/
theorem realizedFunctions_domRestrict_sq_mul_Ici :
    realizedFunctions ((Set.Ici (0 : ℝ)).domRestrict fun w x : ℝ => w ^ 2 * x) =
      realizedFunctions (fun w x : ℝ => w ^ 2 * x) := by
  rw [Set.domRestrict_eq, realizedFunctions_comp_eq_iff]
  intro w
  exact ⟨⟨|w|, abs_nonneg w⟩, by simp⟩

/-- The real model `w ↦ (x ↦ w² x)` restricted to the parameters `[0, ∞)` is injective: its
fibres are trivial. -/
theorem domRestrict_sq_mul_Ici_injective :
    Function.Injective ((Set.Ici (0 : ℝ)).domRestrict fun w x : ℝ => w ^ 2 * x) := by
  intro w v h
  have h' := congrFun h 1
  simp only [Set.domRestrict_apply, mul_one] at h'
  exact Subtype.ext ((sq_eq_sq₀ w.property v.property).1 h')

end TauCeti.Neuromanifold
