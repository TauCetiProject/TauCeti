/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.ModelTheory.Order
import TauCeti.ModelTheory.Saturation.Order
import TauCeti.ModelTheory.Saturation.Ultraproduct
import TauCeti.ModelTheory.Ultrapower

/-!
# Regression examples: saturation of ultrapowers of orders

Examples illustrating Keisler's theorem on ultrapowers. A principal ultrafilter on `ℕ` is
countably complete, and the ultrapower of `(ℕ, ≤)` along it collapses: it is isomorphic to
`(ℕ, ≤)` by the diagonal embedding. Along a nonprincipal ultrafilter on `ℕ`, the ultrapower of
`(ℚ, ≤)` is `ℵ₁`-saturated, and the class of the sequence `(n)ₙ` realizes the type
`{n < x : n ∈ ℕ}` over the diagonal copy of `ℕ`.

Since `(ℕ, ≤)` is not `ℵ₀`-saturated, neither is its principal ultrapower: Keisler's hypothesis
that the ultrafilter is countably incomplete cannot be dropped.
-/

open Cardinal FirstOrder FirstOrder.Language Filter

-- A principal ultrafilter on `ℕ` is countably complete, and the ultrapower of `(ℕ, ≤)` along it
-- is isomorphic to `(ℕ, ≤)` by the diagonal embedding.
example (j : ℕ) :
    letI := orderStructure ℕ
    CountableInterFilter ((pure j : Ultrafilter ℕ) : Filter ℕ) ∧
      Nonempty (ℕ ≃[Language.order] ((pure j : Ultrafilter ℕ) : Filter ℕ).Product fun _ => ℕ) := by
  let := orderStructure ℕ
  refine ⟨?_, ⟨Ultraproduct.diagonalEquivPure _ ℕ j⟩⟩
  rw [Ultrafilter.coe_pure, ← principal_singleton]
  infer_instance

-- The ultrapower of `(ℕ, ≤)` along a principal ultrafilter is not `ℵ₀`-saturated.
example (j : ℕ) :
    letI := orderStructure ℕ
    ¬ Language.order.IsSaturated (ℵ₀ : Cardinal.{0})
      (((pure j : Ultrafilter ℕ) : Filter ℕ).Product fun _ => ℕ) := by
  let := orderStructure ℕ
  exact fun h => not_isSaturated_aleph0_nat (h.of_equiv (Ultraproduct.diagonalEquivPure _ ℕ j).symm)

-- Along a nonprincipal ultrafilter on `ℕ`, the ultrapower of `(ℚ, ≤)` is `ℵ₁`-saturated.
example (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    letI := orderStructure ℚ
    Language.order.IsSaturated (aleph.{0} 1) ((U : Filter ℕ).Product fun _ => ℚ) :=
  letI := orderStructure ℚ
  Ultraproduct.isSaturated_aleph_one_product_of_le_cofinite U hU fun _ => ℚ

-- Along a nonprincipal ultrafilter on `ℕ`, the class of the sequence `(n)ₙ` in the ultrapower of
-- `(ℚ, ≤)` lies above the diagonal image of every natural number.
example (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (n : ℕ) :
    letI := orderStructure ℚ
    Formula.Realize ((Term.var (Sum.inl 0)).lt (Term.var (Sum.inl 1)) :
        Language.order.Formula (Fin 2))
      ![Ultraproduct.diagonal Language.order U ℚ n,
        ((fun m : ℕ => (m : ℚ)) : (U : Filter ℕ).Product fun _ => ℚ)] := by
  let := orderStructure ℚ
  let x : Fin 2 → ℕ → ℚ := ![fun _ => (n : ℚ), fun m => (m : ℚ)]
  have h := Ultraproduct.realize_formula_cast (u := U) (M := fun _ : ℕ => ℚ)
    ((Term.var (Sum.inl 0)).lt (Term.var (Sum.inl 1)) : Language.order.Formula (Fin 2)) x
  have hv : (fun i => ((x i : ℕ → ℚ) : (U : Filter ℕ).Product fun _ => ℚ)) =
      ![Ultraproduct.diagonal Language.order U ℚ n,
        ((fun m : ℕ => (m : ℚ)) : (U : Filter ℕ).Product fun _ => ℚ)] := by
    funext i
    match i with
    | 0 => exact (Ultraproduct.diagonal_apply (L := Language.order) (U := U) (n : ℚ)).symm
    | 1 => rfl
  rw [hv] at h
  have hn : ∀ᶠ m in (U : Filter ℕ), n < m := hU (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop n)
  refine h.2 (hn.mono fun m hm => ?_)
  -- `Formula.Realize` is `BoundedFormula.Realize` with the empty tuple of bound variables.
  simp only [x, Formula.Realize, Term.realize_lt, Term.realize_var, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact_mod_cast hm
