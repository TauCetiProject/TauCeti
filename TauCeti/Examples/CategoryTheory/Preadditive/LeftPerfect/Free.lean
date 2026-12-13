/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.LeftPerfect.Free
public import TauCeti.CategoryTheory.Preadditive.ModCat.Semiperfect

/-!
# Tests: perfectness of linear `A_∞` and of the arrow category `0 ⟶ 1`

* Linear `A_∞`, the `k`-linearization `Free k ℕ` of the order `0 ⟶ 1 ⟶ 2 ⟶ ⋯`, is semilocal and
  right perfect but not left perfect, and the Bass module of its arrows `i ⟶ i + 1` is a nonzero
  module `B` with `J · B = B`.
* The `k`-linearization `Free k (Fin 2)` of the arrow `0 ⟶ 1` is perfect on both sides, and its
  finitely generated projective modules form a Krull–Schmidt category.
-/

public section

open CategoryTheory

namespace TauCeti

variable (k : Type) [Field k]

/-- Linear `A_∞` is semilocal. -/
example : IsSemilocalCategory (Free k ℕ) := inferInstance

/-- Linear `A_∞` is right perfect. -/
example : IsLeftPerfectCategory (Free k ℕ)ᵒᵖ := inferInstance

/-- Linear `A_∞` is not left perfect. -/
example : ¬ IsLeftPerfectCategory (Free k ℕ) := not_isLeftPerfectCategory_free_nat k

/-- The Bass module `B` of the arrows `i ⟶ i + 1` of linear `A_∞` satisfies `J · B = B ≠ 0`. -/
example :
    let B := ModCat.bassModule (fun n ↦ (Free.embedding k ℕ).obj n)
      fun n ↦ (Free.embedding k ℕ).map (homOfLE n.le_succ)
    (jacobsonRadicalIdeal (Free k ℕ) : LeftMorphismIdeal (Free k ℕ)).smul B = ⊤ ∧
      ¬ Limits.IsZero B :=
  ⟨smul_bassModule_free_eq_top k strictMono_id, not_isZero_bassModule_free k monotone_id⟩

/-- The linearization of the arrow `0 ⟶ 1` is left perfect. -/
example : IsLeftPerfectCategory (Free k (Fin 2)) := inferInstance

/-- The linearization of the arrow `0 ⟶ 1` is right perfect. -/
example : IsLeftPerfectCategory (Free k (Fin 2))ᵒᵖ := inferInstance

/-- The finitely generated projective modules over the linearization of the arrow `0 ⟶ 1` form a
Krull–Schmidt category. -/
example : IsKrullSchmidt (ModCat.proj (Free k (Fin 2))).FullSubcategory :=
  ModCat.isSemiperfectCategory_iff_isKrullSchmidt_proj.1 inferInstance

end TauCeti
