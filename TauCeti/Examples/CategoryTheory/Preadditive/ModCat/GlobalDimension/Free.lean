/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bass.Free
public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Free

/-!
# Tests: homological dimensions of linear `A_∞` and of the arrow `0 ⟶ 1`

Linear `A_∞` is the `k`-linearization `Free k ℕ` of the order `0 ⟶ 1 ⟶ 2 ⟶ ⋯`.

* It is hereditary on both sides: its modules and the modules over its opposite both have global
  dimension `1`, and so does its weak global dimension.
* The Bass module `B` of the arrows `i ⟶ i + 1` is flat but not projective, and has projective
  dimension `1`.

The `k`-linearization `Free k (Fin 2)` of the arrow `0 ⟶ 1` has global dimension `1` as well.
-/

public section

open CategoryTheory

namespace TauCeti

variable (k : Type) [Field k]

/-- Linear `A_∞` is left hereditary but not semisimple. -/
example : Abelian.globalDimension (ModCat (Free k ℕ)) = 1 := ModCat.globalDimension_free k ℕ

/-- Linear `A_∞` is right hereditary but not semisimple. -/
example : Abelian.globalDimension (ModCat (Free k ℕ)ᵒᵖ) = 1 := ModCat.globalDimension_op_free k ℕ

/-- Linear `A_∞` has weak global dimension `1`. -/
example : ModCat.weakGlobalDimension (Free k ℕ) = 1 := ModCat.weakGlobalDimension_free k ℕ

/-- The Bass module of the arrows `i ⟶ i + 1` of linear `A_∞` is flat. -/
example :
    (ModCat.bassModule (fun n ↦ (Free.embedding k ℕ).obj n)
      fun n ↦ (Free.embedding k ℕ).map (homOfLE n.le_succ)).Flat :=
  inferInstance

/-- The Bass module of the arrows `i ⟶ i + 1` of linear `A_∞` is not projective. -/
example :
    ¬ Projective (ModCat.bassModule (fun n ↦ (Free.embedding k ℕ).obj n)
      fun n ↦ (Free.embedding k ℕ).map (homOfLE n.le_succ)) :=
  ModCat.not_projective_bassModule_free k strictMono_id

/-- The Bass module of the arrows `i ⟶ i + 1` of linear `A_∞` has projective dimension `1`. -/
example :
    projectiveDimension (ModCat.bassModule (fun n ↦ (Free.embedding k ℕ).obj n)
      fun n ↦ (Free.embedding k ℕ).map (homOfLE n.le_succ)) = 1 :=
  ModCat.projectiveDimension_bassModule_free k strictMono_id

/-- The linearization of the arrow `0 ⟶ 1` has global dimension `1`. -/
example : Abelian.globalDimension (ModCat (Free k (Fin 2))) = 1 :=
  ModCat.globalDimension_free k (Fin 2)

end TauCeti
