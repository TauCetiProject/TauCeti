/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Finite

/-!
# Evaluation of matrices of germs

For finite matrices, agreement of germs entry by entry gives a common set in the filter
on which the evaluation matrices agree.
-/

public section

namespace Matrix

open Filter in
/-- Equal matrices of germs have eventually equal evaluation matrices. -/
theorem eventually_map_evalRingHom_eq_of_map_coeRingHom_eq {α R ι κ : Type*}
    [Semiring R] [Finite ι] [Finite κ] {l : Filter α} (M N : Matrix κ ι (α → R))
    (h : M.map (Germ.coeRingHom l) = N.map (Germ.coeRingHom l)) :
    ∀ᶠ z in l, M.map (Pi.evalRingHom _ z) = N.map (Pi.evalRingHom _ z) := by
  have hev : ∀ᶠ z in l, ∀ i j, M i j z = N i j z :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      Germ.coe_eq.1 (congrArg (fun A ↦ A i j) h)
  exact hev.mono fun _ hz ↦ Matrix.ext hz

end Matrix
