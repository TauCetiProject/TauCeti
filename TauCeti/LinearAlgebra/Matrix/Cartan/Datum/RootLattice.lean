/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

/-!
# Simple reflections of the root lattice and coroots

Let `D` be a Cartan datum. The simple coroot `hᵢ` is the linear form `∑ⱼ cⱼ aᵢⱼ` on the root lattice
`ι →₀ ℤ`, and the simple reflection `sᵢ` of the root lattice changes its sign.

## Main results

* `TauCeti.CartanDatum.linearCombination_cartan_rootLatticeReflection`: `⟨sᵢ c, hᵢ⟩ = -⟨c, hᵢ⟩`.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- `⟨sᵢ c, hᵢ⟩ = -⟨c, hᵢ⟩` for `c` in the root lattice. -/
@[simp]
lemma linearCombination_cartan_rootLatticeReflection (i : ι) (c : ι →₀ ℤ) :
    Finsupp.linearCombination ℤ (D.cartan i) (D.rootLatticeReflection i c) =
      -Finsupp.linearCombination ℤ (D.cartan i) c := by
  simp only [rootLatticeReflection_apply, map_sub, map_smul, Finsupp.linearCombination_single,
    cartan_apply_self, smul_eq_mul]
  ring

end TauCeti.CartanDatum
