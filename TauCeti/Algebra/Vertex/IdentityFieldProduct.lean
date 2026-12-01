/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.NthProduct
public import Mathlib.Tactic.NormNum

/-!
# Products with the identity field

Normal ordering with the identity field preserves a field. Its product of index `-2`
is consequently the formal derivative. These identities provide the vacuum collapse
used to derive translation covariance on weak modules.

The proof follows the vacuum-collapse step in `VOA/Modules/Translation.lean` in Fedor K.
Popov and Leonardo Rastelli's Lean_VOA project, revision
faedf8eb9e3fe275d3ac09e645aac694e496e965, on the native field-product API.
-/

public section
noncomputable section

open scoped VertexOperator

namespace VertexOperator

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Normal ordering on the right with the identity field preserves the field. -/
theorem normalOrder_idField (F : VertexOperator R M) : normalOrder F idField = F := by
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro x
  rw [ncoeff_normalOrder, normalOrderCoeff_apply]
  simp only [ncoeff_idField]
  by_cases hn : 0 ≤ n
  · have hleft : (∑ᶠ i : ℕ, (F[[-(i : ℤ) - 1]])
        ((if n + i = -1 then (1 : Module.End R M) else 0) x)) = 0 := by
      have hzero : ∀ i : ℕ, n + (i : ℤ) ≠ -1 := by intro i; omega
      simp [hzero]
    rw [hleft, zero_add, finsum_eq_single _ n.toNat (fun i hi ↦ by
      simp [show n - (i : ℤ) - 1 ≠ -1 by omega])]
    simp [Int.toNat_of_nonneg hn]
  · have hright : (∑ᶠ i : ℕ, (if n - i - 1 = -1 then (1 : Module.End R M) else 0)
        ((F[[(i : ℤ)]]) x)) = 0 := by
      have hzero : ∀ i : ℕ, n - (i : ℤ) - 1 ≠ -1 := by intro i; omega
      simp [hzero]
    have hi : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
    rw [hright, add_zero, finsum_eq_single _ (-n - 1).toNat (fun i hne ↦ by
      simp [show n + (i : ℤ) ≠ -1 by omega])]
    have hidx : -((-n - 1).toNat : ℤ) - 1 = n := by omega
    rw [ite_eq_left (by omega), hidx]
    rfl

/-- The product of index `-2` with the identity field is the formal derivative. -/
theorem nthProduct_neg_two_idField (F : VertexOperator R M) :
    nthProduct (-2) F idField = derivative F := by
  rw [show (-2 : ℤ) = -((1 : ℕ) : ℤ) - 1 by norm_num,
    nthProduct_neg_natCast_sub_one, hasseDeriv_one, normalOrder_idField]

end VertexOperator
