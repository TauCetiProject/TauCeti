/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical

/-!
# The unipotent radical of an isotropic splitting

Let `D = (k, l, ι)` be an isotropic splitting of a form `A` over a core form `A₀`, over a
commutative ring with involution in which `2` is invertible and which has a unit `j` with
`star j = -j`. The subgroup `Matrix.unipotentRadical A k` of the unitary group of `A` is defined by
conditions on the columns of the frame `k` alone. Here it is identified with the set of unipotent
elements `n(c, b)` of the splitting, which gives explicit coordinates on it.

## Main results

* `TauCeti.IsotropicSplitting.mem_unipotentRadical_iff_exists_unipotent`: the elements of
  `Matrix.unipotentRadical A k` are the unipotent elements `n(c, b)`.

## Attribution

The description of the radical by the elements `n(c, b)` follows `New.Exchange.radicalSubgroup` and
`New.Exchange.mem_radicalSubgroup_iff` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where it is the definition of the radical.
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] {n n₀ p : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {A : Matrix n n R}
  {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p) [Invertible (2 : R)] {j : Rˣ}
  (hj : star (j : R) = -j)

/-- The unipotent radical `Matrix.unipotentRadical A k` attached to the frame `k` of an isotropic
splitting consists of the unipotent elements `n(c, b)` of the splitting. -/
theorem mem_unipotentRadical_iff_exists_unipotent {g : GL n R} :
    g ∈ unipotentRadical A D.k ↔
      ∃ (c : Matrix n₀ p R) (b : Matrix p p R), (D.unipotent hj c b : GL n R) = g := by
  rw [mem_unipotentRadical_iff]
  constructor
  · rintro ⟨hg, hk, h_pair⟩
    -- Paired with the core, the third condition says that the core block of `g` is the identity.
    have h_perp (x : n₀ → R) : (D.kᴴ * A) *ᵥ (D.ι *ᵥ x) = 0 := by
      rw [mulVec_mulVec, D.gram_kι, zero_mulVec]
    have h_entry (M : Matrix n n R) (i k : n₀) :
        (D.ιᴴ * (M * D.ι)) i k = star (D.ι.col i) ⬝ᵥ M *ᵥ D.ι.col k := by
      simp [Matrix.mul_apply, dotProduct, mulVec]
    have h_core : D.ιᴴ * (A * (g : Matrix n n R) * D.ι) = D.ιᴴ * (A * D.ι) := by
      ext i k
      have h := h_pair _ _ (h_perp (Pi.single k 1)) (h_perp (Pi.single i 1))
      rw [mulVec_single_one, mulVec_single_one, mulVec_mulVec] at h
      rw [h_entry, h_entry, h]
    have h_one : D.ιCoord * (g : Matrix n n R) * D.ι = 1 := by
      rw [Matrix.mul_assoc, ιCoord_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, h_core,
        ← Matrix.mul_assoc D.ιᴴ, ← ιCoord_mul, ιCoord_mul_ι]
    obtain ⟨c, b, h⟩ := (D.exists_eq_unipotent_iff hj ⟨g, hg⟩).2 ⟨hk, h_one⟩
    exact ⟨c, b, congrArg Subtype.val h.symm⟩
  · rintro ⟨c, b, rfl⟩
    refine ⟨(D.unipotent hj c b).property, D.unipotent_mul_k hj c b, fun v w hv hw ↦ ?_⟩
    rw [conjTranspose_k_mul] at hv
    -- `n(c, b)` moves `v` by a vector of the span of `k`, which is orthogonal to `w`.
    have h_move : ((D.unipotent hj c b : GL n R) : Matrix n n R) *ᵥ v =
        v + D.k *ᵥ ((cᴴ * A₀ * D.ιCoord) *ᵥ v) := by
      simp [val_unipotent, add_mulVec, sub_mulVec, ← mulVec_mulVec, hv]
    have h_orth (x : p → R) : star w ⬝ᵥ A *ᵥ (D.k *ᵥ x) = 0 := by
      have h : star w ᵥ* (A * D.k) = 0 := by
        rw [← star_eq_zero, star_vecMul, star_star, conjTranspose_mul, D.isHermitian.eq, hw]
      rw [mulVec_mulVec, dotProduct_mulVec, h, zero_dotProduct]
    rw [h_move, mulVec_add, dotProduct_add, h_orth, add_zero]

end TauCeti.IsotropicSplitting
