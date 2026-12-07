/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Submodule.CardFinrank

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit

/-!
# The action of `GL_n(k)` on the subspaces of `kⁿ`

The group `GL_n(k)` of a field `k` acts on the subspaces of `kⁿ` by the pointwise action,
`g • W = {g v : v ∈ W}`. Through `Matrix.GeneralLinearGroup.toLin` this is the action of the
automorphisms of `kⁿ` (`Matrix.GeneralLinearGroup.toLin_smul_submodule`), so the general results
of `TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit` apply: the action preserves the
dimension, and it is transitive on the subspaces of each fixed dimension. By the
orbit-stabilizer theorem the index of the stabilizer of `W` is the number of subspaces of the
dimension of `W`, which over a finite field with `q` elements is the Gaussian binomial coefficient
`[n, dim W]_q` (`TauCeti.card_submodule_finrank_eq_gaussianBinomial`).

## Main results

* `Matrix.GeneralLinearGroup.toLin_smul_submodule`: `g` acts on subspaces as the automorphism
  `toLin g`.
* `Matrix.GeneralLinearGroup.finrank_smul_submodule`: `dim (g • W) = dim W`.
* `Matrix.GeneralLinearGroup.exists_smul_eq_of_finrank_eq`: subspaces of the same dimension are
  carried to one another by some `g ∈ GL_n(k)`.
* `Matrix.GeneralLinearGroup.orbit_submodule_eq`: the orbit of `W` is the set of subspaces of the
  dimension of `W`.
* `Matrix.GeneralLinearGroup.index_stabilizer_submodule_eq_gaussianBinomial`: over a field with
  `q` elements the stabilizer of `W` has index `[n, dim W]_q`.
* `TauCeti.zeroPrefixSubspace k n j`: the subspace `S_j` of `kⁿ` of vectors
  whose first `j` coordinates vanish, of dimension `n - j`.
* `Matrix.GeneralLinearGroup.mem_stabilizer_zeroPrefixSubspace_iff`: the stabilizer of `S_j` is
  the block upper triangular group with vanishing block in rows `< j` and columns `≥ j`.
-/

public section

open Module
open scoped Pointwise

namespace Matrix.GeneralLinearGroup

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The pointwise action of `g ∈ GL_n(k)` on vectors is multiplication by its matrix. -/
theorem smul_eq_mulVec (g : GL n k) (v : n → k) : g • v = (g : Matrix n n k) *ᵥ v :=
  (rfl)

/-- An invertible matrix acts on the subspaces of `kⁿ` as the automorphism `toLin g`. -/
theorem toLin_smul_submodule (g : GL n k) (W : Submodule k (n → k)) : toLin g • W = g • W :=
  (rfl)

/-- The action of `GL_n(k)` on the subspaces of `kⁿ` preserves the dimension. -/
theorem finrank_smul_submodule (g : GL n k) (W : Submodule k (n → k)) :
    finrank k ↥(g • W) = finrank k W := by
  rw [← toLin_smul_submodule]
  exact Submodule.finrank_units_smul _ W

/-- **`GL_n(k)` acts transitively on the subspaces of `kⁿ` of each dimension.** Two subspaces of
the same dimension are carried to one another by some invertible matrix. -/
theorem exists_smul_eq_of_finrank_eq {W W' : Submodule k (n → k)}
    (h : finrank k W = finrank k W') : ∃ g : GL n k, g • W = W' := by
  obtain ⟨g, hg⟩ := Submodule.mem_orbit_units_iff.2 h.symm
  exact ⟨toLin.symm g, by rw [← toLin_smul_submodule, MulEquiv.apply_symm_apply]; exact hg⟩

/-- The orbit of a subspace `W` of `kⁿ` under `GL_n(k)` consists of the subspaces of the dimension
of `W`. -/
theorem orbit_submodule_eq (W : Submodule k (n → k)) :
    MulAction.orbit (GL n k) W = {W' : Submodule k (n → k) | finrank k W' = finrank k W} := by
  ext W'
  refine ⟨?_, fun h ↦ exists_smul_eq_of_finrank_eq h.symm⟩
  rintro ⟨g, rfl⟩
  exact finrank_smul_submodule g W

/-- **The index of the stabilizer of a subspace** `W` of `kⁿ` in `GL_n(k)` is the number of
subspaces of the dimension of `W`. -/
theorem index_stabilizer_submodule_eq_natCard (W : Submodule k (n → k)) :
    (MulAction.stabilizer (GL n k) W).index =
      Nat.card {W' : Submodule k (n → k) // finrank k W' = finrank k W} := by
  rw [MulAction.index_stabilizer, orbit_submodule_eq, ← Nat.card_coe_set_eq, Set.coe_ofPred]

/-- **The index of the stabilizer of a subspace over a finite field.** If `k` has `q` elements,
the stabilizer of a subspace `W` of `kⁿ` has index the Gaussian binomial coefficient
`[n, dim W]_q`. -/
theorem index_stabilizer_submodule_eq_gaussianBinomial [Fintype k] (W : Submodule k (n → k)) :
    (MulAction.stabilizer (GL n k) W).index =
      TauCeti.gaussianBinomial (Fintype.card k) (Fintype.card n) (finrank k W) := by
  rw [index_stabilizer_submodule_eq_natCard, TauCeti.card_submodule_finrank_eq_gaussianBinomial,
    finrank_fintype_fun_eq_card]

end Matrix.GeneralLinearGroup

/-! ### The zero-prefix subspaces -/

namespace TauCeti

variable (k : Type*) [Field k] (n j : ℕ)

/-- The subspace `S_j` of `kⁿ` of vectors whose first `j` coordinates vanish: the kernel of the
restriction to the coordinates `i < j`. Its stabilizer in `GL_n(k)` is the block upper triangular
group with vanishing block in rows `< j` and columns `≥ j`
(`mem_stabilizer_zeroPrefixSubspace_iff`). -/
def zeroPrefixSubspace : Submodule k (Fin n → k) :=
  LinearMap.ker (LinearMap.funLeft k k (Subtype.val : {i : Fin n // (i : ℕ) < j} → Fin n))

/-- The defining equation of `zeroPrefixSubspace`, for modules that import it: the definition is
not exposed. -/
theorem zeroPrefixSubspace_def :
    zeroPrefixSubspace k n j =
      LinearMap.ker (LinearMap.funLeft k k (Subtype.val : {i : Fin n // (i : ℕ) < j} → Fin n)) :=
  (rfl)

variable {k n j}

/-- A vector lies in `S_j` exactly when its first `j` coordinates vanish. -/
@[simp]
theorem mem_zeroPrefixSubspace {v : Fin n → k} :
    v ∈ zeroPrefixSubspace k n j ↔ ∀ i : Fin n, (i : ℕ) < j → v i = 0 := by
  simp [zeroPrefixSubspace, funext_iff, LinearMap.funLeft_apply]

/-- The subspace `S_j` has dimension `n - j` (it is `0` for `j ≥ n`). -/
theorem finrank_zeroPrefixSubspace :
    finrank k (zeroPrefixSubspace k n j) = n - j := by
  rw [zeroPrefixSubspace_def]
  set f := LinearMap.funLeft k k (Subtype.val : {i : Fin n // (i : ℕ) < j} → Fin n)
  have hf : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective)
  have hcard : Fintype.card {i : Fin n // (i : ℕ) < j} = min n j := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt]
  have h := f.finrank_range_add_finrank_ker
  rw [hf, finrank_top, finrank_fintype_fun_eq_card, hcard, finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  have := min_le_left n j
  have := min_le_right n j
  rcases le_total n j with h' | h' <;> simp only [min_eq_left, min_eq_right, h'] at h ⊢ <;> omega

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti (zeroPrefixSubspace mem_zeroPrefixSubspace)

variable {k : Type*} [Field k] {n j : ℕ}

/-- `g • S_j ≤ S_i` exactly when the entries `g_{ab}` with `a < i` and `j ≤ b` vanish. -/
theorem smul_zeroPrefixSubspace_le_iff {i : ℕ} (g : GL (Fin n) k) :
    g • zeroPrefixSubspace k n j ≤ zeroPrefixSubspace k n i ↔
      ∀ a b : Fin n, (a : ℕ) < i → j ≤ (b : ℕ) → (g : Matrix (Fin n) (Fin n) k) a b = 0 := by
  constructor
  · intro h a b ha hb
    -- the basis vector `e_b` lies in `S_j`, and `(g e_b)_a = g_{ab}`
    have heb : (Pi.single b 1 : Fin n → k) ∈ zeroPrefixSubspace k n j :=
      mem_zeroPrefixSubspace.mpr fun i hi ↦ Pi.single_eq_of_ne (by omega) _
    have := mem_zeroPrefixSubspace.mp (h (Submodule.smul_mem_pointwise_smul _ g _ heb)) a ha
    rwa [smul_eq_mulVec, mulVec_single_one] at this
  · rintro h _ ⟨v, hv, rfl⟩
    refine mem_zeroPrefixSubspace.mpr fun a ha ↦ ?_
    rw [DistribSMul.toLinearMap_apply, Matrix.smul_eq_mulVec]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : (b : ℕ) < j
    · rw [mem_zeroPrefixSubspace.mp hv b hb, mul_zero]
    · rw [h a b ha (by omega), zero_mul]

/-- `S_j ≤ g • S_i` exactly when the entries `(g⁻¹)_{ab}` with `a < i` and `j ≤ b` vanish. -/
theorem le_smul_zeroPrefixSubspace_iff {i : ℕ} (g : GL (Fin n) k) :
    zeroPrefixSubspace k n j ≤ g • zeroPrefixSubspace k n i ↔
      ∀ a b : Fin n, (a : ℕ) < i → j ≤ (b : ℕ) →
        ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) a b = 0 := by
  rw [← smul_zeroPrefixSubspace_le_iff]
  -- `Set.subset_smul_set_iff` on the carriers, which are `↑(g • W) = g • ↑W` by definition
  -- (`Submodule.coe_pointwise_smul`)
  exact Set.subset_smul_set_iff (a := g)

/-- **The stabilizer of `S_j`** in `GL_n(k)` consists of the matrices whose entries `g_{ab}` with
`a < j ≤ b` vanish. -/
theorem mem_stabilizer_zeroPrefixSubspace_iff (g : GL (Fin n) k) :
    g ∈ MulAction.stabilizer (GL (Fin n) k) (zeroPrefixSubspace k n j) ↔
      ∀ a b : Fin n, (a : ℕ) < j → j ≤ (b : ℕ) → (g : Matrix (Fin n) (Fin n) k) a b = 0 := by
  rw [MulAction.mem_stabilizer_iff, ← smul_zeroPrefixSubspace_le_iff]
  exact ⟨le_of_eq, fun h ↦ Submodule.eq_of_le_of_finrank_eq h
    (finrank_smul_submodule g _)⟩

end Matrix.GeneralLinearGroup
