/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.LinearAlgebra.GeneralLinearGroup.PartialFlagOrbit
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
import TauCeti.LinearAlgebra.Matrix.RaisesDegree.SpanFiltration

/-!
# Block triangular groups as stabilizers of partial flags

Let `b : m → α` rank the coordinates of `Rᵐ` by a linear order. The coordinate subspaces
`E_a = {v | v i = 0 unless b i ≤ a}`, spanned by the standard basis vectors of rank at most `a`,
form an increasing chain. This file proves that the stabilizer of the chain in `GL m R` is the
block upper triangular group `TauCeti.blockTriangularGroup R b`. For `Rⁿ` with its standard complete
flag, the stabilizer is the upper triangular group.

Over a field `K`, the group `GL m K` acts transitively on the partial flags of `Kᵐ` of each type
(a partial flag is a monotone family of subspaces, and its type is the family of their dimensions).
Hence the index of a block triangular group is the number of partial flags whose type is that of the
coordinate chain: for a ranking `b : m → Fin (k + 1)` with blocks of sizes `a₀, …, aₖ`, some of
which may be `0`, these are the chains `W₀ ≤ ⋯ ≤ Wₖ₋₁` with `dim Wᵢ = a₀ + ⋯ + aᵢ`.

## Main results

* `TauCeti.stabilizer_spanSubset_eq_blockTriangularGroup`: the stabilizer of a family of coordinate
  subspaces which separates the coordinates `j`, `i` exactly when `b j < b i`. The chains of all
  `E_a`, of the `E_a` with `a` not the last rank, and the standard complete flag are the cases
  `TauCeti.stabilizer_spanSubset_le_eq_blockTriangularGroup`,
  `TauCeti.stabilizer_spanSubset_le_castSucc_eq_blockTriangularGroup` and
  `TauCeti.stabilizer_flag_basisFun_eq_upperTriangularGroup`.
* `Monotone.mem_orbit_GL_iff_finrank_eq`, `Monotone.index_stabilizer_GL_eq_natCard`: the orbit of a
  partial flag of `Kᵐ` under `GL m K`, and the index of its stabilizer.
* `TauCeti.index_blockTriangularGroup_eq_natCard`: the index of a block triangular group is a number
  of partial flags.
* `TauCeti.index_upperTriangularGroup_eq_natCard`: the index of the upper triangular group is the
  number of chains `W₀ ≤ ⋯ ≤ Wₙ` of subspaces of `Kⁿ` with `dim Wᵢ = i`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, Section 1.10, for complete flags and triangular matrices. Stanley uses the flag of row
  spaces and lower triangular matrices; the statements here are the transposes.
-/

public section

open Matrix Module MulAction
open scoped Pointwise

namespace Matrix.GeneralLinearGroup

variable {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- An invertible matrix maps the coordinate subspace of `s` into that of `t` exactly when its
entries `g i j` with `j ∈ s` and `i ∉ t` vanish. -/
theorem smul_spanSubset_le_spanSubset_iff (g : GL m R) {s t : Set m} :
    g • Pi.spanSubset R s ≤ Pi.spanSubset R t ↔
      ∀ i j, j ∈ s → i ∉ t → (g : Matrix m m R) i j = 0 := by
  rw [← forall_mulVec_mem_spanSubset_iff (p := (· ∈ s)) (q := (· ∈ t))]
  simp [IsMemLE.le_iff_mem_imp_mem, Submodule.mem_smul_pointwise_iff_exists, Units.smul_def,
    Matrix.smul_eq_mulVec]

end Matrix.GeneralLinearGroup

namespace TauCeti

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]

section Stabilizer

variable (R : Type*) [CommRing R]

/-- **The block triangular group is the stabilizer of a chain of coordinate subspaces.** Let `c` be
a family of sets of coordinates such that `b j < b i` holds exactly when some `c t` contains `j` and
not `i`. The invertible matrices which stabilize the span of the standard basis vectors in `c t`,
for every `t`, are those which are block upper triangular for the ranking `b`. -/
theorem stabilizer_spanSubset_eq_blockTriangularGroup {ι : Type*} {b : m → α} {c : ι → Set m}
    (hc : ∀ i j, b j < b i ↔ ∃ t, j ∈ c t ∧ i ∉ c t) :
    stabilizer (GL m R) (fun t ↦ Pi.spanSubset R (c t)) = blockTriangularGroup R b := by
  have key (g : GL m R) : (∀ t, g • Pi.spanSubset R (c t) ≤ Pi.spanSubset R (c t)) ↔
      g ∈ blockTriangularGroup R b := by
    simp only [Matrix.GeneralLinearGroup.smul_spanSubset_le_spanSubset_iff,
      mem_blockTriangularGroup_iff, BlockTriangular, hc]
    exact ⟨fun h i j ⟨t, hj, hi⟩ ↦ h t i j hj hi, fun h t i j hj hi ↦ h ⟨t, hj, hi⟩⟩
  ext g
  rw [mem_stabilizer_iff, funext_iff]
  refine ⟨fun h ↦ (key g).1 fun t ↦ (h t).le, fun h t ↦ ?_⟩
  exact Submodule.mem_stabilizer_iff_smul_le.2 ⟨(key g).2 h t, (key g⁻¹).2 (inv_mem h) t⟩

/-- The block triangular group of a ranking `b : m → α` is the stabilizer of the chain of the
coordinate subspaces spanned by the standard basis vectors of rank at most `a`, for `a : α`. -/
theorem stabilizer_spanSubset_le_eq_blockTriangularGroup (b : m → α) :
    stabilizer (GL m R) (fun a ↦ Pi.spanSubset R {i | b i ≤ a}) = blockTriangularGroup R b :=
  stabilizer_spanSubset_eq_blockTriangularGroup R fun _ j ↦
    ⟨fun h ↦ ⟨b j, le_rfl, h.not_ge⟩, fun ⟨_, hj, hi⟩ ↦ lt_of_le_of_lt hj (not_le.1 hi)⟩

/-- The block triangular group of a ranking `b : m → Fin (k + 1)` is the stabilizer of the chain of
the `k` coordinate subspaces spanned by the standard basis vectors of rank at most `i`, for
`i < k`: the last subspace, which is the whole space, is omitted. -/
theorem stabilizer_spanSubset_le_castSucc_eq_blockTriangularGroup {k : ℕ} (b : m → Fin (k + 1)) :
    stabilizer (GL m R) (fun i : Fin k ↦ Pi.spanSubset R {x | b x ≤ i.castSucc}) =
      blockTriangularGroup R b := by
  refine stabilizer_spanSubset_eq_blockTriangularGroup R fun i j ↦
    ⟨fun h ↦ ⟨(b j).castPred (h.trans_le (Fin.le_last _)).ne, ?_⟩,
      fun ⟨_, hj, hi⟩ ↦ lt_of_le_of_lt hj (not_le.1 hi)⟩
  simpa using h

/-- **The upper triangular group is the stabilizer of the standard complete flag** of `Rⁿ`, whose
`i`-th member is spanned by the first `i` standard basis vectors. -/
theorem stabilizer_flag_basisFun_eq_upperTriangularGroup (n : ℕ) :
    stabilizer (GL (Fin n) R) (Pi.basisFun R (Fin n)).flag = upperTriangularGroup (Fin n) R := by
  have hflag : (Pi.basisFun R (Fin n)).flag =
      fun k ↦ Pi.spanSubset R {i : Fin n | i.castSucc < k} := by
    funext k
    rw [Basis.flag, Pi.spanSubset]
  rw [hflag, ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
  exact stabilizer_spanSubset_eq_blockTriangularGroup R fun i j ↦
    ⟨fun h ↦ ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 h, lt_irrefl i.castSucc⟩,
      fun ⟨_, hj, hi⟩ ↦ Fin.castSucc_lt_castSucc_iff.1 (lt_of_lt_of_le hj (not_lt.1 hi))⟩

end Stabilizer

end TauCeti

namespace Monotone

variable {K m ι : Type*} [Field K] [Fintype m] [DecidableEq m] [LinearOrder ι]
  {W : ι → Submodule K (m → K)}

/-- **`GL m K` acts transitively on the partial flags of `Kᵐ` of each type.** The orbit of a
monotone family `W` of subspaces consists of the monotone families `W'` with
`dim (W' i) = dim (W i)` for every `i`. -/
theorem mem_orbit_GL_iff_finrank_eq (hW : Monotone W) {W' : ι → Submodule K (m → K)} :
    W' ∈ orbit (GL m K) W ↔ Monotone W' ∧ ∀ i, finrank K (W' i) = finrank K (W i) := by
  rw [← hW.mem_orbit_units_iff_finrank_eq]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨Matrix.GeneralLinearGroup.toLin g,
      funext fun i ↦ Matrix.GeneralLinearGroup.toLin_smul_submodule g (W i)⟩
  · rintro ⟨g, rfl⟩
    refine ⟨Matrix.GeneralLinearGroup.toLin.symm g, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply]
    rw [← Matrix.GeneralLinearGroup.toLin_smul_submodule, MulEquiv.apply_symm_apply]

/-- **The index of the stabilizer of a partial flag** of `Kᵐ` in `GL m K` is the number of partial
flags of the same type. If these are infinitely many, both sides are `0`. -/
theorem index_stabilizer_GL_eq_natCard (hW : Monotone W) :
    (stabilizer (GL m K) W).index =
      Nat.card {W' : ι → Submodule K (m → K) //
        Monotone W' ∧ ∀ i, finrank K (W' i) = finrank K (W i)} := by
  rw [index_stabilizer, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ hW.mem_orbit_GL_iff_finrank_eq)

end Monotone

namespace TauCeti

/-- **The index of a block triangular group is a number of partial flags.** Let the ranking
`b : m → Fin (k + 1)` have blocks of sizes `a₀, …, aₖ`, some of which may be `0`. The index of the
block triangular group of `b` in `GL m K` is the number of chains `W₀ ≤ ⋯ ≤ Wₖ₋₁` of subspaces of
`Kᵐ` with `dim Wᵢ = a₀ + ⋯ + aᵢ`. If these are infinitely many, both sides are `0`. -/
theorem index_blockTriangularGroup_eq_natCard {m : Type*} [Fintype m] [DecidableEq m]
    (K : Type*) [Field K] {k : ℕ} (b : m → Fin (k + 1)) :
    (blockTriangularGroup K b).index =
      Nat.card {W : Fin k → Submodule K (m → K) //
        Monotone W ∧
          ∀ i, finrank K (W i) = ∑ j ∈ Finset.Iic i.castSucc, Nat.card {x // b x = j}} := by
  have hmono : Monotone fun i : Fin k ↦ Pi.spanSubset K {x | b x ≤ i.castSucc} := fun i j hij ↦
    Submodule.span_mono (Set.image_mono fun x (hx : b x ≤ _) ↦
      hx.trans (Fin.castSucc_le_castSucc_iff.2 hij))
  have hdim (i : Fin k) : finrank K (Pi.spanSubset K {x | b x ≤ i.castSucc}) =
      ∑ j ∈ Finset.Iic i.castSucc, Nat.card {x // b x = j} := by
    rw [Pi.dim_spanSubset, Set.ncard_eq_toFinset_card',
      Finset.card_eq_sum_card_fiberwise (f := b) (t := Finset.Iic i.castSucc)
        (by simp [Set.MapsTo])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    rintro rfl
    exact Finset.mem_Iic.1 hj
  rw [← stabilizer_spanSubset_le_castSucc_eq_blockTriangularGroup,
    hmono.index_stabilizer_GL_eq_natCard]
  simp only [hdim]

/-- **The index of the upper triangular group is the number of complete flags**, given as the chains
`W₀ ≤ ⋯ ≤ Wₙ` of subspaces of `Kⁿ` with `dim Wᵢ = i`. If these are infinitely many, both sides
are `0`. -/
theorem index_upperTriangularGroup_eq_natCard (K : Type*) [Field K] (n : ℕ) :
    (upperTriangularGroup (Fin n) K).index =
      Nat.card {W : Fin (n + 1) → Submodule K (Fin n → K) //
        Monotone W ∧ ∀ i, finrank K (W i) = i} := by
  rw [← stabilizer_flag_basisFun_eq_upperTriangularGroup,
    (Pi.basisFun K (Fin n)).flag_mono.index_stabilizer_GL_eq_natCard]
  simp only [Basis.finrank_flag]

end TauCeti
