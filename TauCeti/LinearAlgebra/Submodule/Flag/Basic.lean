/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Data.Fin.FlagRange
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Dimension.CovBy

/-!
# Complete flags of a finite-dimensional vector space

A *complete flag* of a vector space `V` of dimension `n` over a division ring `K` is a maximal chain
of subspaces, an element of Mathlib's `Flag (Submodule K V)`. This file describes complete flags by
their members: a complete flag has exactly one member of each dimension `0, …, n`, so it is the same
thing as a strictly increasing sequence `V₀ < V₁ < ⋯ < Vₙ` with `dim Vᵢ = i`.

Every complete flag is the flag `b.toFlag` of a basis `b`, and `b` is *adapted* to the complete flag
`V₀ < ⋯ < Vₙ`, in the sense that `b.toFlag` is this flag, exactly when `bᵢ ∈ Vᵢ₊₁ \ Vᵢ` for every
`i < n`. This is what one needs to count complete flags and their adapted bases over a finite field.

## Main definitions

* `Submodule.flagEquiv`: complete flags of an `n`-dimensional space are the strictly increasing
  sequences `V₀ < ⋯ < Vₙ` with `dim Vᵢ = i`.

## Main results

* `Flag.exists_basis_toFlag_eq`: every complete flag is the flag of a basis.
* `IsChain.exists_basis_forall_exists_flag_eq`: every chain of subspaces consists of terms of the
  flag of some basis.
* `Flag.existsUnique_mem_finrank_eq`: a complete flag has exactly one member of each dimension.
* `Module.Basis.toFlag_eq_toFlag_iff`: `b.toFlag = e.toFlag` exactly when `b.flag = e.flag`.
* `Module.Basis.toFlag_eq_iff`: the bases adapted to a complete flag.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 1.10.
-/

public section

open Module Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {n : ℕ}

namespace Flag

variable [FiniteDimensional K V]

/-- Every complete flag of an `n`-dimensional space is the flag of a basis. -/
theorem exists_basis_toFlag_eq (Φ : Flag (Submodule K V)) (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V, b.toFlag = Φ := by
  have : Finite Φ := Φ.chain_lt.finite_of_wellFoundedLT_of_wellFoundedGT.to_subtype
  obtain ⟨m, f, h0, hlast, hcov, rfl⟩ := Φ.exists_rangeFin_eq
  -- along a saturated chain the dimension goes up by one at each step
  have hdim (i : Fin (m + 1)) : finrank K (f i) = i := by
    induction i using Fin.induction with
    | zero => simp [h0]
    | succ i ih =>
      rw [(covBy_iff_le_and_finrank_eq_add_one.1 (hcov i)).2, ih, Fin.val_castSucc, Fin.val_succ]
  obtain rfl : m = n := by
    rw [← hn, ← finrank_top K V, ← hlast, hdim, Fin.val_last]
  have hmono : StrictMono f := Fin.strictMono_iff_lt_succ.2 fun i ↦ (hcov i).lt
  choose v hv using fun i ↦ exists_mem_notMem_of_lt (hcov i).lt
  obtain ⟨b, -, hb⟩ := Basis.exists_flag_eq hn hmono.monotone hdim hv
  exact ⟨b, SetLike.ext fun W ↦ by simp [hb]⟩

/-- **Bases adapted to a chain of subspaces**: for every chain of subspaces of an `n`-dimensional
space there is a basis such that all members of the chain are terms of its flag. -/
theorem _root_.IsChain.exists_basis_forall_exists_flag_eq {S : Set (Submodule K V)}
    (hS : IsChain (· ≤ ·) S) (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V, ∀ W ∈ S, ∃ i, b.flag i = W := by
  obtain ⟨Φ, hΦ⟩ := hS.exists_subset_flag
  obtain ⟨b, rfl⟩ := Φ.exists_basis_toFlag_eq hn
  exact ⟨b, fun W hW ↦ by simpa using hΦ hW⟩

/-- A complete flag of `V` has exactly one member of each dimension `i ≤ dim V`. -/
theorem existsUnique_mem_finrank_eq (Φ : Flag (Submodule K V)) {i : ℕ} (hi : i ≤ finrank K V) :
    ∃! W, W ∈ Φ ∧ finrank K W = i := by
  obtain ⟨b, rfl⟩ := Φ.exists_basis_toFlag_eq rfl
  refine ⟨b.flag ⟨i, Nat.lt_succ_of_le hi⟩, by simp, ?_⟩
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  exact congrArg b.flag (Fin.ext (by simpa using hk))

end Flag

namespace Submodule

variable [FiniteDimensional K V]

/-- The complete flags of an `n`-dimensional space `V` are the strictly increasing sequences
`V₀ < V₁ < ⋯ < Vₙ` of subspaces with `dim Vᵢ = i`: a complete flag corresponds to the sequence of
its members in order of dimension, and a sequence to the set of its terms. -/
noncomputable def flagEquiv (hn : finrank K V = n) : Flag (Submodule K V) ≃
    {W : Fin (n + 1) → Submodule K V // StrictMono W ∧ ∀ i, finrank K (W i) = i} where
  toFun Φ := ⟨(Φ.exists_basis_toFlag_eq hn).choose.flag, Basis.flag_strictMono _, by simp⟩
  invFun W := Flag.rangeFin W.val (finrank_eq_zero.1 (W.property.2 0))
    (eq_top_of_finrank_eq (by simp [W.property.2, hn])) fun i ↦
      (covBy_iff_le_and_finrank_eq_add_one.2
        ⟨W.property.1.monotone i.castSucc_lt_succ.le, by simp [W.property.2]⟩).wcovBy
  left_inv Φ := by
    conv_rhs => rw [← (Φ.exists_basis_toFlag_eq hn).choose_spec]
    exact SetLike.ext fun _ ↦ by rw [Flag.mem_rangeFin, Basis.mem_toFlag]
  right_inv W := by
    refine Subtype.ext (((Basis.flag_strictMono _).range_inj_of_wellFoundedLT W.property.1).1 ?_)
    exact Set.ext fun U ↦ by
      rw [Set.mem_range, Set.mem_range, ← Basis.mem_toFlag,
        (Flag.exists_basis_toFlag_eq _ hn).choose_spec, Flag.mem_rangeFin]

/-- The members of the complete flag with the sequence `W` of subspaces are the terms of `W`. -/
@[simp]
theorem mem_flagEquiv_symm (hn : finrank K V = n)
    {W : {W : Fin (n + 1) → Submodule K V // StrictMono W ∧ ∀ i, finrank K (W i) = i}}
    {U : Submodule K V} : U ∈ (flagEquiv hn).symm W ↔ ∃ i, W.val i = U :=
  Iff.rfl

/-- The terms of the sequence `flagEquiv hn Φ` of a complete flag `Φ` are the members of `Φ`. -/
@[simp]
theorem exists_flagEquiv_apply_eq_iff (hn : finrank K V = n) {Φ : Flag (Submodule K V)}
    {U : Submodule K V} : (∃ i, (flagEquiv hn Φ).val i = U) ↔ U ∈ Φ := by
  rw [← mem_flagEquiv_symm hn, Equiv.symm_apply_apply]

/-- Each term of the sequence of a complete flag `Φ` is a member of `Φ`. -/
@[simp]
theorem flagEquiv_apply_mem (hn : finrank K V = n) (Φ : Flag (Submodule K V)) (i : Fin (n + 1)) :
    (flagEquiv hn Φ).val i ∈ Φ :=
  (exists_flagEquiv_apply_eq_iff hn).1 ⟨i, rfl⟩

/-- The sequence of the complete flag of a basis `b` is `b.flag`. -/
@[simp]
theorem flagEquiv_toFlag (hn : finrank K V = n) (b : Basis (Fin n) K V) :
    (flagEquiv hn b.toFlag).val = b.flag := by
  refine congrArg Subtype.val (?_ : _ = (⟨b.flag, b.flag_strictMono, by simp⟩ : Subtype _))
  rw [← Equiv.eq_symm_apply]
  exact SetLike.ext fun _ ↦ by rw [Basis.mem_toFlag, mem_flagEquiv_symm]

end Submodule

/-- Two bases have the same complete flag exactly when the spans of their initial segments
agree. -/
theorem Module.Basis.toFlag_eq_toFlag_iff {b e : Basis (Fin n) K V} :
    b.toFlag = e.toFlag ↔ b.flag = e.flag := by
  rw [← SetLike.coe_set_eq, toFlag_carrier, toFlag_carrier,
    b.flag_strictMono.range_inj_of_wellFoundedLT e.flag_strictMono]

/-- **Adapted bases.** Let `Φ` be the complete flag `V₀ < V₁ < ⋯ < Vₙ` of `V`. A basis `b` has the
flag `Φ` exactly when `bᵢ ∈ Vᵢ₊₁ \ Vᵢ` for every `i < n`. -/
theorem Module.Basis.toFlag_eq_iff [FiniteDimensional K V] (hn : finrank K V = n)
    (b : Basis (Fin n) K V) (Φ : Flag (Submodule K V)) :
    b.toFlag = Φ ↔ ∀ i : Fin n, b i ∈ (flagEquiv hn Φ).val i.succ ∧
      b i ∉ (flagEquiv hn Φ).val i.castSucc := by
  rw [← b.flag_eq_iff (flagEquiv hn Φ).property.1.monotone (flagEquiv hn Φ).property.2,
    ← flagEquiv_toFlag hn, Subtype.val_inj, (flagEquiv hn).injective.eq_iff]
