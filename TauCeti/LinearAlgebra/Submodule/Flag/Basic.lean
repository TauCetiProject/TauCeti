/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Data.Fin.FlagRange
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Dimension.CovBy
import TauCeti.LinearAlgebra.LinearIndependent.Recursion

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

* `Module.Basis.flag_eq_iff`: `b.flag = W` exactly when `b i ∈ W (i + 1) \ W i` for all `i`.
* `Module.Basis.exists_flag_eq`: vectors `v i ∈ W (i + 1) \ W i` form a basis with flag `W`.
* `Flag.exists_basis_toFlag_eq`: every complete flag is the flag of a basis.
* `Flag.existsUnique_mem_finrank_eq`: a complete flag has exactly one member of each dimension.
* `Module.Basis.toFlag_eq_iff`: the bases adapted to a complete flag.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 1.10.
-/

public section

open Module Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {n : ℕ}

namespace Module.Basis

/-- Let `W₀ ≤ W₁ ≤ ⋯ ≤ Wₙ` be subspaces with `dim Wᵢ = i`. A basis `b` has the flag `W` exactly when
`bᵢ ∈ Wᵢ₊₁ \ Wᵢ` for every `i < n`. -/
theorem flag_eq_iff (b : Basis (Fin n) K V) {W : Fin (n + 1) → Submodule K V} (hW : Monotone W)
    (hdim : ∀ i, finrank K (W i) = i) :
    b.flag = W ↔ ∀ i : Fin n, b i ∈ W i.succ ∧ b i ∉ W i.castSucc := by
  refine ⟨fun h i ↦ by simp [← h], fun h ↦ funext fun k ↦ ?_⟩
  have : FiniteDimensional K V := b.finiteDimensional_of_finite
  refine eq_of_le_of_finrank_eq (b.flag_le_iff.2 fun i hi ↦ ?_) (by rw [finrank_flag, hdim])
  exact hW (Fin.castSucc_lt_iff_succ_le.1 hi) (h i).1

/-- Let `W₀ ≤ W₁ ≤ ⋯ ≤ Wₙ` be subspaces of an `n`-dimensional space with `dim Wᵢ = i`. Vectors
`vᵢ ∈ Wᵢ₊₁ \ Wᵢ`, one for each `i < n`, form a basis, whose flag is `W`. -/
theorem exists_flag_eq [FiniteDimensional K V] (hn : finrank K V = n)
    {W : Fin (n + 1) → Submodule K V} (hW : Monotone W) (hdim : ∀ i, finrank K (W i) = i)
    {v : Fin n → V} (hv : ∀ i : Fin n, v i ∈ W i.succ ∧ v i ∉ W i.castSucc) :
    ∃ b : Basis (Fin n) K V, ⇑b = v ∧ b.flag = W := by
  have hli : LinearIndependent K v := TauCeti.linearIndependent_of_notMem_span_Iio fun i hi ↦
    (hv i).2 <| span_le.2 (Set.forall_mem_image.2 fun j hj ↦
      hW (Fin.succ_le_castSucc_iff.2 hj) (hv j).1) hi
  have hb : ⇑(basisOfLinearIndependentOfCardEqFinrank' v hli (by simp [hn])) = v := by simp
  exact ⟨_, hb, (flag_eq_iff _ hW hdim).2 (by simpa only [hb] using hv)⟩

end Module.Basis

namespace Flag

variable [FiniteDimensional K V]

/-- Every complete flag of an `n`-dimensional space is the flag of a basis. -/
theorem exists_basis_toFlag_eq (Φ : Flag (Submodule K V)) (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V, b.toFlag = Φ := by
  -- the dimension embeds the chain `Φ` in `{0, …, n}`
  have hinj : Function.Injective fun W : Φ ↦ (⟨finrank K W.val,
      Nat.lt_succ_of_le W.val.finrank_le⟩ : Fin (finrank K V + 1)) := fun W W' h ↦ by
    have h : finrank K W.val = finrank K W'.val := congrArg Fin.val h
    rcases Φ.le_or_le W.property W'.property with hle | hle
    · exact Subtype.ext (eq_of_le_of_finrank_eq hle h)
    · exact Subtype.ext (eq_of_le_of_finrank_eq hle h.symm).symm
  have : Finite Φ := Finite.of_injective _ hinj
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
    exact SetLike.ext fun _ ↦ Iff.rfl
  right_inv W := by
    refine Subtype.ext (((Basis.flag_strictMono _).range_inj_of_wellFoundedLT W.property.1).1 ?_)
    exact congrArg SetLike.coe (Flag.exists_basis_toFlag_eq _ hn).choose_spec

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
  exact SetLike.ext fun _ ↦ Iff.rfl

end Submodule

/-- **Adapted bases.** Let `Φ` be the complete flag `V₀ < V₁ < ⋯ < Vₙ` of `V`. A basis `b` has the
flag `Φ` exactly when `bᵢ ∈ Vᵢ₊₁ \ Vᵢ` for every `i < n`. -/
theorem Module.Basis.toFlag_eq_iff [FiniteDimensional K V] (hn : finrank K V = n)
    (b : Basis (Fin n) K V) (Φ : Flag (Submodule K V)) :
    b.toFlag = Φ ↔ ∀ i : Fin n, b i ∈ (flagEquiv hn Φ).val i.succ ∧
      b i ∉ (flagEquiv hn Φ).val i.castSucc := by
  rw [← b.flag_eq_iff (flagEquiv hn Φ).property.1.monotone (flagEquiv hn Φ).property.2,
    ← flagEquiv_toFlag hn, Subtype.val_inj, (flagEquiv hn).injective.eq_iff]
