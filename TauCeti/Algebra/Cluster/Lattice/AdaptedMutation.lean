/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.LatticeSeed
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.AdaptedBasis
public import Mathlib.Algebra.Order.Group.PosPart

import TauCeti.Algebra.Order.Ring.PosPart.Mul
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signed mutation of adapted bases

An adapted basis `B` of a `TauCeti.SkewLatticeDatum` carries a `ℤ`-basis `e` of `N`, an unfrozen
index subset `I_uf ⊆ I`, and positive weights `d_i` scaling `e_i` to a basis of `N°`, with
rational exchange entries `ε_{ij} = {e_i, e_j} d_j` (`AdaptedBasis.exchangeEntry`,
`AdaptedBasis.exchangeEntryInt`).

For each unfrozen index `k` and sign `ε = ±1`, signed mutation (`AdaptedBasis.mutate`) sends
`e_k ↦ -e_k` and `e_i ↦ e_i + [ε ε_{ik}]₊ e_k` for `i ≠ k`, keeping the unfrozen index set
and all weights unchanged. Opposite signs are mutually inverse (`mutate_mutate_neg`), and
mutating twice with the same sign agrees with transporting `B` along the ambient pivot
transvection automorphism `SkewLatticeDatum.transvection` (`mutate_mutate_self`). Mutation
commutes with forgetting the frozen basis vectors (`mutate_unfrozenBasis_self`,
`mutate_unfrozenBasis_of_ne`, `toLatticeSeedMutateIso`), lattice equivalences (`mutate_map`), and
index relabelling (`mutate_reindex`).

## References

* M. Gross, P. Hacking, and S. Keel, *Birational geometry of cluster algebras*,
  Algebraic Geometry 2 (2015), §2, (2.3)–(2.4).
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1 and Appendix B.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum

namespace AdaptedBasis

section

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} {I : Type*}

/-- An integer multiple of a weighted basis vector `d_i e_i` lies in `N°`. -/
theorem mul_weight_smul_basis_mem (B : d.AdaptedBasis I) (c : ℤ) (i : I) :
    (c * B.weight i) • B.basis i ∈ d.dualSublattice := by
  rw [mul_smul, natCast_zsmul]
  exact d.dualSublattice.smul_mem c (B.weight_smul_basis_mem i)

/-- The `LatticeSeed` obtained from an adapted basis `B` by forgetting the frozen basis vectors. -/
def toLatticeSeed (B : d.AdaptedBasis I) : d.LatticeSeed B.unfrozenIndex where
  vec := B.unfrozenBasis
  weight k := B.weight k.val
  weight_pos k := B.weight_pos k.val
  weight_smul_mem k := by simp

/-- The mutable vectors of `B.toLatticeSeed` are the unfrozen basis vectors of `B`. -/
@[simp]
theorem toLatticeSeed_vec (B : d.AdaptedBasis I) (k : B.unfrozenIndex) :
    B.toLatticeSeed.vec k = B.unfrozenBasis k :=
  (rfl)

/-- The weights of `B.toLatticeSeed` are the weights of `B` restricted to `B.unfrozenIndex`. -/
@[simp]
theorem toLatticeSeed_weight (B : d.AdaptedBasis I) (k : B.unfrozenIndex) :
    B.toLatticeSeed.weight k = B.weight k.val :=
  (rfl)

/-- The exchange matrix of `B.toLatticeSeed` agrees with `B.exchangeEntryInt` on unfrozen
indices. -/
@[simp]
theorem toLatticeSeed_exchangeMatrix (B : d.AdaptedBasis I) (i j : B.unfrozenIndex) :
    B.toLatticeSeed.exchangeMatrix i j = B.exchangeEntryInt i.val j.val (Or.inl i.property) := by
  apply Int.cast_injective (α := ℚ)
  simp [exchangeEntry_def]

/-- Weight compatibility of signed mutation coefficients:
`d_i [ε ε_{ik}]₊ = d_k [-ε ε_{ki}]₊` for unfrozen `k`. -/
theorem weight_mul_posPart_exchangeEntryInt (B : d.AdaptedBasis I) {k : I}
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (i : I) :
    (B.weight i : ℤ) * ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ =
      (B.weight k : ℤ) * (-(ε : ℤ) * B.exchangeEntryInt k i (Or.inl hk))⁺ := by
  have hi : (0 : ℤ) ≤ B.weight i := Int.natCast_nonneg _
  have hk_nn : (0 : ℤ) ≤ B.weight k := Int.natCast_nonneg _
  rw [← TauCeti.posPart_mul_of_nonneg_left hi, ← TauCeti.posPart_mul_of_nonneg_left hk_nn]
  congr 1
  have hskew := B.exchangeEntryInt_mul_weight (i := i) (j := k) (Or.inr hk)
  linear_combination (ε : ℤ) * hskew

end

section Mutate

variable {N N₁ N₂ : Type*}
  [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  {d : SkewLatticeDatum N} {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
  {I I' : Type*} [DecidableEq I]

private def mutationReflectionForm (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) : Module.Dual ℤ N :=
  B.basis.constr ℤ fun i ↦
    if i = k then 2 else -((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺

private theorem mutationReflectionForm_self (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    B.mutationReflectionForm k hk ε (B.basis k) = 2 := by
  simp [mutationReflectionForm]

private theorem mutate_span_unfrozen (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    Submodule.span ℤ
        (B.basis.map (Module.reflection (B.mutationReflectionForm_self k hk ε)) ''
          B.unfrozenIndex) = d.unfrozen := by
  have himg : B.basis.map (Module.reflection (B.mutationReflectionForm_self k hk ε)) ''
        B.unfrozenIndex =
      (Module.reflection (B.mutationReflectionForm_self k hk ε) : N →ₗ[ℤ] N) ''
        (B.basis '' B.unfrozenIndex) := by
    rw [← Set.image_comp]
    rfl
  rw [himg, ← Submodule.map_span, B.span_unfrozen]
  ext x
  rw [Submodule.mem_map_equiv, Module.reflection_symm, Module.reflection_apply]
  exact d.unfrozen.sub_mem_iff_left
    (d.unfrozen.smul_mem _ ((B.basis_mem_unfrozen_iff k).mpr hk))

private theorem reflection_mutationReflectionForm_basis_of_ne (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) {i : I} (hi : i ≠ k) :
    Module.reflection (B.mutationReflectionForm_self k hk ε) (B.basis i) =
      B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k := by
  rw [Module.reflection_apply, mutationReflectionForm, B.basis.constr_basis,
    ite_eq_right_iff.mpr fun h ↦ absurd h hi, neg_smul, sub_neg_eq_add]

private theorem mutate_span_dualSublattice (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    Submodule.span ℤ (Set.range fun j ↦
      B.weight j •
        (B.basis.map (Module.reflection (B.mutationReflectionForm_self k hk ε))) j) =
      d.dualSublattice := by
  have hsmul (i : I) (a : ℤ) :
      B.weight i • a • B.basis k = ((B.weight i : ℤ) * a) • B.basis k := by
    rw [← Nat.cast_smul_eq_nsmul ℤ (B.weight i), smul_smul]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Module.Basis.map_apply]
    have hk_mem : B.weight k • B.basis k ∈ d.dualSublattice := B.weight_smul_basis_mem k
    have hbi : B.weight i • B.basis i ∈ d.dualSublattice := B.weight_smul_basis_mem i
    by_cases hik : i = k
    · subst hik
      rw [Module.reflection_apply_self, smul_neg]
      exact d.dualSublattice.neg_mem hk_mem
    · rw [B.reflection_mutationReflectionForm_basis_of_ne k hk ε hik, smul_add, hsmul,
        B.weight_mul_posPart_exchangeEntryInt hk ε i, mul_comm, ← smul_smul,
        Nat.cast_smul_eq_nsmul ℤ]
      exact d.dualSublattice.add_mem hbi (d.dualSublattice.smul_mem _ hk_mem)
  · rw [← B.span_dualSublattice, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hk_mem : B.weight k • (-B.basis k) ∈ Submodule.span ℤ (Set.range fun j ↦
        B.weight j •
          (B.basis.map (Module.reflection (B.mutationReflectionForm_self k hk ε))) j) := by
      refine Submodule.subset_span ⟨k, ?_⟩
      simp [Module.Basis.map_apply]
    by_cases hik : i = k
    · subst hik
      rw [smul_neg] at hk_mem
      simpa using Submodule.neg_mem _ hk_mem
    · have hbi : B.weight i •
          (B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k) ∈
          Submodule.span ℤ (Set.range fun j ↦
            B.weight j •
              (B.basis.map (Module.reflection (B.mutationReflectionForm_self k hk ε))) j) := by
        refine Submodule.subset_span ⟨i, ?_⟩
        dsimp only
        rw [Module.Basis.map_apply, B.reflection_mutationReflectionForm_basis_of_ne k hk ε hik]
      rw [smul_add, hsmul, B.weight_mul_posPart_exchangeEntryInt hk ε i, mul_comm, ← smul_smul,
        Nat.cast_smul_eq_nsmul ℤ] at hbi
      have hadd := Submodule.add_mem _ hbi
        (Submodule.smul_mem _ (-(ε : ℤ) * B.exchangeEntryInt k i (Or.inl hk))⁺ hk_mem)
      simpa [smul_neg, add_assoc] using hadd

/-- Signed mutation of an adapted basis at an unfrozen direction `k` with sign `ε ∈ {1, -1}`:
`e'_k = -e_k` and `e'_i = e_i + [ε ε_{ik}]₊ e_k` for `i ≠ k`, retaining `I_uf` and weights. -/
def mutate (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    d.AdaptedBasis I where
  basis := B.basis.map (Module.reflection (B.mutationReflectionForm_self k hk ε))
  unfrozenIndex := B.unfrozenIndex
  span_unfrozen := B.mutate_span_unfrozen k hk ε
  weight := B.weight
  weight_pos := B.weight_pos
  span_dualSublattice := B.mutate_span_dualSublattice k hk ε

private theorem mutate_basis (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) :
    (B.mutate k hk ε).basis =
      B.basis.map (Module.reflection (B.mutationReflectionForm_self k hk ε)) :=
  rfl

@[simp]
theorem mutate_unfrozenIndex (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).unfrozenIndex = B.unfrozenIndex :=
  (rfl)

@[simp]
theorem mutate_weight (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).weight = B.weight :=
  (rfl)

@[simp]
theorem mutate_basis_self (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).basis k = -B.basis k := by
  rw [mutate_basis, Module.Basis.map_apply, Module.reflection_apply_self]

theorem mutate_basis_of_ne (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    {i : I} (hi : i ≠ k) :
    (B.mutate k hk ε).basis i =
      B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k := by
  rw [mutate_basis, Module.Basis.map_apply]
  exact B.reflection_mutationReflectionForm_basis_of_ne k hk ε hi

/-- Mutating an adapted basis negates the pivot vector in `B.unfrozenBasis`. -/
theorem mutate_unfrozenBasis_self (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) :
    ((B.mutate k hk ε).unfrozenBasis ⟨k, by simpa using hk⟩ : N) =
      -(B.unfrozenBasis ⟨k, hk⟩ : N) := by
  simp

/-- Away from the pivot, `unfrozenBasis` mutates by the signed exchange formula restricted to
unfrozen vectors. -/
theorem mutate_unfrozenBasis_of_ne (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) {i : I} (hi : i ∈ B.unfrozenIndex) (hik : i ≠ k) :
    ((B.mutate k hk ε).unfrozenBasis ⟨i, by simpa using hi⟩ : N) =
      (B.unfrozenBasis ⟨i, hi⟩ : N) + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ •
        (B.unfrozenBasis ⟨k, hk⟩ : N) := by
  simp [B.mutate_basis_of_ne k hk ε hik]

@[simp]
theorem exchangeEntry_mutate_self_right (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) (i : I) :
    (B.mutate k hk ε).exchangeEntry i k = -B.exchangeEntry i k := by
  by_cases hi : i = k
  · subst hi; simp
  · simp [exchangeEntry_def, B.mutate_basis_of_ne k hk ε hi]

@[simp]
theorem exchangeEntry_mutate_self_left (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) (j : I) :
    (B.mutate k hk ε).exchangeEntry k j = -B.exchangeEntry k j := by
  rw [exchangeEntry_def, exchangeEntry_def, mutate_basis_self, mutate_weight, map_neg,
    LinearMap.neg_apply, neg_mul]
  by_cases hj : j = k
  · subst hj; simp
  · rw [B.mutate_basis_of_ne k hk ε hj, map_add, map_zsmul, d.form_self, smul_zero, add_zero]

@[simp]
theorem exchangeEntryInt_mutate_self_right (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (i : I)
    (h : i ∈ (B.mutate k hk ε).unfrozenIndex ∨ k ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).exchangeEntryInt i k h = -B.exchangeEntryInt i k (Or.inr hk) := by
  apply Int.cast_injective (α := ℚ)
  simp

@[simp]
theorem exchangeEntryInt_mutate_self_left (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (j : I)
    (h : k ∈ (B.mutate k hk ε).unfrozenIndex ∨ j ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).exchangeEntryInt k j h = -B.exchangeEntryInt k j (Or.inl hk) := by
  apply Int.cast_injective (α := ℚ)
  simp

/-- Opposite-sign mutations of an adapted basis are mutually inverse. -/
@[simp]
theorem mutate_mutate_neg (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    (hk' : k ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).mutate k hk' (-ε) = B := by
  ext i
  by_cases hi : i = k
  · subst hi
    simp
  · rw [(B.mutate k hk ε).mutate_basis_of_ne k hk' (-ε) hi,
      B.mutate_basis_of_ne k hk ε hi]
    simp [smul_neg, add_assoc]

/-- Forgetting the frozen basis vectors intertwines adapted-basis mutation with lattice-seed
mutation via the identity datum equivalence and `Set.equivOfEq` on unfrozen indices. -/
def toLatticeSeedMutateIso (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).toLatticeSeed.Iso (B.toLatticeSeed.mutation ⟨k, hk⟩ ε) where
  datumEquiv := SkewLatticeDatum.Equiv.refl d
  relabel := Set.equivOfEq (B.mutate_unfrozenIndex k hk ε)
  apply_vec i := by
    by_cases hi : i.val = k
    · have hrelabel : Set.equivOfEq (B.mutate_unfrozenIndex k hk ε) i = ⟨k, hk⟩ :=
        Subtype.ext hi
      rw [SkewLatticeDatum.Equiv.refl_apply, hrelabel, toLatticeSeed_vec, unfrozenBasis_apply,
        hi, B.mutate_basis_self, LatticeSeed.mutation_vec_self]
      simp
    · have hne : Set.equivOfEq (B.mutate_unfrozenIndex k hk ε) i ≠ ⟨k, hk⟩ :=
        fun h ↦ hi (congrArg Subtype.val h)
      rw [SkewLatticeDatum.Equiv.refl_apply, toLatticeSeed_vec, unfrozenBasis_apply,
        B.mutate_basis_of_ne k hk ε hi, LatticeSeed.mutation_vec_of_ne _ _ _ hne]
      simp [Set.equivOfEq_apply]
  weight_relabel i := by
    simp [Set.equivOfEq_apply]

@[simp]
theorem toLatticeSeedMutateIso_datumEquiv (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.toLatticeSeedMutateIso k hk ε).datumEquiv = SkewLatticeDatum.Equiv.refl d :=
  (rfl)

@[simp]
theorem toLatticeSeedMutateIso_relabel (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.toLatticeSeedMutateIso k hk ε).relabel = Set.equivOfEq (B.mutate_unfrozenIndex k hk ε) :=
  (rfl)

/-- Mutating twice with the same sign equals transporting the adapted basis along the pivot
transvection automorphism. -/
theorem mutate_mutate_self (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    (hk' : k ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).mutate k hk' ε =
      B.map (d.transvection ⟨B.basis k, (B.basis_mem_unfrozen_iff k).mpr hk⟩
        ((ε : ℤ) * B.weight k) (B.mul_weight_smul_basis_mem ε k)) := by
  ext i
  rw [map_basis_apply]
  by_cases hi : i = k
  · subst hi
    simp only [mutate_basis_self, B.mutate_basis_self, neg_neg]
    exact (d.transvection_apply_self ⟨B.basis i, (B.basis_mem_unfrozen_iff i).mpr hk⟩ _ _).symm
  · have ha : (((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk) : ℤ) : ℚ) =
        (((ε : ℤ) * B.weight k : ℤ) : ℚ) * d.form (B.basis i) (B.basis k) := by
      push_cast
      rw [B.intCast_exchangeEntryInt i k (Or.inr hk), exchangeEntry_def]
      ring
    rw [d.transvection_apply_of_intCast_eq _ _ _ _ ha,
      (B.mutate k hk ε).mutate_basis_of_ne k hk' ε hi,
      B.mutate_basis_of_ne k hk ε hi, B.exchangeEntryInt_mutate_self_right k hk ε i _,
      B.mutate_basis_self, mul_neg, smul_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul]
    simpa [negPart_def] using congrArg (fun c : ℤ ↦ B.basis i + c • B.basis k)
      (posPart_sub_negPart ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk)))

/-- Transporting along a skew lattice equivalence commutes with signed mutation. -/
theorem mutate_map (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) (hk' : k ∈ (B.map e).unfrozenIndex) :
    (B.map e).mutate k hk' ε = (B.mutate k hk ε).map e := by
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · rw [(B.map e).mutate_basis_of_ne k hk' ε hi, map_basis_apply, map_basis_apply,
      map_basis_apply, B.mutate_basis_of_ne k hk ε hi]
    simp [map_add]

/-- Relabelling the index set commutes with signed mutation. -/
theorem mutate_reindex {I' : Type*} [DecidableEq I'] (B : d.AdaptedBasis I) (e : I ≃ I')
    (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    (hk' : e k ∈ (B.reindex e).unfrozenIndex) :
    (B.reindex e).mutate (e k) hk' ε = (B.mutate k hk ε).reindex e := by
  ext i
  by_cases hi : i = e k
  · subst hi; simp
  · have hsymm : e.symm i ≠ k := fun h ↦ hi (by simpa [h] using (e.apply_symm_apply i).symm)
    rw [(B.reindex e).mutate_basis_of_ne _ hk' ε hi, reindex_basis_apply, reindex_basis_apply,
      reindex_basis_apply, B.mutate_basis_of_ne k hk ε hsymm]
    simp

/-- Apply a list of signed mutations at unfrozen directions in reading order. -/
def mutateWord (B : d.AdaptedBasis I) :
    (w : List (I × ℤˣ)) → (∀ p ∈ w, p.1 ∈ B.unfrozenIndex) → d.AdaptedBasis I
  | [], _ => B
  | (k, ε) :: w, hw =>
    (B.mutate k (hw (k, ε) (by simp)) ε).mutateWord w fun p hp ↦ by
      simpa using hw p (by simp [hp])

@[simp]
theorem mutateWord_nil (B : d.AdaptedBasis I)
    (hw : ∀ p ∈ ([] : List (I × ℤˣ)), p.1 ∈ B.unfrozenIndex) :
    B.mutateWord [] hw = B :=
  (rfl)

@[simp]
theorem mutateWord_cons (B : d.AdaptedBasis I) (k : I) (ε : ℤˣ) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ (k, ε) :: w, p.1 ∈ B.unfrozenIndex) :
    B.mutateWord ((k, ε) :: w) hw =
      (B.mutate k (hw (k, ε) (by simp)) ε).mutateWord w fun p hp ↦ by
        simpa using hw p (by simp [hp]) :=
  (rfl)

@[simp]
theorem mutateWord_unfrozenIndex (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.mutateWord w hw).unfrozenIndex = B.unfrozenIndex := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    rw [mutateWord_cons, ih, B.mutate_unfrozenIndex]

@[simp]
theorem mutateWord_weight (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.mutateWord w hw).weight = B.weight := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    rw [mutateWord_cons, ih, B.mutate_weight]

theorem mutateWord_append (B : d.AdaptedBasis I) (u v : List (I × ℤˣ))
    (hu : ∀ p ∈ u, p.1 ∈ B.unfrozenIndex)
    (hv : ∀ p ∈ v, p.1 ∈ (B.mutateWord u hu).unfrozenIndex) :
    B.mutateWord (u ++ v) (fun p hp ↦ by
      rcases List.mem_append.mp hp with h | h
      · exact hu p h
      · simpa only [mutateWord_unfrozenIndex] using hv p h) =
      (B.mutateWord u hu).mutateWord v hv := by
  induction u generalizing B with
  | nil => rfl
  | cons p u ih =>
    rcases p with ⟨k, ε⟩
    simp only [List.cons_append, mutateWord_cons]
    exact ih (B.mutate k (hu (k, ε) (by simp)) ε) _ _

/-- Reversing a signed mutation word and negating every sign inverts its action. -/
theorem mutateWord_reverse_neg (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.mutateWord w hw).mutateWord (w.reverse.map fun p ↦ (p.1, -p.2)) (fun p hp ↦ by
      simp only [List.mem_map, List.mem_reverse] at hp
      rcases hp with ⟨q, hq, rfl⟩
      simpa only [mutateWord_unfrozenIndex] using hw q hq) = B := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, mutateWord_cons]
    rw [mutateWord_append]
    · simp only [ih, mutateWord_cons, mutateWord_nil, B.mutate_mutate_neg]
    · intro q hq
      simp only [List.mem_map, List.mem_reverse] at hq
      rcases hq with ⟨r, hr, rfl⟩
      simpa only [mutateWord_unfrozenIndex, mutate_unfrozenIndex] using hw r (by simp [hr])
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [mutateWord_unfrozenIndex, mutate_unfrozenIndex]
      exact hw (k, ε) (by simp)

/-- Congruence for `mutateWord` under equality of the starting adapted basis. -/
theorem mutateWord_congr {B₁ B₂ : d.AdaptedBasis I} (h : B₁ = B₂) (w : List (I × ℤˣ))
    (hw₁ : ∀ p ∈ w, p.1 ∈ B₁.unfrozenIndex) (hw₂ : ∀ p ∈ w, p.1 ∈ B₂.unfrozenIndex) :
    B₁.mutateWord w hw₁ = B₂.mutateWord w hw₂ := by
  subst h
  rfl

/-- Transporting along a skew lattice equivalence commutes with signed mutation words. -/
theorem mutateWord_map (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.map e).mutateWord w (fun p hp ↦ by simpa using hw p hp) =
      (B.mutateWord w hw).map e := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    simp only [mutateWord_cons]
    refine (mutateWord_congr (B.mutate_map e k (hw (k, ε) (by simp)) ε _) w _
      (fun p hp ↦ by simpa using hw p (by simp [hp]))).trans ?_
    exact ih (B.mutate k (hw (k, ε) (by simp)) ε) _

/-- Index relabelling commutes with signed mutation words. -/
theorem mutateWord_reindex {I' : Type*} [DecidableEq I'] (B : d.AdaptedBasis I) (e : I ≃ I')
    (w : List (I × ℤˣ)) (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.reindex e).mutateWord (w.map fun p ↦ (e p.1, p.2)) (fun p hp ↦ by
      simp only [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact (B.mem_reindex_unfrozenIndex_iff e (e q.1)).mpr (by simpa using hw q hq)) =
      (B.mutateWord w hw).reindex e := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    simp only [List.map_cons, mutateWord_cons]
    refine (mutateWord_congr (B.mutate_reindex e k (hw (k, ε) (by simp)) ε _) _ _
      (fun p hp ↦ by
        simp only [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        simpa [Equiv.image_eq_preimage_symm] using hw q (by simp [hq]))).trans ?_
    exact ih (B.mutate k (hw (k, ε) (by simp)) ε) _

end Mutate

end AdaptedBasis

end TauCeti.SkewLatticeDatum
