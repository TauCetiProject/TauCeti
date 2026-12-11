/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Lattice.Normalization
public import TauCeti.Algebra.Cluster.ExchangeData.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import TauCeti.Algebra.Cluster.YSeed.Geometric
public import Mathlib.Algebra.GCDMonoid.Finset

import Mathlib.Tactic.LinearCombination

/-!
# Matrix and coefficient transport from adapted lattice bases to FZ exchange matrices

An adapted basis `B` of a `TauCeti.SkewLatticeDatum` gives an extended integer exchange matrix
`B.latticeToFZ` with rows `I`, columns `I_uf = {i : I // i ∈ B.unfrozenIndex}`, entries
`(B.latticeToFZ)_{ik} = ε_{ki} = {e_k, e_i} d_i`, and symmetrizer `s_k = L / d_k` where
`L = lcm(d_k : k ∈ I_uf)`. Every symmetrizer of the principal block of `B.latticeToFZ` has
`s_k d_k` constant on each connected component of the nonzero-entry graph. Moreover,
`latticeToFZ` is invariant under fixed-data equivalences (`latticeToFZ_map`), weight-gcd
normalization (`latticeToFZ_divDualSublattice`), and double same-sign mutation
(`latticeToFZ_mutate_mutate_self`). Along any word of signed mutations, `latticeToFZ` intertwines
signed adapted-basis mutation with Fomin–Zelevinsky matrix mutation (`latticeToFZ_mutateWord`),
binary exchange-data mutation (`binary_latticeToFZ_mutateWord`), and geometric tropical
`YSeed` mutation (`toTropicalYSeed_mutateWord`). Every adapted basis `B` also identifies its fixed
data with a free lattice model on `I → ℤ` via `AdaptedBasis.equivFreeModel`.

## References

* M. Gross, P. Hacking, and S. Keel, *Birational geometry of cluster algebras*,
  Algebraic Geometry 2 (2015), §2.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1 and Appendix B.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.SkewLatticeDatum.AdaptedBasis

section LatticeToFZ

variable {N N₁ N₂ : Type*}
  [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  {d : SkewLatticeDatum N} {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
  {I I' : Type*}

private theorem univ_lcm_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℕ) :
    (Finset.univ : Finset β).lcm f = (Finset.univ : Finset α).lcm (f ∘ e) := by
  simp only [← Finset.map_univ_equiv e, Finset.lcm_def, Finset.map_val, Multiset.map_map,
    Function.comp_apply, Equiv.coe_toEmbedding]

private theorem subtype_setEquivOfEq {I : Type*} {s t : Set I} (h : s = t) (x : s) :
    (_root_.Equiv.refl I) ((Function.Embedding.subtype (· ∈ s)) x) =
      (Function.Embedding.subtype (· ∈ t)) (Set.equivOfEq h x) := by
  simp [Set.equivOfEq_apply]

/-- The least common multiple `L = lcm(d_k : k ∈ I_uf)` of the unfrozen weights of an adapted
basis (`1` when `I_uf` is empty). -/
def weightLcm (B : d.AdaptedBasis I) : ℕ :=
  have := B.finite_index
  letI := Classical.decPred (· ∈ B.unfrozenIndex)
  letI := Fintype.ofFinite B.unfrozenIndex
  Finset.univ.lcm fun k : B.unfrozenIndex ↦ B.weight k.val

theorem weightLcm_pos (B : d.AdaptedBasis I) : 0 < B.weightLcm := by
  have := B.finite_index
  let := Classical.decPred (· ∈ B.unfrozenIndex)
  let := Fintype.ofFinite B.unfrozenIndex
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  rw [weightLcm, Finset.lcm_eq_zero_iff] at h
  obtain ⟨k, -, hk⟩ := h
  exact (B.weight_pos k.val).ne' hk

theorem weight_dvd_weightLcm (B : d.AdaptedBasis I) (k : B.unfrozenIndex) :
    B.weight k.val ∣ B.weightLcm := by
  have := B.finite_index
  let := Classical.decPred (· ∈ B.unfrozenIndex)
  let := Fintype.ofFinite B.unfrozenIndex
  exact Finset.dvd_lcm (Finset.mem_univ k)

theorem weightLcm_eq_one_of_isEmpty (B : d.AdaptedBasis I) (h : IsEmpty B.unfrozenIndex) :
    B.weightLcm = 1 := by
  have := B.finite_index
  let := Classical.decPred (· ∈ B.unfrozenIndex)
  let := Fintype.ofFinite B.unfrozenIndex
  simp [weightLcm]

theorem weightLcm_eq_lcm (B : d.AdaptedBasis I) [Fintype B.unfrozenIndex] :
    B.weightLcm = Finset.univ.lcm fun k : B.unfrozenIndex ↦ B.weight k.val := by
  simp only [weightLcm]
  congr
  exact Subsingleton.elim _ _

/-- The extended Fomin–Zelevinsky exchange matrix `(B.latticeToFZ)_{ik} = ε_{ki} = {e_k, e_i} d_i`
attached to an adapted basis `B`, with canonical symmetrizer `s_k = L / d_k`. -/
def latticeToFZ (B : d.AdaptedBasis I) :
    ExchangeMatrix (Function.Embedding.subtype (· ∈ B.unfrozenIndex)) where
  matrix := Matrix.of fun i k ↦ B.exchangeEntryInt k.val i (Or.inl k.property)
  symmetrizer k := (B.weightLcm / B.weight k.val : ℕ)
  isSkewSymmetrizer :=
    { pos k := Int.natCast_pos.mpr (Nat.div_pos
        (Nat.le_of_dvd B.weightLcm_pos (B.weight_dvd_weightLcm k)) (B.weight_pos k.val))
      mul_apply j k := by
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Function.Embedding.subtype_apply,
          id_eq]
        have hskew := B.exchangeEntryInt_mul_weight (i := k.val) (j := j.val) (Or.inl k.property)
        have hwk : (B.weight k.val : ℤ) ≠ 0 :=
          Int.natCast_ne_zero.mpr (B.weight_pos k.val).ne'
        have h1 : ((B.weightLcm / B.weight j.val : ℕ) : ℤ) * (B.weight j.val : ℤ) =
            B.weightLcm := by exact_mod_cast Nat.div_mul_cancel (B.weight_dvd_weightLcm j)
        have h2 : ((B.weightLcm / B.weight k.val : ℕ) : ℤ) * (B.weight k.val : ℤ) =
            B.weightLcm := by exact_mod_cast Nat.div_mul_cancel (B.weight_dvd_weightLcm k)
        apply Int.eq_of_mul_eq_mul_right hwk
        linear_combination
          ((B.weightLcm / B.weight j.val : ℕ) : ℤ) * hskew +
            (B.exchangeEntryInt j.val k.val (Or.inl j.property)) * (h2 - h1) }

@[simp]
theorem latticeToFZ_matrix (B : d.AdaptedBasis I) (i : I) (k : B.unfrozenIndex) :
    B.latticeToFZ.matrix i k = B.exchangeEntryInt k.val i (Or.inl k.property) :=
  (rfl)

theorem latticeToFZ_matrix_eq_skewMap (B : d.AdaptedBasis I) (i : I) (k : B.unfrozenIndex) :
    B.latticeToFZ.matrix i k =
      d.skewMap ⟨B.basis k.val, (B.basis_mem_unfrozen_iff k.val).mpr k.property⟩
        (B.dualSublatticeBasis i) :=
  B.exchangeEntryInt_eq_skewMap k.property i

theorem latticeToFZ_matrix_eq_neg_directedNormal (B : d.AdaptedBasis I) (i : I)
    (k : B.unfrozenIndex) :
    B.latticeToFZ.matrix i k =
      -(d.directedNormal ⟨B.basis k.val, (B.basis_mem_unfrozen_iff k.val).mpr k.property⟩
        (B.dualSublatticeBasis i)) :=
  B.exchangeEntryInt_eq_neg_directedNormal k.property i

theorem latticeToFZ_symmetrizer (B : d.AdaptedBasis I) (k : B.unfrozenIndex) :
    B.latticeToFZ.symmetrizer k = ((B.weightLcm / B.weight k.val : ℕ) : ℤ) :=
  (rfl)

/-- Every skew-symmetrizer `s` of the principal block of `B.latticeToFZ` has `s k * d_k` constant
on each connected component of the nonzero-entry graph. -/
theorem symmetrizer_mul_weight_eq_of_reachable (B : d.AdaptedBasis I)
    {s : B.unfrozenIndex → ℤ} (hs : B.latticeToFZ.principal.matrix.IsSkewSymmetrizer s)
    {j k : B.unfrozenIndex}
    (hjk : (SimpleGraph.fromRel fun a b ↦ B.latticeToFZ.principal.matrix a b ≠ 0).Reachable j k) :
    s j * (B.weight j.val : ℤ) = s k * (B.weight k.val : ℤ) := by
  have hopp : ∀ a b : B.unfrozenIndex,
      (B.latticeToFZ.principal.matrix a b : ℚ) * (B.weight b.val : ℚ) =
        -((B.latticeToFZ.principal.matrix b a : ℚ) * (B.weight a.val : ℚ)) := fun a b ↦ by
    simp only [ExchangeMatrix.principal_matrix, Matrix.submatrix_apply,
      Function.Embedding.subtype_apply, id_eq, latticeToFZ_matrix]
    exact_mod_cast B.exchangeEntryInt_mul_weight (i := b.val) (j := a.val) (Or.inl b.property)
  exact Int.cast_injective (α := ℚ) <| by
    push_cast
    exact hs.intCast_mul_eq_intCast_mul_of_reachable hopp hjk

/-- The product `s k * d_k` for any symmetrizer `s` of `B.latticeToFZ.principal` descends to the
connected components of the nonzero-entry graph. -/
theorem exists_forall_connectedComponentMk_eq_symmetrizer_mul_weight (B : d.AdaptedBasis I)
    {s : B.unfrozenIndex → ℤ} (hs : B.latticeToFZ.principal.matrix.IsSkewSymmetrizer s) :
    ∃ c : (SimpleGraph.fromRel
        fun a b : B.unfrozenIndex ↦ B.latticeToFZ.principal.matrix a b ≠ 0).ConnectedComponent → ℤ,
      ∀ k, c ((SimpleGraph.fromRel
          fun a b : B.unfrozenIndex ↦
            B.latticeToFZ.principal.matrix a b ≠ 0).connectedComponentMk k) =
        s k * (B.weight k.val : ℤ) :=
  ⟨SimpleGraph.ConnectedComponent.lift (fun k ↦ s k * (B.weight k.val : ℤ))
    (fun _ _ p _ ↦ B.symmetrizer_mul_weight_eq_of_reachable hs p.reachable),
    fun _ ↦ by simp⟩

@[simp]
theorem weightLcm_map (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) :
    (B.map e).weightLcm = B.weightLcm := by
  have := B.finite_index
  let := Classical.decPred (· ∈ B.unfrozenIndex)
  let := Fintype.ofFinite B.unfrozenIndex
  let := Classical.decPred (· ∈ (B.map e).unfrozenIndex)
  let := Fintype.ofFinite (B.map e).unfrozenIndex
  simp only [weightLcm]
  rw [univ_lcm_equiv (Set.equivOfEq (B.map_unfrozenIndex e)).symm]
  refine Finset.lcm_congr rfl fun k _ ↦ ?_
  simp

/-- `latticeToFZ` is invariant under equivalences of fixed lattice data. -/
theorem latticeToFZ_map (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) :
    ExchangeMatrix.reindex (_root_.Equiv.refl I)
        (Set.equivOfEq (B.map_unfrozenIndex e)) (fun _ ↦ by simp) (B.map e).latticeToFZ =
      B.latticeToFZ := by
  ext : 1
  · ext i k
    simp [B.exchangeEntryInt_map e k.val i]
  · ext k
    simp [latticeToFZ_symmetrizer]

theorem weightLcm_divDualSublattice (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) (hne : B.unfrozenIndex.Nonempty) :
    (B.divDualSublattice g hg hdvd).weightLcm = B.weightLcm / g := by
  have := B.finite_index
  let := Classical.decPred (· ∈ B.unfrozenIndex)
  let := Fintype.ofFinite B.unfrozenIndex
  let := Classical.decPred (· ∈ (B.divDualSublattice g hg hdvd).unfrozenIndex)
  let := Fintype.ofFinite (B.divDualSublattice g hg hdvd).unfrozenIndex
  have hdvdL : g ∣ B.weightLcm := by
    obtain ⟨k, hk⟩ := hne
    exact (hdvd k).trans (B.weight_dvd_weightLcm ⟨k, hk⟩)
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun k _ ↦ ?_
    rw [divDualSublattice_weight, Nat.div_dvd_iff_dvd_mul (hdvd k.val) hg,
      Nat.mul_div_cancel' hdvdL]
    exact B.weight_dvd_weightLcm
      ⟨k.val, B.divDualSublattice_unfrozenIndex g hg hdvd ▸ k.property⟩
  · rw [Nat.div_dvd_iff_dvd_mul hdvdL hg]
    refine Finset.lcm_dvd fun k _ ↦ ?_
    have hk' := (B.divDualSublattice g hg hdvd).weight_dvd_weightLcm
      ⟨k.val, (B.divDualSublattice_unfrozenIndex g hg hdvd).symm ▸ k.property⟩
    rw [divDualSublattice_weight] at hk'
    rw [← Nat.mul_div_cancel' (hdvd k.val)]
    exact Nat.mul_dvd_mul_left g hk'

/-- `latticeToFZ` is invariant under weight-gcd normalization of fixed data. -/
theorem latticeToFZ_divDualSublattice (B : d.AdaptedBasis I) (g : ℕ) (hg : 0 < g)
    (hdvd : ∀ i, g ∣ B.weight i) :
    ExchangeMatrix.reindex (_root_.Equiv.refl I)
        (Set.equivOfEq (B.divDualSublattice_unfrozenIndex g hg hdvd)) (fun _ ↦ by simp)
        (B.divDualSublattice g hg hdvd).latticeToFZ =
      B.latticeToFZ := by
  ext : 1
  · ext i k
    simp [Set.equivOfEq_symm_apply, B.exchangeEntryInt_divDualSublattice g hg hdvd]
  · ext k
    simp only [ExchangeMatrix.reindex_symmetrizer, Function.comp_apply,
      Set.equivOfEq_symm_apply, latticeToFZ_symmetrizer, divDualSublattice_weight]
    have hL := B.weightLcm_divDualSublattice g hg hdvd ⟨k.val, k.property⟩
    rw [hL, Nat.div_div_eq_div_mul, Nat.mul_div_cancel' (hdvd k.val)]

@[simp]
theorem weightLcm_mutate [DecidableEq I] (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).weightLcm = B.weightLcm := by
  have := B.finite_index
  let := Classical.decPred (· ∈ B.unfrozenIndex)
  let := Fintype.ofFinite B.unfrozenIndex
  let := Classical.decPred (· ∈ (B.mutate k hk ε).unfrozenIndex)
  let := Fintype.ofFinite (B.mutate k hk ε).unfrozenIndex
  simp only [weightLcm]
  rw [univ_lcm_equiv (Set.equivOfEq (B.mutate_unfrozenIndex k hk ε)).symm]
  refine Finset.lcm_congr rfl fun j _ ↦ ?_
  simp

/-- `latticeToFZ` is invariant under mutating twice with the same sign (`latticeToFZ(μ_k^± μ_k^± s)
= latticeToFZ(s)`). -/
theorem latticeToFZ_mutate_mutate_self [DecidableEq I] (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (hk' : k ∈ (B.mutate k hk ε).unfrozenIndex) :
    ExchangeMatrix.reindex (_root_.Equiv.refl I)
        (Set.equivOfEq ((B.mutate k hk ε).mutate_unfrozenIndex k hk' ε |>.trans
          (B.mutate_unfrozenIndex k hk ε))) (fun _ ↦ by simp)
        (((B.mutate k hk ε).mutate k hk' ε).latticeToFZ) =
      B.latticeToFZ := by
  ext : 1
  · ext i j
    simp only [ExchangeMatrix.reindex_matrix, Matrix.submatrix_apply, _root_.Equiv.refl_symm,
      _root_.Equiv.refl_apply, Set.equivOfEq_symm_apply, latticeToFZ_matrix]
    apply Int.cast_injective (α := ℚ)
    simp [B.mutate_mutate_self k hk ε hk']
  · ext j
    simp [Set.equivOfEq_symm_apply, latticeToFZ_symmetrizer]

/-- `latticeToFZ` commutes with index relabelling. -/
theorem latticeToFZ_reindex (B : d.AdaptedBasis I) (e : I ≃ I') :
    (B.reindex e).latticeToFZ =
      ExchangeMatrix.reindex e
        (_root_.Equiv.subtypeEquiv e (fun i ↦ by
          rw [B.mem_reindex_unfrozenIndex_iff, e.symm_apply_apply]))
        (fun _ ↦ by simp) B.latticeToFZ := by
  have hL : (B.reindex e).weightLcm = B.weightLcm := by
    have := B.finite_index
    have := (B.reindex e).finite_index
    let := Classical.decPred (· ∈ B.unfrozenIndex)
    let := Fintype.ofFinite B.unfrozenIndex
    let := Classical.decPred (· ∈ (B.reindex e).unfrozenIndex)
    let := Fintype.ofFinite (B.reindex e).unfrozenIndex
    let euf : B.unfrozenIndex ≃ (B.reindex e).unfrozenIndex :=
      _root_.Equiv.subtypeEquiv e fun i ↦ by
        rw [B.mem_reindex_unfrozenIndex_iff, e.symm_apply_apply]
    simp only [weightLcm]
    rw [univ_lcm_equiv euf.symm]
    refine Finset.lcm_congr rfl fun k _ ↦ ?_
    simp [euf]
  ext : 1
  · ext i k
    simp [Matrix.submatrix_apply, exchangeEntryInt_reindex]
  · ext k
    simp [latticeToFZ_symmetrizer, hL]

private theorem exchangeEntryInt_mutate_of_ne [DecidableEq I] (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) {i : I} {j : B.unfrozenIndex}
    (hi : i ≠ k) (hj : j.val ≠ k) (hj_mut : j.val ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).exchangeEntryInt j.val i (Or.inl hj_mut) =
      B.exchangeEntryInt j.val i (Or.inl j.property) +
        (B.exchangeEntryInt k i (Or.inl hk))⁺ *
          (B.exchangeEntryInt j.val k (Or.inl j.property))⁺ -
        (B.exchangeEntryInt k i (Or.inl hk))⁻ *
          (B.exchangeEntryInt j.val k (Or.inl j.property))⁻ := by
  apply Int.cast_injective (α := ℚ)
  rw [(B.mutate k hk ε).intCast_exchangeEntryInt j.val i (Or.inl hj_mut), exchangeEntry_def,
    B.mutate_basis_of_ne k hk ε hj,
    B.mutate_basis_of_ne k hk ε hi,
    mutate_weight]
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, d.form_self,
    smul_zero, add_zero, zsmul_eq_mul]
  rw [add_mul, add_mul, ← exchangeEntry_def,
    ← B.intCast_exchangeEntryInt j.val i (Or.inl j.property),
    mul_assoc _ ((d.form (B.basis k)) (B.basis i)),
    ← exchangeEntry_def, ← B.intCast_exchangeEntryInt k i (Or.inl hk)]
  have hbi : ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ *
      (d.form (B.basis j.val) (B.basis k) * (B.weight i : ℚ)) =
      ((-(ε : ℤ) * B.exchangeEntryInt k i (Or.inl hk))⁺ : ℤ) *
        (B.exchangeEntryInt j.val k (Or.inl j.property) : ℚ) := by
    have hq : (((B.weight i : ℤ) *
        ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ : ℤ) : ℚ) =
        (((B.weight k : ℤ) *
          (-(ε : ℤ) * B.exchangeEntryInt k i (Or.inl hk))⁺ : ℤ) : ℚ) := by
      exact_mod_cast B.weight_mul_posPart_exchangeEntryInt hk ε i
    push_cast at hq
    rw [B.intCast_exchangeEntryInt j.val k (Or.inl j.property), exchangeEntry_def]
    linear_combination d.form (B.basis j.val) (B.basis k) * hq
  rw [mul_assoc _ (d.form (B.basis j.val) (B.basis k)) (B.weight i : ℚ), hbi]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, one_mul, neg_one_mul]
    norm_cast
    rw [posPart_neg]
    have hx := posPart_sub_negPart (B.exchangeEntryInt j.val k (Or.inl j.property))
    have hy := posPart_sub_negPart (B.exchangeEntryInt k i (Or.inl hk))
    linear_combination -((B.exchangeEntryInt j.val k (Or.inl j.property))⁺ * hy +
      (B.exchangeEntryInt k i (Or.inl hk))⁻ * hx)
  · simp only [Units.val_neg, Units.val_one, neg_one_mul, neg_neg, one_mul]
    norm_cast
    rw [posPart_neg]
    have hx := posPart_sub_negPart (B.exchangeEntryInt j.val k (Or.inl j.property))
    have hy := posPart_sub_negPart (B.exchangeEntryInt k i (Or.inl hk))
    linear_combination -((B.exchangeEntryInt j.val k (Or.inl j.property))⁻ * hy +
      (B.exchangeEntryInt k i (Or.inl hk))⁺ * hx)

/-- Signed mutation of an adapted basis sends `latticeToFZ` to Fomin–Zelevinsky matrix mutation
at the same unfrozen direction, independently of the sign `ε`. -/
theorem latticeToFZ_mutate [DecidableEq I] (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    ExchangeMatrix.reindex (_root_.Equiv.refl I)
        (Set.equivOfEq (B.mutate_unfrozenIndex k hk ε)) (fun _ ↦ by simp)
        (B.mutate k hk ε).latticeToFZ =
      B.latticeToFZ.mutation ⟨k, hk⟩ := by
  classical
  ext : 1
  · ext i j
    simp only [ExchangeMatrix.reindex_matrix, Matrix.submatrix_apply, _root_.Equiv.refl_symm,
      _root_.Equiv.refl_apply, Set.equivOfEq_symm_apply, latticeToFZ_matrix,
      ExchangeMatrix.mutation_matrix]
    by_cases hi : i = k
    · subst i
      rw [B.exchangeEntryInt_mutate_self_right k hk ε j.val _]
      exact (matrixMutation_apply_row (row := Function.Embedding.subtype (· ∈ B.unfrozenIndex))
        (B := B.latticeToFZ.matrix) (k := ⟨k, hk⟩) j).symm
    · by_cases hj : j.val = k
      · have hj' : j = ⟨k, hk⟩ := Subtype.ext hj
        subst hj'
        rw [B.exchangeEntryInt_mutate_self_left k hk ε i _]
        exact (matrixMutation_apply_col (row := Function.Embedding.subtype (· ∈ B.unfrozenIndex))
          (B := B.latticeToFZ.matrix) (k := ⟨k, hk⟩) i).symm
      · have hj' : j ≠ ⟨k, hk⟩ := fun h ↦ hj (congrArg Subtype.val h)
        rw [B.exchangeEntryInt_mutate_of_ne k hk ε hi hj (by simp [j.property]),
          matrixMutation_apply_of_ne (row := Function.Embedding.subtype (· ∈ B.unfrozenIndex))
            (by simpa using hi) hj']
        rfl
  · ext j
    simp [Set.equivOfEq_symm_apply, latticeToFZ_symmetrizer]

private theorem latticeToFZ_mutateWord_cons [DecidableEq I] (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ (k, ε) :: w, p.1 ∈ B.unfrozenIndex)
    (hw' : ∀ q ∈ w, q.1 ∈ (B.mutate k hk ε).unfrozenIndex) :
    ExchangeMatrix.reindex (row' := Function.Embedding.subtype (· ∈ B.unfrozenIndex))
        (_root_.Equiv.refl I)
        (Set.equivOfEq (B.mutateWord_unfrozenIndex ((k, ε) :: w) hw))
        (subtype_setEquivOfEq (B.mutateWord_unfrozenIndex ((k, ε) :: w) hw))
        (B.mutateWord ((k, ε) :: w) hw).latticeToFZ =
      ExchangeMatrix.reindex (row' := Function.Embedding.subtype (· ∈ B.unfrozenIndex))
        (_root_.Equiv.refl I) (Set.equivOfEq (B.mutate_unfrozenIndex k hk ε))
        (subtype_setEquivOfEq (B.mutate_unfrozenIndex k hk ε))
        (ExchangeMatrix.reindex
          (row' := Function.Embedding.subtype (· ∈ (B.mutate k hk ε).unfrozenIndex))
          (_root_.Equiv.refl I)
          (Set.equivOfEq ((B.mutate k hk ε).mutateWord_unfrozenIndex w hw'))
          (subtype_setEquivOfEq ((B.mutate k hk ε).mutateWord_unfrozenIndex w hw'))
          ((B.mutate k hk ε).mutateWord w hw').latticeToFZ) := by
  ext : 1
  · ext i j
    simp only [ExchangeMatrix.reindex_matrix, Matrix.submatrix_apply, _root_.Equiv.refl_symm,
      _root_.Equiv.refl_apply, Set.equivOfEq_symm_apply, latticeToFZ_matrix]
    apply Int.cast_injective (α := ℚ)
    simp [B.mutateWord_cons k ε w hw]
  · ext j
    simp only [ExchangeMatrix.reindex_symmetrizer, Function.comp_apply,
      Set.equivOfEq_symm_apply, latticeToFZ_symmetrizer]
    rw [B.mutateWord_cons k ε w hw]

/-- Along any word of signed mutations, `latticeToFZ` intertwines adapted-basis mutation with
Fomin–Zelevinsky matrix mutation. -/
theorem latticeToFZ_mutateWord [DecidableEq I] (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    ExchangeMatrix.reindex (_root_.Equiv.refl I)
        (Set.equivOfEq (B.mutateWord_unfrozenIndex w hw)) (fun _ ↦ by simp)
        (B.mutateWord w hw).latticeToFZ =
      B.latticeToFZ.mutationWord (w.pmap (fun p hp ↦ ⟨p.1, hp⟩) hw) := by
  classical
  induction w generalizing B with
  | nil =>
    ext : 1
    · ext i j
      simp [Set.equivOfEq_symm_apply, mutateWord_nil]
    · ext j
      simp [Set.equivOfEq_symm_apply, latticeToFZ_symmetrizer, mutateWord_nil]
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    have hk : k ∈ B.unfrozenIndex := hw (k, ε) (by simp)
    have hw' : ∀ q ∈ w, q.1 ∈ (B.mutate k hk ε).unfrozenIndex := fun q hq ↦ by
      simpa using hw q (by simp [hq])
    have ihB := ih (B.mutate k hk ε) hw'
    have hreidx := ExchangeMatrix.reindex_mutationWord
      (row' := Function.Embedding.subtype (· ∈ B.unfrozenIndex)) (_root_.Equiv.refl I)
      (Set.equivOfEq (B.mutate_unfrozenIndex k hk ε))
      (subtype_setEquivOfEq (B.mutate_unfrozenIndex k hk ε))
      (B.mutate k hk ε).latticeToFZ (w.pmap (fun q hq ↦ ⟨q.1, hq⟩) hw')
    rw [B.latticeToFZ_mutateWord_cons k hk ε w hw hw', ihB, hreidx, B.latticeToFZ_mutate k hk ε]
    simp only [List.pmap, ExchangeMatrix.mutationWord_cons, List.map_pmap]
    congr 1
    refine List.pmap_congr_left w fun q _ _ _ ↦ ?_
    ext; simp

/-- Binary exchange-data transport along signed mutation words: mutating an adapted basis along
a signed word yields the same binary exchange data as mutating `B.latticeToFZ` along the
underlying direction word. -/
theorem binary_latticeToFZ_mutateWord [DecidableEq I] {𝕂 R : Type*} [CommMonoidWithZero 𝕂]
    [CommSemiring R] {c : CoefficientSystem 𝕂 R} (hc : c.IsNormalized ExchangePolynomial.binary)
    (B : d.AdaptedBasis I) (w : List (I × ℤˣ)) (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    ExchangeData.reindex (_root_.Equiv.refl I)
        (Set.equivOfEq (B.mutateWord_unfrozenIndex w hw)) (fun _ ↦ by simp)
        (ExchangeData.binary (𝕂 := 𝕂) (B.mutateWord w hw).latticeToFZ) =
      (ExchangeData.binary (𝕂 := 𝕂) B.latticeToFZ).mutationWord c
        (w.pmap (fun p hp ↦ ⟨p.1, hp⟩) hw) := by
  rw [ExchangeData.mutationWord_binary hc, ← B.latticeToFZ_mutateWord w hw]
  ext : 1
  · simp
  · funext k
    simp

/-- The geometric-type matrix `I_uf ⊕ (I \ I_uf) × I_uf` associated to an adapted basis `B`. -/
def toGeometricMatrix (B : d.AdaptedBasis I) :
    letI := Classical.decPred (· ∈ B.unfrozenIndex)
    ExchangeMatrix (Function.Embedding.inl :
      B.unfrozenIndex ↪ B.unfrozenIndex ⊕ (B.unfrozenIndexᶜ : Set I)) :=
  letI := Classical.decPred (· ∈ B.unfrozenIndex)
  ExchangeMatrix.reindex (_root_.Equiv.Set.sumCompl B.unfrozenIndex).symm
    (_root_.Equiv.refl B.unfrozenIndex) (fun _ ↦ by simp) B.latticeToFZ

/-- The geometric tropical `YSeed` associated to an adapted basis `B`, with frozen generators
indexed by `B.unfrozenIndexᶜ`. -/
def toTropicalYSeed (B : d.AdaptedBasis I) :
    letI := Classical.decPred (· ∈ B.unfrozenIndex)
    YSeed B.unfrozenIndex (Trop (B.unfrozenIndexᶜ : Set I)) :=
  letI := Classical.decPred (· ∈ B.unfrozenIndex)
  letI : Finite (B.unfrozenIndexᶜ : Set I) :=
    have := B.finite_index
    Subtype.finite
  B.toGeometricMatrix.toTropicalYSeed B.toGeometricMatrix.hasFiniteFrozenColumnSupport_of_finite

/-- Signed mutation words on an adapted basis correspond to tropical `YSeed` mutation words,
identifying the geometric coefficient pattern of `B.latticeToFZ`. -/
theorem toTropicalYSeed_mutateWord [DecidableEq I] (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    letI := Classical.decPred (· ∈ B.unfrozenIndex)
    letI := Classical.decPred (· ∈ (B.mutateWord w hw).unfrozenIndex)
    YSeed.reindex (Set.equivOfEq (B.mutateWord_unfrozenIndex w hw))
        ((B.mutateWord w hw).toTropicalYSeed.map
          (InfTropical.reindex (A := ℤ)
            (Set.equivOfEq
              (congrArg compl (B.mutateWord_unfrozenIndex w hw)))).toCoefficientSemifieldHom) =
      B.toTropicalYSeed.mutationWord (w.pmap (fun p hp ↦ ⟨p.1, hp⟩) hw) := by
  classical
  apply YSeed.toExtendedMatrix_injective
  have hreidx : B.toGeometricMatrix.mutationWord (w.pmap (fun p hp ↦ ⟨p.1, hp⟩) hw) =
      ExchangeMatrix.reindex (_root_.Equiv.Set.sumCompl B.unfrozenIndex).symm
        (_root_.Equiv.refl B.unfrozenIndex) (fun _ ↦ by simp)
        (B.latticeToFZ.mutationWord (w.pmap (fun p hp ↦ ⟨p.1, hp⟩) hw)) := by
    rw [toGeometricMatrix, ExchangeMatrix.reindex_mutationWord]
    simp
  rw [YSeed.toExtendedMatrix_reindex, YSeed.toExtendedMatrix_map_reindex,
    ExchangeMatrix.reindex_reindex, toTropicalYSeed,
    ExchangeMatrix.toExtendedMatrix_toTropicalYSeed, YSeed.toExtendedMatrix_mutationWord,
    toTropicalYSeed, ExchangeMatrix.toExtendedMatrix_toTropicalYSeed, hreidx,
    ← B.latticeToFZ_mutateWord w hw, toGeometricMatrix, ExchangeMatrix.reindex_reindex,
    ExchangeMatrix.reindex_reindex]
  ext : 1
  · ext (i | i) k <;> simp [Matrix.submatrix_apply, Set.equivOfEq_symm_apply]
  · ext k
    simp [Set.equivOfEq_symm_apply]

end LatticeToFZ

section FreeModel

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} {I : Type*} [Fintype I]

/-- The free-lattice `SkewLatticeDatum` on `I → ℤ` induced by an adapted basis `B` via its
coordinate isomorphism `B.basis.equivFun : N ≃ₗ[ℤ] (I → ℤ)`. -/
def freeModelDatum (B : d.AdaptedBasis I) : SkewLatticeDatum (I → ℤ) where
  unfrozen := d.unfrozen.map B.basis.equivFun.toLinearMap
  unfrozen_saturated := by
    rw [Submodule.isClosed_saturation_iff]
    rintro c hc x ⟨y, hy, hxy⟩
    refine ⟨B.basis.equivFun.symm x, ?_, B.basis.equivFun.apply_symm_apply x⟩
    refine d.mem_unfrozen_of_zsmul_mem (nonZeroDivisors.ne_zero hc) ?_
    have hmap : c • x = B.basis.equivFun (c • B.basis.equivFun.symm x) := by
      rw [map_zsmul, B.basis.equivFun.apply_symm_apply]
    have hy_eq : c • B.basis.equivFun.symm x = y :=
      B.basis.equivFun.injective (hmap.symm.trans hxy.symm)
    rwa [hy_eq]
  dualSublattice := d.dualSublattice.map B.basis.equivFun.toLinearMap
  dualSublattice_finiteIndex := by
    change (d.dualSublattice.toAddSubgroup.map
      B.basis.equivFun.toLinearMap.toAddMonoidHom).FiniteIndex
    exact AddSubgroup.FiniteIndex.map_of_surjective _ B.basis.equivFun.surjective
  form := d.form.compl₁₂ B.basis.equivFun.symm.toLinearMap B.basis.equivFun.symm.toLinearMap
  form_skew x y := d.form_skew (B.basis.equivFun.symm x) (B.basis.equivFun.symm y)
  form_unfrozen_dualSublattice_den_eq_one {x y} hx hy := by
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    simpa [LinearEquiv.symm_apply_apply] using d.form_unfrozen_dualSublattice_den_eq_one hx' hy'
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} hy := by
    obtain ⟨⟨y₁, hy₁, hy₁_eq⟩, ⟨y₂, hy₂, hy₂_eq⟩⟩ := hy
    have h12 : y₁ = y₂ := B.basis.equivFun.injective (hy₁_eq.trans hy₂_eq.symm)
    subst h12
    simpa [← hy₁_eq, LinearEquiv.symm_apply_apply] using
      d.form_unfrozen_inf_dualSublattice_den_eq_one (B.basis.equivFun.symm x) ⟨hy₁, hy₂⟩

@[simp]
theorem freeModelDatum_unfrozen (B : d.AdaptedBasis I) :
    B.freeModelDatum.unfrozen = d.unfrozen.map B.basis.equivFun.toLinearMap :=
  (rfl)

@[simp]
theorem freeModelDatum_dualSublattice (B : d.AdaptedBasis I) :
    B.freeModelDatum.dualSublattice = d.dualSublattice.map B.basis.equivFun.toLinearMap :=
  (rfl)

@[simp]
theorem freeModelDatum_form (B : d.AdaptedBasis I) (x y : I → ℤ) :
    B.freeModelDatum.form x y = d.form (B.basis.equivFun.symm x) (B.basis.equivFun.symm y) :=
  (rfl)

/-- Every adapted basis `B` identifies its fixed data `d` with the free model `B.freeModelDatum`
on `I → ℤ`, carrying `B.basis` to the standard basis `Pi.basisFun ℤ I`. -/
def equivFreeModel (B : d.AdaptedBasis I) : d.Equiv B.freeModelDatum where
  toLinearEquiv := B.basis.equivFun
  map_unfrozen_iff x := by
    rw [freeModelDatum_unfrozen]
    exact Submodule.mem_map.trans
      ⟨fun ⟨y, hy, h⟩ ↦ B.basis.equivFun.injective h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  map_dualSublattice_iff x := by
    rw [freeModelDatum_dualSublattice]
    exact Submodule.mem_map.trans
      ⟨fun ⟨y, hy, h⟩ ↦ B.basis.equivFun.injective h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  map_form x y := by
    rw [freeModelDatum_form, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

@[simp]
theorem equivFreeModel_apply (B : d.AdaptedBasis I) (x : N) :
    B.equivFreeModel x = B.basis.equivFun x :=
  (rfl)

theorem equivFreeModel_basis (B : d.AdaptedBasis I) (i : I) :
    B.equivFreeModel (B.basis i) = Pi.basisFun ℤ I i := by
  classical
  ext j
  simp [Pi.single_apply, eq_comm]

theorem map_equivFreeModel_basis (B : d.AdaptedBasis I) :
    (B.map B.equivFreeModel).basis = Pi.basisFun ℤ I := by
  classical
  ext i j
  simp [Pi.single_apply, eq_comm]

end FreeModel

end TauCeti.SkewLatticeDatum.AdaptedBasis
