/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Embedding
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Unitary
import TauCeti.Data.List.OfFn
import TauCeti.Order.Monotone.Basic

/-!
# Cuspidal weight exclusion for the Siegel Levi

For a dominant weight of the split unitary group, the Siegel Kostant representatives give
a table of dominant Levi weights. The condition `TauCeti.CTGWeight` excludes the purity
relation `TauCeti.EmbeddingWeight.IsConjDual` for every row of this table. This lets one
exclude all the weights of regular algebraic cuspidal representations at once using purity.

We use one index per embedding of the totally real field, with the chosen lifts and their
conjugates indexed by the two copies in a sum type. The two-block shuffle criterion
`TauCeti.isMinimalCosetRep_blockParabolicSet_iff` applies to the **inverse** permutation.
Subtracting the index in `TauCeti.DominantWeight.rhoShift` implements addition of the
half-sum of positive roots up to a constant, which cancels in the dot action.

The conjugate sums are differences between the two shuffled blocks, plus the half-rank.
Hence a constant sum would pair the largest shifted entry at every embedding with another
entry at the same distance. Increasing just the first entry at one embedding breaks this
condition as soon as its gap exceeds the entire spread at a second embedding.

## References

* P. Allen et al., *Potential automorphy over CM fields*, equation (2.2.2),
  Definition 4.3.5 and Lemma 4.3.6. We compare individual paired entries directly
  instead of summing them as in (4.3.7).
-/

public section

namespace TauCeti

variable {ι ι' W W' : Type*} {n : ℕ}

/-- No member of the weight table satisfies the conjugate-duality relation for a single
integer common to every embedding and coordinate. -/
def CTGWeight (c : ι → ι) (μ : W → EmbeddingWeight ι n) : Prop :=
  ∀ w a, ¬ (μ w).IsConjDual c a

theorem ctgWeight_def (c : ι → ι) (μ : W → EmbeddingWeight ι n) :
    CTGWeight c μ ↔ ∀ w a, ¬ (μ w).IsConjDual c a :=
  (Iff.rfl)

/-- A witness against each proposed constant conjugate sum. -/
theorem ctgWeight_iff (c : ι → ι) (μ : W → EmbeddingWeight ι n) :
    CTGWeight c μ ↔ ∀ w a, ∃ τ i, (μ w τ).val i + (μ w (c τ)).val i.rev ≠ a := by
  simp only [ctgWeight_def, EmbeddingWeight.isConjDual_iff, not_forall]

/-- Failure of CTG is witnessed by a single member satisfying the purity relation. -/
theorem not_ctgWeight_iff (c : ι → ι) (μ : W → EmbeddingWeight ι n) :
    ¬ CTGWeight c μ ↔ ∃ w a, (μ w).IsConjDual c a := by
  simp only [ctgWeight_def, not_forall, not_not]

/-- Transport CTG along surjections of representatives and embeddings, provided the
embedding map intertwines conjugation. -/
theorem ctgWeight_reindex_iff {c : ι → ι} {c' : ι' → ι'} (μ : W → EmbeddingWeight ι n)
    (e : W' → W) (f : ι' → ι) (he : Function.Surjective e) (hf : Function.Surjective f)
    (hcomm : ∀ τ, f (c' τ) = c (f τ)) :
    CTGWeight c' (fun w ↦ μ (e w) ∘ f) ↔ CTGWeight c μ := by
  simp only [ctgWeight_def, EmbeddingWeight.isConjDual_iff, Function.comp_apply, hcomm,
    he.forall, hf.forall]

/-- With no representatives the exclusion is automatic. -/
@[simp]
theorem ctgWeight_of_isEmpty [IsEmpty W] (c : ι → ι) (μ : W → EmbeddingWeight ι n) :
    CTGWeight c μ := fun w ↦ isEmptyElim w

/-- The zero table has constant conjugate sum zero as soon as it has a member. -/
@[simp]
theorem not_ctgWeight_zero [Nonempty W] (c : ι → ι) :
    ¬ CTGWeight c (0 : W → EmbeddingWeight ι n) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact (not_ctgWeight_iff _ _).mpr ⟨w, 0, EmbeddingWeight.isConjDual_zero c⟩

/-- Kostant representatives for the Siegel Levi in permutation coordinates. Minimality of
`w⁻¹` in `w⁻¹ (Sₙ × Sₙ)` gives minimality of `w` in `(Sₙ × Sₙ) w`. -/
abbrev SiegelKostantRep (n : ℕ) :=
  {w : Equiv.Perm (Fin (n + n)) //
    (permCoxeterSystem (n + n)).IsMinimalCosetRep (blockParabolicSet n n) w⁻¹}

namespace EmbeddingWeight

variable (l : EmbeddingWeight ι (n + n)) (w : ι → SiegelKostantRep n)

/-- The Levi weight of `w(l + ρ) - ρ`. The chosen lift (`inl`) takes the second block,
whose indices start at `n`. Its conjugate (`inr`) takes the dual of the first block. -/
def siegelKostantWeight : EmbeddingWeight (ι ⊕ ι) n :=
  Sum.elim
    (fun τ ↦ (DominantWeight.ofRhoShift
      (fun i : Fin n ↦ (l τ).rhoShift ((w τ).val⁻¹ (i.natAdd n)))
      ((l τ).rhoShift_strictAnti.comp_strictMono
        (isMinimalCosetRep_blockParabolicSet_iff.mp (w τ).property).2)).shift n)
    (fun τ ↦ (DominantWeight.ofRhoShift
      (fun i : Fin n ↦ (l τ).rhoShift ((w τ).val⁻¹ (i.castAdd n)))
      ((l τ).rhoShift_strictAnti.comp_strictMono
        (isMinimalCosetRep_blockParabolicSet_iff.mp (w τ).property).1)).dual)

/-- The chosen row restores the index of each entry in the second block. -/
@[simp]
theorem siegelKostantWeight_inl_apply (τ : ι) (i : Fin n) :
    (l.siegelKostantWeight w (.inl τ)).val i =
      (l τ).rhoShift ((w τ).val⁻¹ (i.natAdd n)) + i + n := by
  simp only [siegelKostantWeight, Sum.elim_inl, DominantWeight.shift_apply,
    DominantWeight.ofRhoShift_val]

/-- The conjugate row negates and reverses the first block after restoring its indices. -/
@[simp]
theorem siegelKostantWeight_inr_apply (τ : ι) (i : Fin n) :
    (l.siegelKostantWeight w (.inr τ)).val i =
      -((l τ).rhoShift ((w τ).val⁻¹ (i.rev.castAdd n)) + i.rev) := by
  simp only [siegelKostantWeight, Sum.elim_inr, DominantWeight.dual_apply,
    DominantWeight.ofRhoShift_val]

/-- Reassembling the two Levi rows by the unitary weight dictionary recovers the entire
dot action of the permutation, including the shift back by the original indices. -/
@[simp]
theorem unitaryLeviWeight_siegelKostantWeight (τ : ι) :
    unitaryLeviWeight (List.ofFn (l.siegelKostantWeight w (.inl τ)).val)
        (List.ofFn (l.siegelKostantWeight w (.inr τ)).val) =
      List.ofFn (fun i ↦ (l τ).rhoShift ((w τ).val⁻¹ i) + i) := by
  rw [unitaryLeviWeight_eq, List.reverse_ofFn, List.map_ofFn, ← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => simp
  | right i =>
    rw [Fin.append_right, siegelKostantWeight_inl_apply, Fin.val_natAdd, Nat.cast_add]
    omega

/-- The purity relation holds exactly when the two permuted blocks of the shifted weight
are translates by the same amount at every embedding. -/
theorem isConjDual_siegelKostantWeight_iff (a : ℤ) :
    (l.siegelKostantWeight w).IsConjDual Sum.swap a ↔
      ∀ τ (i : Fin n), (l τ).rhoShift ((w τ).val⁻¹ (i.natAdd n)) -
        (l τ).rhoShift ((w τ).val⁻¹ (i.castAdd n)) = a - n := by
  simp only [isConjDual_iff, Sum.forall, Sum.swap_inl, Sum.swap_inr,
    siegelKostantWeight_inl_apply, siegelKostantWeight_inr_apply, Fin.rev_rev]
  constructor
  · rintro ⟨h, -⟩ τ i
    have := h τ i
    omega
  · intro h
    constructor
    · intro τ i
      have := h τ i
      omega
    · intro τ i
      have := h τ i.rev
      omega

variable {l w} in
/-- If the Siegel Levi weight satisfies purity with sum `a`, every shifted entry has a
distinct partner at distance `|a - n|` in its own row, independently of the embedding. -/
theorem IsConjDual.exists_ne_abs_sub_rhoShift_eq
    {a : ℤ} (h : (l.siegelKostantWeight w).IsConjDual Sum.swap a)
    (τ : ι) (j : Fin (n + n)) :
    ∃ k ≠ j, |(l τ).rhoShift j - (l τ).rhoShift k| = |a - n| := by
  have hd := (l.isConjDual_siegelKostantWeight_iff w a).mp h τ
  obtain ⟨x, rfl⟩ := ((w τ).val⁻¹).surjective j
  induction x using Fin.addCases with
  | left i =>
    exact ⟨(w τ).val⁻¹ (i.natAdd n), ((w τ).val⁻¹).injective.ne (Fin.natAdd_ne_castAdd i i),
      (abs_sub_comm _ _).trans (congrArg abs (hd i))⟩
  | right i =>
    exact ⟨(w τ).val⁻¹ (i.castAdd n), ((w τ).val⁻¹).injective.ne (Fin.castAdd_ne_natAdd i i),
      congrArg abs (hd i)⟩

variable [NeZero n]

/-- A gap separating the first shifted entry from all the others at one embedding
excludes purity if it exceeds the entire shifted spread at a second embedding. -/
theorem ctgWeight_siegelKostantWeight_of_gap {τ₀ τ₁ : ι}
    (hgap : ∀ j ≠ 0, (l τ₁).rhoShift 0 - (l τ₁).rhoShift ⊤ <
      (l τ₀).rhoShift 0 - (l τ₀).rhoShift j) :
    CTGWeight Sum.swap l.siegelKostantWeight := by
  rw [ctgWeight_def]
  intro v a h
  have hp := h.exists_ne_abs_sub_rhoShift_eq
  obtain ⟨j, hj, he⟩ := hp τ₀ 0
  obtain ⟨k, _, he'⟩ := hp τ₁ 0
  rw [abs_of_nonneg (sub_nonneg.mpr ((l τ₀).rhoShift_strictAnti.antitone (Fin.zero_le j)))] at he
  rw [abs_of_nonneg (sub_nonneg.mpr ((l τ₁).rhoShift_strictAnti.antitone (Fin.zero_le k)))] at he'
  have := (l τ₁).rhoShift_strictAnti.antitone (le_top : k ≤ ⊤)
  have := hgap j hj
  omega

/-- **One-embedding CTG perturbation** (Allen et al., Lemma 4.3.6).
At any chosen embedding `τ₀`, increase only the first coordinate by `a`.
Every increment at least as large as the shifted spread at a second embedding `τ₁` works.
The modified row remains dominant. For every Siegel Kostant weight of the resulting
family, no single purity sum works across all embeddings and coordinates. -/
theorem ctg_one_embedding_perturbation {τ₀ τ₁ : ι} (hne : τ₁ ≠ τ₀)
    (a : ℤ) (ha : (l τ₁).rhoShift 0 - (l τ₁).rhoShift ⊤ ≤ a) :
    ∃ l' : EmbeddingWeight ι (n + n), (∀ τ ≠ τ₀, l' τ = l τ) ∧
      (l' τ₀).val = Function.update (l τ₀).val 0 ((l τ₀).val 0 + a) ∧
      CTGWeight Sum.swap l'.siegelKostantWeight := by
  classical
  have ha₀ : 0 ≤ a := le_trans
    (sub_nonneg.mpr ((l τ₁).rhoShift_strictAnti.antitone (Fin.zero_le ⊤))) ha
  let r : DominantWeight (n + n) :=
    ⟨Function.update (l τ₀).val 0 ((l τ₀).val 0 + a),
      (l τ₀).antitone.update (fun t ht ↦ (not_lt_of_ge (Fin.zero_le t) ht).elim)
        (fun _ ht ↦ ((l τ₀).antitone ht.le).trans (le_add_of_nonneg_right ha₀))⟩
  refine ⟨Function.update l τ₀ r, fun _ hτ ↦ Function.update_of_ne hτ _ _, ?_, ?_⟩
  · rw [Function.update_self]
  apply ctgWeight_siegelKostantWeight_of_gap (τ₀ := τ₀) (τ₁ := τ₁)
  intro j hj
  rw [Function.update_self, Function.update_of_ne hne]
  have := (l τ₀).rhoShift_strictAnti (lt_of_le_of_ne (Fin.zero_le j) hj.symm)
  simp only [r, DominantWeight.rhoShift_apply, Function.update_self,
    Function.update_of_ne hj] at this ha ⊢
  omega

end EmbeddingWeight

end TauCeti
