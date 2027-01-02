/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.Schensted.Growth
public import TauCeti.Combinatorics.Young.Schensted.Standardize
public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.Data.List.FindIdx

/-!
# The symmetry of the Robinson--Schensted correspondence

Schützenberger's symmetry theorem: the Robinson--Schensted correspondence of the inverse
permutation `σ⁻¹` is that of `σ` with the insertion and recording tableaux exchanged,
`Equiv.Perm.rsk_inv`.

The proof is Fomin's growth-diagram argument. The growth diagram `σ.rskGrowth i k` of `σ` consists
of the shapes of the insertion tableaux of the letters less than `k` among the first `i` letters of
`σ`. On its right edge `i = n`, raising `k` to `k + 1` adds a cell in the row of the insertion
tableau of `σ` that contains `k`; on its top edge `k = n`, raising `i` to `i + 1` adds a cell in
the row given by the `i`-th letter of the recording word. The growth diagram of `σ⁻¹` is the
reflection of that of `σ` (`Equiv.Perm.rskGrowth_inv`), so the recording word of `σ⁻¹` lists the
rows of the labels of the insertion tableau of `σ`.

The symmetry extends to the Robinson--Schensted--Knuth correspondence of two-line arrays:
transposing a two-line array exchanges its insertion and recording tableaux
(`TauCeti.robinsonSchenstedKnuth_eq_swap_of_perm`), which for the matrices of natural numbers
that two-line arrays encode reads `RSK(Aᵀ) = (Q(A), P(A))`. The proof standardizes. Sorting the
bottom letters of a two-line array stably by a permutation `τ` writes it as the image of the
two-line array `(k, τ⁻¹ k)` of the standardization `τ⁻¹` of the bottom word
(`Tuple.standardize`) under relabelling maps, monotone on the bottom letters, and writes its
transpose as the image of the two-line array of `τ`. Insertion commutes with such relabellings
(`TauCeti.robinsonSchenstedKnuth_ofFn_eq_map_standardize` for the array, and for its transpose
`TauCeti.robinsonSchenstedKnuth_map`, as its bottom letters with the same image occur in weakly
increasing order), and for the two-line arrays of `τ` and `τ⁻¹` the symmetry is the one for
permutations. In particular, a two-line array is symmetric exactly when its two tableaux are equal,
and symmetric two-line arrays correspond to single tableaux.

## Main results

* `Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some`: the label `k` lies in row `r` of the
  insertion tableau of `σ`, where `r` is the `k`-th letter of the recording word of `σ⁻¹`.
* `Equiv.Perm.rowWord_snd_fst_rsk_apply`: the row word of the insertion tableau of `σ` is the
  recording word of `σ⁻¹`.
* `Equiv.Perm.rsk_inv`: `rsk n σ⁻¹` exchanges the two tableaux of `rsk n σ`.
* `Equiv.Perm.map_val_toRows_snd_snd_rsk_apply`: the recording tableau of `σ` is that of the
  two-line array `(k, σ k)`.
* `Equiv.Perm.knuthEquiv_ofFn_rsk_symm_iff`: the Knuth class of a permutation consists of the
  permutations with the same insertion tableau.
* `TauCeti.robinsonSchensted_ofFn_snd_eq_iff`: two words have the same recording word exactly when
  the permutations that sort them are Knuth equivalent.
* `TauCeti.natCard_mem_and_inv_mem`: for sets `W₁` and `W₂` of permutations closed under equal
  recording words, the number of `σ` in `W₁` with `σ⁻¹` in `W₂`.
* `TauCeti.robinsonSchenstedKnuth_eq_swap_of_perm`: the transpose of a two-line array has the
  recording and insertion tableaux of the array as its insertion and recording tableaux.
* `TauCeti.robinsonSchenstedKnuth_fst_eq_snd_iff`: a two-line array is symmetric exactly when its
  insertion and recording tableaux are equal.
* `TauCeti.robinsonSchenstedKnuthSymmetricEquiv`: symmetric two-line arrays correspond to
  tableaux.

## References

* M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*, Math. Scand. 12
  (1963), 117--128.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5--45.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Sections 7.11 and 7.13.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. `TauCeti.natCard_mem_and_inv_mem`
  corresponds to its `EnumerativeCombinatorics.card_and_inv_eq_sum` and
  `EnumerativeCombinatorics.card_isRecordingOf_eq` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`.
-/

public section

namespace Equiv.Perm

open List TauCeti

variable {n : ℕ}

/-- **The symmetry of the Robinson--Schensted correspondence**, at the level of words: the label
`k` lies in the row of the insertion tableau of `σ` given by the `k`-th letter of the recording
word of `σ⁻¹`. -/
theorem findIdx?_robinsonSchensted_ofFn_eq_some (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (robinsonSchensted (ofFn σ)).1.findIdx? (fun row => k ∈ row) =
      some ((robinsonSchensted (ofFn ⇑σ⁻¹)).2[(k : ℕ)]'(by simp)) := by
  have hnodup : (robinsonSchensted (ofFn σ)).1.flatten.Nodup :=
    (flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr (nodup_ofFn.mpr σ.injective)
  -- The right edge of the growth diagram of `σ` is the upper edge of that of `σ⁻¹`, so the row
  -- containing `k` is the `k`-th letter of the recording word of `σ⁻¹`.
  rw [← mem_getD_iff_findIdx?_eq_some (nodup_flatten.mp hnodup).2, ← count_pos_iff]
  have h := σ⁻¹.rowLen_rskGrowth_succ_left_of_le k le_rfl
    ((robinsonSchensted (ofFn ⇑σ⁻¹)).2[(k : ℕ)]'(by simp))
  rw [rskGrowth_inv, rskGrowth_inv, rowLen_rskGrowth_succ_right,
    take_of_length_le (length_ofFn (f := σ)).le] at h
  grind

/-- The insertion tableau of `σ` has the recording word of `σ⁻¹` as its row word. -/
theorem rowWord_snd_fst_rsk_apply (σ : Equiv.Perm (Fin n)) :
    (rsk n σ).2.1.rowWord = (robinsonSchensted (ofFn ⇑σ⁻¹)).2 := by
  refine ext_getElem (by simp) fun k hk hk' => ?_
  have hkn : k < n := by simpa using hk'
  apply Option.some.inj
  rw [StandardYoungTableau.getElem_rowWord, ← StandardYoungTableau.findIdx?_mem_toRows,
    ← findIdx?_mem_map_map Fin.val_injective,
    map_val_toRows_rsk_apply σ]
  have := findIdx?_robinsonSchensted_ofFn_eq_some σ ⟨k, hkn⟩
  rw [← findIdx?_mem_map_map Fin.val_injective] at this
  exact this

/-- **Schützenberger's symmetry theorem.** The Robinson--Schensted correspondence of the
inverse permutation exchanges the insertion and recording tableaux. -/
theorem rsk_inv (σ : Equiv.Perm (Fin n)) :
    rsk n σ⁻¹ = ⟨(rsk n σ).1, (rsk n σ).2.2, (rsk n σ).2.1⟩ := by
  have h₁ : (rsk n σ).2.1.rowWord = (rsk n σ⁻¹).2.2.rowWord := by
    rw [rowWord_snd_fst_rsk_apply, rowWord_rsk_apply]
  have h₂ : (rsk n σ⁻¹).2.1.rowWord = (rsk n σ).2.2.rowWord := by
    rw [rowWord_snd_fst_rsk_apply, inv_inv, rowWord_rsk_apply]
  generalize rsk n σ⁻¹ = x at h₁ h₂ ⊢
  generalize rsk n σ = y at h₁ h₂ ⊢
  obtain ⟨μ, P, Q⟩ := x
  obtain ⟨ν, R, S⟩ := y
  dsimp only at h₁ h₂ ⊢
  obtain rfl : μ = ν := YoungDiagram.ofPartition_injective <| congrArg Sigma.fst <|
    StandardYoungTableau.sigma_rowWord_injective (a₁ := ⟨_, Q⟩) (a₂ := ⟨_, R⟩) h₁.symm
  rw [StandardYoungTableau.rowWord_injective h₁, StandardYoungTableau.rowWord_injective h₂]

/-- **The Knuth class of a permutation** consists of the permutations with the same insertion
tableau: a permutation is Knuth equivalent to the one with the tableaux `P` and `Q` exactly when its
tableaux are `P` and some tableau `Q'` of the same shape. -/
theorem knuthEquiv_ofFn_rsk_symm_iff {σ : Equiv.Perm (Fin n)} {μ : n.Partition}
    {P Q : StandardYoungTableau (YoungDiagram.ofPartition μ)} :
    KnuthEquiv (ofFn σ) (ofFn ((rsk n).symm ⟨μ, P, Q⟩)) ↔
      ∃ Q', (rsk n).symm ⟨μ, P, Q'⟩ = σ := by
  have hval {m : ℕ} : Function.Injective (map (map (Fin.val (n := m)))) :=
    map_injective_iff.mpr (map_injective_iff.mpr Fin.val_injective)
  obtain ⟨⟨ν, R, S⟩, rfl⟩ := (rsk n).symm.surjective σ
  have hiff : KnuthEquiv (ofFn ((rsk n).symm ⟨ν, R, S⟩)) (ofFn ((rsk n).symm ⟨μ, P, Q⟩)) ↔
      R.toRows.map (map Fin.val) = P.toRows.map (map Fin.val) := by
    rw [knuthEquiv_iff_robinsonSchensted_fst_eq, ← hval.eq_iff, ← map_val_toRows_rsk_apply,
      ← map_val_toRows_rsk_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  constructor
  · intro h
    obtain rfl : ν = μ := YoungDiagram.ofPartition_injective <| by
      simpa only [← ofPartition_rsk_apply, Equiv.apply_symm_apply] using h.wordShape_eq
    obtain rfl : R = P := StandardYoungTableau.toRows_injective <| hval <| hiff.mp h
    exact ⟨S, rfl⟩
  · rintro ⟨Q', h⟩
    rw [hiff, congrArg (fun x => x.2.1.toRows.map (map Fin.val)) ((rsk n).symm.injective h)]

end Equiv.Perm

namespace TauCeti

open List

/-! ### Words with the same recording word -/

/-- **Two words have the same recording word exactly when the permutations that sort them are Knuth
equivalent.** The words need not have letters in the same linear order. -/
theorem robinsonSchensted_ofFn_snd_eq_iff {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {v : Fin n → α} {w : Fin n → β} :
    (robinsonSchensted (ofFn v)).2 = (robinsonSchensted (ofFn w)).2 ↔
      KnuthEquiv (ofFn (Tuple.sort v)) (ofFn (Tuple.sort w)) := by
  rw [robinsonSchensted_ofFn_eq_map_standardize v, robinsonSchensted_ofFn_eq_map_standardize w,
    Tuple.standardize_def, Tuple.standardize_def]
  generalize Tuple.sort v = σ
  generalize Tuple.sort w = τ
  rw [← Equiv.Perm.rowWord_snd_fst_rsk_apply, ← Equiv.Perm.rowWord_snd_fst_rsk_apply]
  obtain ⟨⟨μ, P, Q⟩, rfl⟩ := (rsk n).symm.surjective σ
  obtain ⟨⟨ν, R, S⟩, rfl⟩ := (rsk n).symm.surjective τ
  rw [Equiv.Perm.knuthEquiv_ofFn_rsk_symm_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  constructor
  · intro h
    dsimp only at h
    obtain rfl : μ = ν := YoungDiagram.ofPartition_injective <| congrArg Sigma.fst <|
      StandardYoungTableau.sigma_rowWord_injective (a₁ := ⟨_, P⟩) (a₂ := ⟨_, R⟩) h
    exact ⟨Q, by rw [StandardYoungTableau.rowWord_injective h]⟩
  · rintro ⟨Q', h⟩
    exact (congrArg (fun x => x.2.1.rowWord) ((rsk n).symm.injective h)).symm

/-- **Counting permutations `σ` with conditions on `σ` and on `σ⁻¹`**: let `W₁` and `W₂` be sets of
permutations that contain with `σ` every permutation with the same recording word. Then the number
of `σ` in `W₁` with `σ⁻¹` in `W₂` is the sum over the shapes `μ` of the products of the numbers of
permutations in `W₁` and in `W₂` with insertion tableau `P μ`, for any choice of a tableau `P μ` of
every shape `μ`. The permutations with insertion tableau `P μ` are listed by their recording
tableaux `Q`. -/
theorem natCard_mem_and_inv_mem {n : ℕ} {W₁ W₂ : Set (Equiv.Perm (Fin n))}
    (h₁ : ∀ ⦃σ τ : Equiv.Perm (Fin n)⦄,
      (robinsonSchensted (ofFn σ)).2 = (robinsonSchensted (ofFn τ)).2 → σ ∈ W₁ → τ ∈ W₁)
    (h₂ : ∀ ⦃σ τ : Equiv.Perm (Fin n)⦄,
      (robinsonSchensted (ofFn σ)).2 = (robinsonSchensted (ofFn τ)).2 → σ ∈ W₂ → τ ∈ W₂)
    (P : ∀ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ ∈ W₁ ∧ σ⁻¹ ∈ W₂} =
      ∑ μ : n.Partition, Nat.card {Q // (rsk n).symm ⟨μ, P μ, Q⟩ ∈ W₁} *
        Nat.card {Q // (rsk n).symm ⟨μ, P μ, Q⟩ ∈ W₂} := by
  classical
  -- Membership depends only on the recording tableau.
  have key {W : Set (Equiv.Perm (Fin n))} (h : ∀ ⦃σ τ : Equiv.Perm (Fin n)⦄,
      (robinsonSchensted (ofFn σ)).2 = (robinsonSchensted (ofFn τ)).2 → σ ∈ W → τ ∈ W)
      (μ : n.Partition) (R R' Q : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
      (rsk n).symm ⟨μ, R, Q⟩ ∈ W ↔ (rsk n).symm ⟨μ, R', Q⟩ ∈ W := by
    have he : (robinsonSchensted (ofFn ((rsk n).symm ⟨μ, R, Q⟩))).2 =
        (robinsonSchensted (ofFn ((rsk n).symm ⟨μ, R', Q⟩))).2 := by
      rw [← Equiv.Perm.rowWord_rsk_apply, ← Equiv.Perm.rowWord_rsk_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨h he, h he.symm⟩
  have hinv (μ : n.Partition) (R Q : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
      ((rsk n).symm ⟨μ, R, Q⟩)⁻¹ = (rsk n).symm ⟨μ, Q, R⟩ := by
    rw [Equiv.eq_symm_apply, Equiv.Perm.rsk_inv, Equiv.apply_symm_apply]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← (rsk n).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Fintype.sum_prod_type_right, Finset.sum_mul_sum, hinv, key h₁ μ _ (P μ),
    key h₂ μ _ (P μ), ite_and, ite_mul, one_mul, zero_mul]

/-! ### The symmetry of the Robinson--Schensted--Knuth correspondence -/

section TwoLineArray

/-- The recording tableau of the two-line array `(k, σ k)` of a permutation `σ` is the insertion
tableau of `σ⁻¹`. -/
private theorem robinsonSchenstedKnuth_ofFn_snd {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (robinsonSchenstedKnuth (ofFn fun k => (k, σ k))).2 = (robinsonSchensted (ofFn ⇑σ⁻¹)).1 := by
  have htop : ((ofFn fun k => (k, σ k)).map Prod.fst).Nodup := by
    rw [map_ofFn]
    exact nodup_ofFn.mpr fun _ _ h => h
  have hsorted : ((ofFn fun k => (k, σ k)).map toLex).SortedLE := by
    rw [map_ofFn, sortedLE_ofFn_iff]
    exact StrictMono.monotone fun i j hij => Prod.Lex.toLex_lt_toLex.mpr (.inl hij)
  have hQ := nodup_flatten.mp ((flatten_robinsonSchenstedKnuth_snd_perm _).nodup_iff.mpr htop)
  have hP := nodup_flatten.mp
    ((flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr (nodup_ofFn.mpr σ⁻¹.injective))
  -- Neither tableau has repeated entries, so it suffices that each label `k` lies in the same row
  -- of both, which is `Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some`.
  have hQt := isTableauRows_robinsonSchenstedKnuth_snd hsorted
  have hPt := isTableauRows_robinsonSchensted_fst (ofFn ⇑σ⁻¹)
  refine eq_of_forall_mem_getD hQt.nil_notMem hPt.nil_notMem hQt.sortedLE hPt.sortedLE
    hQ.1 hP.1 fun i k => ?_
  have hk : (k : ℕ) < (ofFn fun k => (k, σ k)).length := by simp
  have hrow := findIdx?_robinsonSchenstedKnuth_snd hk
    (count_eq_one_of_mem htop (mem_map_of_mem (getElem_mem hk)))
  simp only [List.getElem_ofFn, ← ofFn_comp'] at hrow
  -- The rows are disjoint, so the row containing `k` is the first one that contains it.
  rw [mem_getD_iff_findIdx?_eq_some hQ.2, mem_getD_iff_findIdx?_eq_some hP.2, hrow,
    Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some]
  simp only [inv_inv]
  rw [getElem?_eq_getElem]

/-- **The recording tableau of a permutation** `σ` consists of the rows of the recording tableau of
its two-line array `(k, σ k)`. As for the insertion tableau, the labels are compared through their
natural-number values. -/
@[simp]
theorem _root_.Equiv.Perm.map_val_toRows_snd_snd_rsk_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (rsk n σ).2.2.toRows.map (map Fin.val) =
      (robinsonSchenstedKnuth (ofFn fun k => (k, σ k))).2.map (map Fin.val) := by
  rw [robinsonSchenstedKnuth_ofFn_snd, ← Equiv.Perm.map_val_toRows_rsk_apply, Equiv.Perm.rsk_inv]

/-- **Schützenberger's symmetry for two-line arrays of permutations**: the two-line array of `σ⁻¹`
has the insertion and recording tableaux of the two-line array of `σ`, exchanged. -/
private theorem robinsonSchenstedKnuth_ofFn_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    robinsonSchenstedKnuth (ofFn fun k => (k, σ⁻¹ k)) =
      (robinsonSchenstedKnuth (ofFn fun k => (k, σ k))).swap := by
  refine Prod.ext ?_ ?_
  · rw [robinsonSchenstedKnuth_fst, Prod.fst_swap, robinsonSchenstedKnuth_ofFn_snd, ← ofFn_comp']
  · rw [robinsonSchenstedKnuth_ofFn_snd, inv_inv, Prod.snd_swap, robinsonSchenstedKnuth_fst,
      ← ofFn_comp']

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-! The standardization of a two-line array `(u k, v k)`, sorted lexicographically: `τ` sorts the
bottom letters `v` stably, so that the array is the image of the two-line array of `τ⁻¹`, the
standardization of `v`, under `u` on top and the monotone `v ∘ τ` at the bottom, and its transpose
is the image of the two-line array of `τ` under `v ∘ τ` on top and `u` at the bottom. -/

section Standardization

variable {n : ℕ} {u : Fin n → α} {v : Fin n → β}

/-- The symmetry for a two-line array listed as `(u k, v k)`. -/
private theorem robinsonSchenstedKnuth_ofFn_eq_swap (hlex : Monotone fun k => toLex (u k, v k))
    {vs : List (β × α)} (hvs : (vs.map toLex).SortedLE)
    (hperm : vs.Perm (ofFn fun k => (v k, u k))) :
    robinsonSchenstedKnuth vs = (robinsonSchenstedKnuth (ofFn fun k => (u k, v k))).swap := by
  set τ := Tuple.sort v with hτ
  have hu : Monotone u := fun i j hij => Prod.Lex.monotone_fst _ _ (hlex hij)
  -- The transpose `vs` is the sorted rearrangement `(v (τ j), u (τ j))` of the swapped pairs.
  have hvs_eq : vs = (ofFn fun j => (j, τ j)).map (Prod.map (v ∘ τ) u) := by
    have hcomp : (ofFn fun j => (j, τ j)).map (Prod.map (v ∘ τ) u) =
        ofFn fun j => (v (τ j), u (τ j)) := by
      simp [map_ofFn, Function.comp_def]
    rw [hcomp]
    refine map_injective_iff.mpr toLex.injective (Perm.eq_of_sortedLE hvs ?_ ?_)
    · simpa [map_ofFn, Function.comp_def] using
        Tuple.monotone_toLex_sort (v := v) fun _ _ hij _ => hu hij
    · exact (hperm.trans (Equiv.Perm.ofFn_comp_perm τ fun k => (v k, u k)).symm).map toLex
  have hB : ((ofFn fun j => (j, τ j)).map Prod.snd).Pairwise fun a b => u a = u b → a ≤ b := by
    rw [← ofFn_comp', pairwise_ofFn]
    -- Where the top letters agree, the lexicographic order compares the bottom letters.
    have hstable : IsStable u τ := Tuple.isStable_sort_of_le fun i j hij huij =>
      ((Prod.Lex.toLex_le_toLex.mp (hlex hij)).resolve_left huij.not_lt).2
    exact fun i j hij huij => hstable hij.le huij
  have hsymm := robinsonSchenstedKnuth_ofFn_inv τ⁻¹
  rw [inv_inv] at hsymm
  rw [hvs_eq, robinsonSchenstedKnuth_map (v ∘ τ) hu hB,
    robinsonSchenstedKnuth_ofFn_eq_map_standardize u v, Tuple.standardize_def, ← hτ, hsymm]
  simp only [Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

end Standardization

/-- **The symmetry of the Robinson--Schensted--Knuth correspondence**: transposing a two-line array
exchanges its insertion and recording tableaux. Here `vs` is the transpose of the two-line array
`ws`: it has the pairs of `ws` with their two letters exchanged, listed in lexicographic order.
For the matrices of natural numbers that two-line arrays encode, this says
`RSK(Aᵀ) = (Q(A), P(A))`. -/
theorem robinsonSchenstedKnuth_eq_swap_of_perm {ws : List (α × β)} {vs : List (β × α)}
    (hws : (ws.map toLex).SortedLE) (hvs : (vs.map toLex).SortedLE)
    (hperm : vs.Perm (ws.map Prod.swap)) :
    robinsonSchenstedKnuth vs = (robinsonSchenstedKnuth ws).swap := by
  -- List `ws` as the pairs `(u k, v k)` of its entries; `(ws[k].1, ws[k].2)` is `ws[k]` by eta
  -- for pairs, and `Prod.swap ws[k]` is `(ws[k].2, ws[k].1)` by definition.
  have hofFn : (ofFn fun k : Fin ws.length => (ws[k].1, ws[k].2)) = ws := ofFn_getElem
  have hlex : Monotone fun k : Fin ws.length => toLex (ws[k].1, ws[k].2) :=
    sortedLE_ofFn_iff.mp ((ofFn_getElem_eq_map ws toLex).symm ▸ hws)
  conv_rhs => rw [← hofFn]
  exact robinsonSchenstedKnuth_ofFn_eq_swap hlex hvs
    (hperm.trans (Perm.of_eq (ofFn_getElem_eq_map ws Prod.swap).symm))

/-- **A two-line array is symmetric exactly when its insertion and recording tableaux are equal.**
Here `ws` is symmetric when it has the same pairs as its transpose; for the matrices of natural
numbers that two-line arrays encode, these are the symmetric matrices. -/
theorem robinsonSchenstedKnuth_fst_eq_snd_iff {ws : List (α × α)}
    (hws : (ws.map toLex).SortedLE) :
    (robinsonSchenstedKnuth ws).1 = (robinsonSchenstedKnuth ws).2 ↔
      ws.Perm (ws.map Prod.swap) := by
  refine ⟨fun h => ?_, fun h =>
    congrArg Prod.fst (robinsonSchenstedKnuth_eq_swap_of_perm hws hws h)⟩
  obtain ⟨vs, hperm, hvs⟩ := exists_perm_sortedLE_map toLex (ws.map Prod.swap)
  have hrsk : robinsonSchenstedKnuth vs = robinsonSchenstedKnuth ws := by
    rw [robinsonSchenstedKnuth_eq_swap_of_perm hws hvs hperm]
    exact Prod.ext h.symm h
  rwa [robinsonSchenstedKnuth_injOn hvs hws hrsk] at hperm

/-- **Symmetric two-line arrays correspond to tableaux**: the Robinson--Schensted--Knuth
correspondence restricts to a bijection from the symmetric two-line arrays onto the tableaux, by
sending a symmetric array to its insertion tableau, which is also its recording tableau. For
matrices of natural numbers, symmetric matrices correspond to single semistandard tableaux. -/
noncomputable def robinsonSchenstedKnuthSymmetricEquiv :
    {ws : List (α × α) // (ws.map toLex).SortedLE ∧ ws.Perm (ws.map Prod.swap)} ≃
      {P : List (List α) // P.IsTableauRows} :=
  Equiv.ofBijective
    (fun ws => ⟨(robinsonSchenstedKnuth ws.val).1, isTableauRows_robinsonSchenstedKnuth_fst _⟩)
    ⟨fun ws vs h => Subtype.ext <| robinsonSchenstedKnuth_injOn ws.property.1 vs.property.1 <|
        Prod.ext (congrArg Subtype.val h) <| by
          rw [← (robinsonSchenstedKnuth_fst_eq_snd_iff ws.property.1).mpr ws.property.2,
            ← (robinsonSchenstedKnuth_fst_eq_snd_iff vs.property.1).mpr vs.property.2]
          exact congrArg Subtype.val h,
      fun P => by
        obtain ⟨ws, hws, hrsk⟩ :=
          exists_robinsonSchenstedKnuth_eq_iff (p := (P.val, P.val)).mpr
            ⟨P.property, P.property, fun _ => rfl⟩
        exact ⟨⟨ws, hws, (robinsonSchenstedKnuth_fst_eq_snd_iff hws).mp (by rw [hrsk])⟩,
          Subtype.ext (congrArg Prod.fst hrsk)⟩⟩

/-- `TauCeti.robinsonSchenstedKnuthSymmetricEquiv` sends a symmetric two-line array to its
insertion tableau. -/
@[simp]
theorem robinsonSchenstedKnuthSymmetricEquiv_apply_coe
    (ws : {ws : List (α × α) // (ws.map toLex).SortedLE ∧ ws.Perm (ws.map Prod.swap)}) :
    (robinsonSchenstedKnuthSymmetricEquiv ws : List (List α)) = (robinsonSchenstedKnuth ws.val).1 :=
  (rfl)

/-- The symmetric two-line array that `TauCeti.robinsonSchenstedKnuthSymmetricEquiv` assigns to a
tableau `P` has `P` as both its insertion and its recording tableau. -/
@[simp]
theorem robinsonSchenstedKnuth_robinsonSchenstedKnuthSymmetricEquiv_symm_apply
    (P : {P : List (List α) // P.IsTableauRows}) :
    robinsonSchenstedKnuth (robinsonSchenstedKnuthSymmetricEquiv.symm P).val = (P.val, P.val) := by
  set ws := robinsonSchenstedKnuthSymmetricEquiv.symm P
  have hP : (robinsonSchenstedKnuth ws.val).1 = P.val := by
    rw [← robinsonSchenstedKnuthSymmetricEquiv_apply_coe, Equiv.apply_symm_apply]
  exact Prod.ext hP (((robinsonSchenstedKnuth_fst_eq_snd_iff ws.property.1).mpr
    ws.property.2).symm.trans hP)

end TwoLineArray

end TauCeti
