/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.Algebra.Module.Filtration.Finrank
import TauCeti.Order.Directed

/-!
# Bases adapted to a finite descending filtration

A finite descending filtration of a finite-dimensional vector space over a division ring admits a
basis, indexed by `Fin (finrank K V)`, with positive integer weights: its `k`-th term consists
exactly of vectors whose coordinates of weight at most `k` vanish. Equivalently, it is spanned by
the basis vectors of weight greater than `k`.

This supplies adapted bases for filtrations such as the lower central series of a nilpotent Lie
algebra. The basis can be drawn from any set `S` such that every term of the filtration is spanned
by the vectors of `S` it contains, and its weights can be taken monotone
(`TauCeti.exists_basis_weight_of_antitone_of_span_inter`); for instance, over `ℚ`, from the
integer vectors of bounded height when every term is spanned by such vectors. The underlying
statement needs no finiteness: a descending chain `F 0 ≥ F 1 ≥ ⋯ ≥ F N = 0` whose terms are
spanned by vectors of `S` has a linearly independent set `B ⊆ S` with every `F k` spanned by
`B ∩ F k` (`TauCeti.exists_linearIndepOn_span_inter_eq_of_antitone`): starting from the
smallest term, a basis of `F (k + 1)` drawn from `S` is extended to one of `F k` by vectors of
`S ∩ F k`. Repeated terms and the zero space are allowed. Read backwards, this gives a finite
increasing flag `0 = F 0 ≤ ⋯ ≤ F N = V` a basis with levels in which each `F l` is spanned by the
basis vectors of level at most `l`
(`TauCeti.exists_basis_level_of_monotone`).

An increasing exhaustive filtration indexed by `ℕ` of an arbitrary vector space, whose terms may be
infinite-dimensional and which need not become stationary, also has a basis with levels in which
the `l`-th term is spanned by the basis vectors of level at most `l`
(`TauCeti.exists_basis_level_of_iSup_eq_top`). Here a basis of each term is extended to a basis of
the next one, and the union of these bases is a basis of the whole space.

An exhaustive and separated decreasing filtration indexed by `ℤ`, such as the Hodge filtration of
a filtered vector space, has a basis with integer *jumps* `h`: its `i`-th term consists exactly of
the vectors whose coordinates of jump less than `i` vanish, so each basis vector `b k` lies in
the term of index `h k` but not in the next one
(`TauCeti.exists_basis_jump_of_antitone`, `TauCeti.basis_mem_of_adapted`). The dual basis is then
adapted, with jumps `-h`, to the dual filtration `j ↦ (F (1 - j))^⊥`
(`TauCeti.mem_dualAnnihilator_iff_of_adapted`).
-/

public section

namespace TauCeti

open Module

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- **Adapted independent sets drawn from a spanning set.** Let `F` be a descending chain of
submodules with `F N = ⊥`, and let `S` be a set such that every `F k` is spanned by the vectors of
`S` it contains. Then `S` contains a linearly independent set `B` such that every `F k` is spanned
by the vectors of `B` it contains. No finiteness of `V` is needed. -/
theorem exists_linearIndepOn_span_inter_eq_of_antitone (F : ℕ → Submodule K V) (hF : Antitone F)
    (N : ℕ) (hN : F N = ⊥) (S : Set V) (hS : ∀ k, Submodule.span K (S ∩ F k) = F k) :
    ∃ B ⊆ S, LinearIndepOn K id B ∧ ∀ k, Submodule.span K (B ∩ F k) = F k := by
  induction N generalizing F with
  | zero =>
    refine ⟨∅, Set.empty_subset S, linearIndepOn_empty K id, fun k ↦ ?_⟩
    have hk : F k = ⊥ := le_bot_iff.mp (hN ▸ hF k.zero_le)
    simp [hk]
  | succ N ih =>
    -- Take such a set `B₁` for the shifted chain `k ↦ F (k + 1)`, keep its part in `F 1`, and
    -- extend that part to a basis of `F 0` drawn from `S ∩ F 0`.
    obtain ⟨B₁, hB₁S, hB₁, hB₁F⟩ := ih (fun k ↦ F (k + 1)) (fun _ _ h ↦ hF (by omega)) hN
      (fun k ↦ hS (k + 1))
    obtain ⟨B, hBt, hB₁B, htB, hB⟩ := exists_linearIndepOn_id_extension
      (hB₁.mono Set.inter_subset_left) (Set.inter_subset_inter hB₁S (hF (Nat.zero_le 1)))
    refine ⟨B, fun x hx ↦ (hBt hx).1, hB, fun k ↦
      le_antisymm (Submodule.span_le.mpr Set.inter_subset_right) ?_⟩
    rcases k with _ | k
    · rw [Set.inter_eq_left.mpr fun x hx ↦ (hBt hx).2]
      exact (hS 0).ge.trans (Submodule.span_le.mpr htB)
    · exact (hB₁F k).ge.trans
        (Submodule.span_mono fun x hx ↦ ⟨hB₁B ⟨hx.1, hF (by omega) hx.2⟩, hx.2⟩)

/-- **Adapted bases drawn from a spanning set.** Let `F` be a finite descending filtration of a
finite-dimensional vector space, with `F 0 = ⊤` and `F N = ⊥`, and let `S` be a set such that
every `F k` is spanned by the vectors of `S` it contains. Then `S` contains a basis, indexed by
`Fin (finrank K V)`, with monotone weights between `1` and `N`, in which membership in `F k` is
equivalent to the vanishing of all coordinates of weight at most `k`. -/
theorem exists_basis_weight_of_antitone_of_span_inter (F : ℕ → Submodule K V) (hF : Antitone F)
    (hzero : F 0 = ⊤) (N : ℕ) (hN : F N = ⊥) (S : Set V)
    (hS : ∀ k, Submodule.span K (S ∩ F k) = F k) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℕ),
      (∀ i, b i ∈ S) ∧ Monotone w ∧ (∀ i, 0 < w i ∧ w i ≤ N) ∧
      ∀ k x, x ∈ F k ↔ ∀ i, w i ≤ k → b.repr x i = 0 := by
  classical
  obtain ⟨B, hBS, hB, hBF⟩ := exists_linearIndepOn_span_inter_eq_of_antitone F hF N hN S hS
  let b₀ : Basis B K V := Basis.mk hB.linearIndependent <| by
    simpa [hzero] using (hBF 0).ge.trans (Submodule.span_mono Set.inter_subset_left)
  have hb₀ : ⇑b₀ = Subtype.val := Basis.coe_mk _ _
  -- The weight of a basis vector is the first index of a term not containing it.
  have hex (i : B) : ∃ k, b₀ i ∉ F k := ⟨N, by simpa [hN] using b₀.ne_zero i⟩
  let w₀ (i : B) : ℕ := Nat.find (hex i)
  have hmem₀ (k : ℕ) (i : B) : b₀ i ∈ F k ↔ k < w₀ i := by
    refine ⟨fun hi ↦ not_le.mp fun hk ↦ Nat.find_spec (hex i) (hF hk hi), fun hk ↦ ?_⟩
    simpa using Nat.find_min (hex i) hk
  -- Reindex by `Fin (finrank K V)`, sorting the basis vectors by weight.
  let e := b₀.indexEquiv (finBasis K V)
  let σ := Tuple.sort (w₀ ∘ e.symm)
  let e' := e.trans σ.symm
  have hw₀ (i : B) : 0 < w₀ i ∧ w₀ i ≤ N :=
    ⟨(hmem₀ 0 i).mp (hzero ▸ Submodule.mem_top), Nat.find_min' (hex i) (by simp [hN, b₀.ne_zero])⟩
  refine ⟨b₀.reindex e', w₀ ∘ e'.symm, fun i ↦ ?_, Tuple.monotone_sort (w₀ ∘ e.symm),
    fun i ↦ hw₀ _, fun k x ↦ ?_⟩
  · simpa [hb₀] using hBS (e'.symm i).property
  · have himage : b₀ '' {i | k < w₀ i} = B ∩ F k := by
      ext x
      simp_rw [← hmem₀, hb₀]
      simp [and_comm]
    rw [← hBF k, ← himage, b₀.mem_span_image_iff_repr_eq_zero]
    simp only [Set.mem_ofPred_eq, not_lt, Basis.repr_reindex_apply, Function.comp_apply]
    exact e'.symm.forall_congr_right.symm

/-- A finite descending filtration admits a basis indexed by `Fin (finrank K V)` with positive
bounded weights, in which membership in a filtration term is equivalent to the vanishing of all
lower-weight coordinates. -/
theorem exists_basis_weight_of_antitone (F : ℕ → Submodule K V) (hF : Antitone F)
    (hzero : F 0 = ⊤) (N : ℕ) (hN : F N = ⊥) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℕ),
      (∀ i, 0 < w i ∧ w i ≤ N) ∧
      ∀ k x, x ∈ F k ↔ ∀ i, w i ≤ k → b.repr x i = 0 := by
  obtain ⟨b, w, -, -, hw, hmem⟩ :=
    exists_basis_weight_of_antitone_of_span_inter F hF hzero N hN Set.univ (by simp)
  exact ⟨b, w, hw, hmem⟩

/-- An exhaustive and separated decreasing `ℤ`-indexed filtration of a finite-dimensional vector
space admits a basis indexed by `Fin (finrank K V)` with integer jumps `h`, in which membership in
the term of index `i` is equivalent to the vanishing of all coordinates of jump less than `i`. -/
theorem exists_basis_jump_of_antitone (F : ℤ → Submodule K V) (hF : Antitone F)
    (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (h : Fin (finrank K V) → ℤ),
      ∀ i x, x ∈ F i ↔ ∀ k, h k < i → b.repr x k = 0 := by
  obtain ⟨a, ha⟩ := exists_eq_top_of_antitone_iSup_eq_top hF hex
  obtain ⟨c, hc⟩ := hF.directed_ge.exists_eq_iInf
  rw [hsep] at hc
  -- Shift the filtration to start at `a`, and use the `ℕ`-indexed adapted basis.
  obtain ⟨b, w, hw, hmem⟩ := exists_basis_weight_of_antitone (fun n : ℕ ↦ F (a + n))
    (fun m n hmn ↦ hF (by omega)) (by simpa using ha) (c - a).toNat
    (eq_bot_iff.mpr (hc ▸ hF (by omega)))
  refine ⟨b, fun k ↦ a + w k - 1, fun i x ↦ ?_⟩
  rcases le_or_gt i a with hia | hia
  · -- Below `a` the filtration is everything, and no basis vector has jump less than `i`.
    have hk (k : Fin (finrank K V)) : ¬a + (w k : ℤ) - 1 < i := by have := (hw k).1; omega
    have hi : F i = ⊤ := top_le_iff.mp (ha ▸ hF hia)
    simp [hi, hk]
  · have := hmem (i - a).toNat x
    rw [show a + ((i - a).toNat : ℤ) = i by omega] at this
    rw [this]
    exact forall_congr' fun k ↦ imp_congr_left (by dsimp only; omega)

/-- A finite increasing flag `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F N = V` admits a basis indexed by
`Fin (finrank K V)` with levels `p i` between `1` and `N`, in which every term `F l` is spanned by
the basis vectors of level at most `l`. -/
theorem exists_basis_level_of_monotone (F : ℕ → Submodule K V) (hF : Monotone F)
    (hzero : F 0 = ⊥) (N : ℕ) (hN : F N = ⊤) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → ℕ),
      (∀ i, 0 < p i ∧ p i ≤ N) ∧ ∀ l, F l = Submodule.span K (b '' {i | p i ≤ l}) := by
  -- Reverse the flag into a descending filtration and turn weights `w` into levels `N + 1 - w`.
  obtain ⟨b, w, hw, hmem⟩ := exists_basis_weight_of_antitone (fun k ↦ F (N - k))
    (fun _ _ h ↦ hF (by omega)) (by simpa using hN) N (by simpa using hzero)
  refine ⟨b, fun i ↦ N + 1 - w i, fun i ↦ by have := hw i; dsimp only; constructor <;> omega,
    fun l ↦ ?_⟩
  ext x
  rw [Basis.mem_span_image]
  rcases le_total l N with hl | hl
  · have hx := hmem (N - l) x
    rw [Nat.sub_sub_self hl] at hx
    rw [hx, Finsupp.support_subset_iff]
    exact forall_congr' fun i ↦
      imp_congr_left (by have := hw i; simp only [Set.mem_ofPred_eq]; omega)
  · -- Above `N` the flag is everything, and every basis vector has level at most `N`.
    have hFl : F l = ⊤ := top_unique (hN ▸ hF hl)
    simp only [hFl, Submodule.mem_top, true_iff]
    intro i _
    have := hw i
    simp only [Set.mem_ofPred_eq]
    omega

omit [FiniteDimensional K V] in
/-- **Bases adapted to an exhaustive increasing filtration.** An increasing filtration
`F 0 ≤ F 1 ≤ ⋯` with union `V`, with no finiteness hypothesis on `V` or on the terms, admits a basis
with levels `p` in which every term `F l` is spanned by the basis vectors of level at most `l`. -/
theorem exists_basis_level_of_iSup_eq_top (F : ℕ → Submodule K V) (hF : Monotone F)
    (htop : ⨆ l, F l = ⊤) :
    ∃ (s : Set V) (b : Basis s K V) (p : s → ℕ),
      ∀ l, F l = Submodule.span K (b '' {i | p i ≤ l}) := by
  classical
  -- Extend a basis `t l` of `F l` to a basis `t (l + 1)` of `F (l + 1)`.
  have step (l : ℕ) (t : {t : Set V // t ⊆ F l ∧ LinearIndepOn K id t}) :
      ∃ t' : {t : Set V // t ⊆ F (l + 1) ∧ LinearIndepOn K id t},
        t.val ⊆ t'.val ∧ (F (l + 1) : Set V) ⊆ Submodule.span K t'.val := by
    obtain ⟨t', ht', htt', hspan, hind⟩ := exists_linearIndepOn_id_extension t.property.2
      (t.property.1.trans (hF l.le_succ))
    exact ⟨⟨t', ht', hind⟩, htt', hspan⟩
  obtain ⟨t₀, ht₀, -, hspan₀, hind₀⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty K id) (Set.empty_subset (F 0 : Set V))
  choose next hnext hspan using step
  let t (l : ℕ) : {t : Set V // t ⊆ F l ∧ LinearIndepOn K id t} :=
    Nat.rec ⟨t₀, ht₀, hind₀⟩ next l
  have htspan (l : ℕ) : F l = Submodule.span K (t l).val :=
    le_antisymm (l.casesOn hspan₀ fun l ↦ hspan l (t l)) (Submodule.span_le.2 (t l).property.1)
  have htmono : Monotone fun l ↦ (t l).val := monotone_nat_of_le_succ fun l ↦ hnext l (t l)
  -- The union of these bases is a basis of `V`; the level of a vector is the first `l` with
  -- `v ∈ F l`.
  have hind : LinearIndepOn K id (⋃ l, (t l).val) :=
    linearIndepOn_iUnion_of_directed htmono.directed_le fun l ↦ (t l).property.2
  have hex (i : ⋃ l, (t l).val) : ∃ l, i.val ∈ F l :=
    (Set.mem_iUnion.1 i.property).imp fun l h ↦ (t l).property.1 h
  let b : Basis (⋃ l, (t l).val) K V := Basis.mk hind <| by
    simp only [id_eq, Subtype.range_coe_subtype, Set.ofPred_mem_eq, Submodule.span_iUnion,
      ← htspan, htop, le_refl]
  have hb (i) : b i = i.val := Basis.mk_apply _ _ i
  refine ⟨_, b, fun i ↦ Nat.find (hex i), fun l ↦ le_antisymm ?_ ?_⟩
  · rw [htspan l]
    refine Submodule.span_mono fun v hv ↦ ⟨⟨v, Set.mem_iUnion.2 ⟨l, hv⟩⟩, ?_, hb _⟩
    exact Nat.find_min' _ ((t l).property.1 hv)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [hb]
    exact hF hi (Nat.find_spec (hex i))

section Adapted

variable {R M ι : Type*} [AddCommMonoid M] {h : ι → ℤ}

/-- In a basis `b` adapted to `F` with jumps `h`, that is `x ∈ F i` exactly when the coordinates
of `x` of jump less than `i` vanish, the basis vector `b k` lies in `F i` for every `i ≤ h k`. -/
theorem basis_mem_of_adapted [Semiring R] [Module R M] {F : ℤ → Submodule R M} {b : Basis ι R M}
    (hb : ∀ i x, x ∈ F i ↔ ∀ k, h k < i → b.repr x k = 0)
    {i : ℤ} {k : ι} (hik : i ≤ h k) : b k ∈ F i :=
  (hb _ _).mpr fun k' hk' ↦ by
    rw [b.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    omega

/-- The dual basis of a basis `b` adapted to `F` with jumps `h` is adapted, with jumps `-h`, to the
dual filtration `j ↦ (F (1 - j))^⊥`: a linear form kills `F (1 - i)` exactly when its coordinates
of dual jump `-h k < i` vanish. -/
theorem mem_dualAnnihilator_iff_of_adapted [CommSemiring R] [Module R M] [Finite ι]
    [DecidableEq ι] {F : ℤ → Submodule R M} {b : Basis ι R M}
    (hb : ∀ i x, x ∈ F i ↔ ∀ k, h k < i → b.repr x k = 0) (i : ℤ) (μ : Module.Dual R M) :
    μ ∈ (F (1 - i)).dualAnnihilator ↔ ∀ k, -h k < i → b.dualBasis.repr μ k = 0 := by
  have := Fintype.ofFinite ι
  simp only [Submodule.mem_dualAnnihilator, Basis.dualBasis_repr]
  refine ⟨fun hμ k hk ↦ hμ _ (basis_mem_of_adapted hb (by omega)), fun hμ x hx ↦ ?_⟩
  rw [← b.sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  by_cases hk : h k < 1 - i
  · simp [(hb _ x).mp hx k hk]
  · simp [hμ k (by omega)]

end Adapted

end TauCeti
