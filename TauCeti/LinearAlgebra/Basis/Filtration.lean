/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.Module.Filtration.Finrank
import TauCeti.Order.Directed

/-!
# Bases adapted to a finite descending filtration

A finite descending filtration of a finite-dimensional vector space over a division ring admits a
basis, indexed by `Fin (finrank K V)`, with positive integer weights: its `k`-th term consists
exactly of vectors whose coordinates of weight at most `k` vanish. Equivalently, it is spanned by
the basis vectors of weight greater than `k`.

This supplies adapted bases for filtrations such as the lower central series of a nilpotent Lie
algebra. The construction splits off a complement `C` of the first positive-index term `W`
(`Submodule.exists_isCompl`) and combines an adapted basis of `W` with a basis of `C` through
`Submodule.prodEquivOfIsCompl`. Repeated terms and the zero space are allowed. Read backwards,
this gives a finite increasing flag `0 = F 0 ≤ ⋯ ≤ F N = V` a basis with levels in which each
`F l` is spanned by the basis vectors of level at most `l`
(`TauCeti.exists_basis_level_of_monotone`).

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

/-- A finite descending filtration admits a basis indexed by `Fin (finrank K V)` with positive
bounded weights, in which membership in a filtration term is equivalent to the vanishing of all
lower-weight coordinates. -/
theorem exists_basis_weight_of_antitone (F : ℕ → Submodule K V) (hF : Antitone F)
    (hzero : F 0 = ⊤) (N : ℕ) (hN : F N = ⊥) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℕ),
      (∀ i, 0 < w i ∧ w i ≤ N) ∧
      ∀ k x, x ∈ F k ↔ ∀ i, w i ≤ k → b.repr x i = 0 := by
  -- Build an adapted basis with an arbitrary finite index type, then reindex it by `Fin`.
  suffices ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K V) (w : ι → ℕ),
      (∀ i, 0 < w i ∧ w i ≤ N) ∧ ∀ k x, x ∈ F k ↔ ∀ i, w i ≤ k → b.repr x i = 0 by
    obtain ⟨ι, _, b, w, hw, hmem⟩ := this
    let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
    refine ⟨b.reindex e, w ∘ e.symm, fun i ↦ hw _, fun k x ↦ ?_⟩
    simpa [hmem] using e.symm.forall_congr_right.symm
  induction N generalizing V with
  | zero =>
    have : Subsingleton V := (Submodule.subsingleton_iff K).mp
      (subsingleton_of_bot_eq_top (hN.symm.trans hzero))
    refine ⟨PEmpty, inferInstance, Basis.empty V, PEmpty.elim, fun i ↦ i.elim, fun k x ↦ ?_⟩
    simp [Subsingleton.eq_zero x]
  | succ N ih =>
    -- Split `V = W ⊕ C` with `W = F 1`, take an adapted basis of `W` for the shifted
    -- filtration, and give every vector of a basis of `C` weight `1`.
    let W := F 1
    obtain ⟨C, hC⟩ := W.exists_isCompl
    let G : ℕ → Submodule K W := fun k ↦ (F (k + 1)).comap W.subtype
    have hG : Antitone G := fun a b hab ↦ Submodule.comap_mono (hF (by omega))
    have hGzero : G 0 = ⊤ := by ext x; simp [G, W]
    have hGN : G N = ⊥ := by simp [G, hN, Submodule.ker_subtype]
    obtain ⟨ι, _, bW, wW, hweight, hmem⟩ := ih G hG hGzero hGN
    let e := W.prodEquivOfIsCompl C hC
    let b := (bW.prod (Module.finBasis K C)).map e
    let w : ι ⊕ Fin (finrank K C) → ℕ := Sum.elim (fun i ↦ wW i + 1) (fun _ ↦ 1)
    refine ⟨_, inferInstance, b, w, ?_, ?_⟩
    · rintro (i | i) <;> simp [w, hweight]
    · rintro (_ | k) x
      · -- Every weight is positive, so the zero-index condition is vacuous.
        have hw0 : ∀ i, ¬w i ≤ 0 := by rintro (_ | _) <;> simp [w]
        simp [hzero, hw0]
      · have hsymm (y : W) : e.symm y = (y, 0) := W.prodEquivOfIsCompl_symm_apply_left C hC y
        constructor
        · intro hx
          have hxW : x ∈ W := hF (by omega) hx
          rintro (i | i) hi
          · simpa [b, hsymm ⟨x, hxW⟩] using (hmem k ⟨x, hxW⟩).mp hx i (by simpa [w] using hi)
          · simp [b, hsymm ⟨x, hxW⟩]
        · intro hx
          have hxW : x ∈ W := (W.prodEquivOfIsCompl_symm_apply_snd_eq_zero C hC).mp <|
            (Module.finBasis K C).repr.injective <| Finsupp.ext fun j ↦ by
              simpa [b, e] using hx (.inr j) (by simp [w])
          refine (hmem k ⟨x, hxW⟩).mpr fun i hi ↦ ?_
          simpa [b, hsymm ⟨x, hxW⟩] using hx (.inl i) (by simpa [w] using hi)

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
    rw [hx]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · by_contra hpi
      exact Finsupp.mem_support_iff.1 hi (h i (by simp only [Set.mem_ofPred_eq] at hpi; omega))
    · by_contra hne
      have := h (Finsupp.mem_support_iff.2 hne)
      simp only [Set.mem_ofPred_eq] at this
      omega
  · -- Above `N` the flag is everything, and every basis vector has level at most `N`.
    have hFl : F l = ⊤ := top_unique (hN ▸ hF hl)
    simp only [hFl, Submodule.mem_top, true_iff]
    intro i _
    have := hw i
    simp only [Set.mem_ofPred_eq]
    omega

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
