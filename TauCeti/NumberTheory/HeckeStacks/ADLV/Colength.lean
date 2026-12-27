/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Length
public import TauCeti.NumberTheory.HeckeStacks.ADLV.LeadingIndex
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.RingTheory.Valuation.Integers

/-!
# Colengths of lattices and leading indices

Let `K` be a division ring with an additive valuation `v : K → ℤ ∪ {∞}` and valuation ring `O`. The
leading index `TauCeti.ADLV.leadingIndex v` of [Vie06, §2] filters `K^h` by the `O`-submodules
`TauCeti.ADLV.leadingIndexSubmodule v h c` of the vectors of leading index at least `c`, and the
successive quotients of this filtration have length at most one. So the leading indices of two
`O`-submodules `M ⊆ N`, for instance lattices, determine the length of `N / M`: it is the number of
leading indices of `N` that are not leading indices of `M`
(`TauCeti.ADLV.length_quotient_comap_subtype_eq_encard`). This turns statements about lattices into
counts of integers. Where an element `ϖ` occurs it has valuation `v(ϖ) = 1`.

## Main results

* `TauCeti.ADLV.length_quotient_comap_subtype_eq_encard`: the length of `N / M` is the number of
  elements of `A(N) ∖ A(M)`.
* `TauCeti.ADLV.length_leadingIndexSubmodule_quotient_eq_encard`: the colength of `M` in the lattice
  of the vectors of leading index at least `c` is the number of integers `≥ c` outside `A(M)`;
  `Valuation.Integers.length_quotient_eq_encard_compl_leadingIndices` is the same statement over
  any ring of integers of `v`, such as `W(k)`.
* `Valuation.Integers.length_quotient_eq_encard_superbasicPhi_lt`: for `M` with `A(M)` bounded
  below, the numbers of integers `a ≥ c` with `φ_M(a - m) < n`, for Viehmann's function `φ_M`, are
  colengths of `bσ(M) ∩ ϖ ^ n M`.
* `TauCeti.ADLV.mem_diagonal_iff_le_leadingIndex`: the vectors of leading index at least `c` form a
  diagonal lattice.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2.
-/

public section

open scoped Pointwise

namespace TauCeti.ADLV

variable {K : Type*} [DivisionRing K] {v : AddValuation K (WithTop ℤ)} {h : ℕ}

section Adjoin

/-! In this section `x ∈ N` has leading index `c`, which is the largest leading index of `N` that
is not a leading index of `M`. -/

variable {M N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {c : ℤ}
  {x : Fin h → K}

/-- A multiple `d x` with `v(d) ≠ 0` lies in `M`. -/
private theorem smul_mem_or_map_eq_zero (hMN : M ≤ N)
    (hc : ∀ c' ∈ leadingIndices v (N : Set (Fin h → K)), c < c' →
      c' ∈ leadingIndices v (M : Set (Fin h → K)))
    (hxN : x ∈ N) (hx : leadingIndex v x = c) (d : (AddValuation.toValuation v).integer) :
    d • x ∈ M ∨ v d = 0 := by
  rw [or_iff_not_imp_right]
  intro hd
  refine mem_of_forall_mem_leadingIndices hMN (a := c + 1) (fun c' hc' hcc' => hc c' hc'
    (by omega)) (N.smul_mem d hxN) ?_
  rw [Subring.smul_def]
  have hd0 : 0 < v (d : K) :=
    ((AddValuation.mem_integer_toValuation_iff v).mp d.property).lt_of_ne' hd
  induction hk : v (d : K) using WithTop.recTopCoe with
  | top => simp [v.top_iff.mp hk]
  | coe k =>
    rw [hk, WithTop.coe_pos] at hd0
    have hh : (0 : ℤ) < h := by
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · rw [Subsingleton.elim x 0, leadingIndex_zero] at hx
        exact absurd hx WithTop.top_ne_coe
      · exact_mod_cast hh
    rw [leadingIndex_smul hk, hx, ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith [mul_pos hh hd0]

/-- Adjoining `x` to `M` adds exactly its leading index. -/
private theorem leadingIndices_sup_span_singleton
    (hcM : c ∉ leadingIndices v (M : Set (Fin h → K))) (hx : leadingIndex v x = c)
    (hsmul : ∀ d : (AddValuation.toValuation v).integer, d • x ∈ M ∨ v d = 0) :
    leadingIndices v ((M ⊔ Submodule.span _ {x} : Submodule _ _) : Set (Fin h → K)) =
      insert c (leadingIndices v (M : Set (Fin h → K))) := by
  ext a
  simp only [Set.mem_insert_iff, mem_leadingIndices, SetLike.mem_coe]
  constructor
  · rintro ⟨z, hz, ha⟩
    obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rcases hsmul d with hd | hd
    · exact Or.inr ⟨_, M.add_mem hn hd, ha⟩
    have hdx : leadingIndex v (d • x) = c := by
      rw [Subring.smul_def, leadingIndex_smul (k := 0) (hd.trans WithTop.coe_zero.symm), hx]
      simp
    -- The leading index of `n` is not `c`, so `n + d x` has the smaller of the two.
    rcases lt_trichotomy (leadingIndex v n) c with hlt | heq | hgt
    · rw [leadingIndex_add_eq_left_of_lt (hlt.trans_eq hdx.symm)] at ha
      exact Or.inr ⟨n, hn, ha⟩
    · exact absurd (mem_leadingIndices.mpr ⟨n, hn, heq⟩) hcM
    · rw [add_comm, leadingIndex_add_eq_left_of_lt (hdx.trans_lt hgt), hdx, WithTop.coe_inj] at ha
      exact Or.inl ha.symm
  · rintro (rfl | ⟨n, hn, ha⟩)
    · exact ⟨x, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), hx⟩
    · exact ⟨n, Submodule.mem_sup_left hn, ha⟩

end Adjoin

/-- A finite set of leading indices of `N` that are not leading indices of `M` has at most as many
elements as the length of `N / M`. -/
private theorem card_le_length_quotient_comap_subtype
    {M N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} (hMN : M ≤ N) (t : Finset ℤ)
    (ht : (t : Set ℤ) ⊆
      leadingIndices v (N : Set (Fin h → K)) \ leadingIndices v (M : Set (Fin h → K))) :
    (t.card : ℕ∞) ≤ Module.length (AddValuation.toValuation v).integer (N ⧸ M.comap N.subtype) := by
  induction t using Finset.induction_on_max generalizing M with
  | empty => simp
  | insert c t hlt ih =>
    have hc := ht (Finset.mem_coe.mpr (Finset.mem_insert_self c t))
    -- Adjoin to `M` the vectors of `N` of leading index at least `c`.
    set M' := M ⊔ N ⊓ leadingIndexSubmodule v h c
    have hM'N : M' ≤ N := sup_le hMN inf_le_left
    have hM : ¬ M' ≤ M := fun hle => by
      obtain ⟨x, hxN, hx⟩ := mem_leadingIndices.mp hc.1
      exact hc.2 (mem_leadingIndices.mpr
        ⟨x, hle (Submodule.mem_sup_right ⟨hxN, mem_leadingIndexSubmodule.mpr hx.ge⟩), hx⟩)
    -- This adds no leading index below `c`.
    have ht' : (t : Set ℤ) ⊆
        leadingIndices v (N : Set (Fin h → K)) \ leadingIndices v (M' : Set (Fin h → K)) := by
      refine fun a ha => ⟨(ht (Finset.mem_insert_of_mem ha)).1, fun haM' => ?_⟩
      obtain ⟨z, hz, hza⟩ := mem_leadingIndices.mp haM'
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      have hay : leadingIndex v (x + y) < leadingIndex v (-y) := by
        rw [hza, leadingIndex_neg]
        exact (WithTop.coe_lt_coe.mpr (hlt a ha)).trans_le (mem_leadingIndexSubmodule.mp hy.2)
      refine (ht (Finset.mem_insert_of_mem ha)).2 (mem_leadingIndices.mpr ⟨x, hx, ?_⟩)
      rw [← hza, ← leadingIndex_add_eq_left_of_lt hay, add_neg_cancel_right]
    rw [Finset.card_insert_of_notMem fun hct => (hlt c hct).false, Nat.cast_add, Nat.cast_one,
      add_comm, TauCeti.length_quotient_comap_subtype_eq_add le_sup_left hM'N]
    refine add_le_add (Order.one_le_iff_ne_zero.mpr fun h0 => hM ?_) (ih hM'N ht')
    rwa [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
      Submodule.comap_subtype_eq_top] at h0

/-- **Colength and leading indices.** For `O`-submodules `M ≤ N` of `K^h`, for instance two
lattices, the length of `N / M` is the number of leading indices of `N` that are not leading indices
of `M`. Both sides may be infinite. -/
theorem length_quotient_comap_subtype_eq_encard
    {M N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} (hMN : M ≤ N) :
    Module.length (AddValuation.toValuation v).integer (N ⧸ M.comap N.subtype) =
      (leadingIndices v (N : Set (Fin h → K)) \ leadingIndices v (M : Set (Fin h → K))).encard := by
  by_cases hfin : (leadingIndices v (N : Set (Fin h → K)) \
      leadingIndices v (M : Set (Fin h → K))).Finite
  swap
  · rw [Set.encard_eq_top hfin]
    refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
    obtain ⟨t, ht, rfl⟩ := Set.Infinite.exists_subset_card_eq hfin n
    exact card_le_length_quotient_comap_subtype hMN t ht
  -- Adjoin to `M` a vector of `N` whose leading index is the largest one missing from `A(M)`.
  induction hn : (leadingIndices v (N : Set (Fin h → K)) \
    leadingIndices v (M : Set (Fin h → K))).ncard generalizing M with
  | zero =>
    have hempty := (Set.ncard_eq_zero hfin).mp hn
    have hNM : N ≤ M := fun x hx => by
      by_cases hx0 : x = 0
      · rw [hx0]
        exact M.zero_mem
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (leadingIndex_ne_top_iff.mpr hx0)
      exact mem_of_forall_mem_leadingIndices hMN (a := c)
        (fun c' hc' _ => Set.sdiff_eq_empty.mp hempty hc') hx hc.le
    have : Subsingleton (N ⧸ M.comap N.subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr hNM)
    rw [hempty, Set.encard_empty, Module.length_eq_zero]
  | succ n ih =>
    obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ id hfin
      (Set.nonempty_of_ncard_ne_zero (by omega))
    obtain ⟨x, hxN, hx⟩ := mem_leadingIndices.mp hc.1
    have hsmul := smul_mem_or_map_eq_zero hMN (fun c' hc' hcc' => by
      by_contra hcM
      exact (hmax c' ⟨hc', hcM⟩).not_gt hcc') hxN hx
    have hcov := AddValuation.covBy_sup_span_singleton
      (fun hxM => hc.2 (mem_leadingIndices.mpr ⟨x, hxM, hx⟩))
      fun d hd => (hsmul d).resolve_right hd
    have hA := leadingIndices_sup_span_singleton hc.2 hx hsmul
    set M' := M ⊔ Submodule.span _ {x}
    have hM'N : M' ≤ N := sup_le hMN ((Submodule.span_singleton_le_iff_mem _ _).mpr hxN)
    have hdiff : leadingIndices v (N : Set (Fin h → K)) \
        leadingIndices v (M' : Set (Fin h → K)) = (leadingIndices v (N : Set (Fin h → K)) \
          leadingIndices v (M : Set (Fin h → K))) \ {c} := by
      rw [hA, Set.insert_eq, Set.union_comm, Set.sdiff_sdiff]
    have hsimple := (covBy_iff_quot_is_simple hcov.le).mp hcov
    rw [TauCeti.length_quotient_comap_subtype_eq_add hcov.le hM'N, Module.length_eq_one,
      ih hM'N (by rw [hdiff]; exact hfin.sdiff)
        (by rw [hdiff, Set.ncard_sdiff_singleton_of_mem hc, hn, Nat.add_sub_cancel]),
      hdiff, add_comm, Set.encard_sdiff_singleton_add_one hc]

/-- If `v(ϖ) = 1` for some `ϖ`, the colength of `M` in the lattice of the vectors of leading index
at least `c` is the number of integers `≥ c` that are not leading indices of `M`. -/
theorem length_leadingIndexSubmodule_quotient_eq_encard [NeZero h] {ϖ : K} (hϖ : v ϖ = 1)
    (M : Submodule (AddValuation.toValuation v).integer (Fin h → K)) (c : ℤ) :
    Module.length (AddValuation.toValuation v).integer
      (leadingIndexSubmodule v h c ⧸ M.comap (leadingIndexSubmodule v h c).subtype) =
      ((leadingIndices v (M : Set (Fin h → K)))ᶜ ∩ Set.Ici c).encard := by
  have hcomap : M.comap (leadingIndexSubmodule v h c).subtype =
      (M ⊓ leadingIndexSubmodule v h c).comap (leadingIndexSubmodule v h c).subtype := by
    ext; simp
  have huniv := leadingIndices_inter_leadingIndexSubmodule (v := v) (h := h) Set.univ c
  rw [Set.univ_inter, leadingIndices_univ hϖ, Set.univ_inter] at huniv
  rw [(Submodule.quotEquivOfEq _ _ hcomap).length_eq,
    length_quotient_comap_subtype_eq_encard inf_le_right, Submodule.coe_inf,
    leadingIndices_inter_leadingIndexSubmodule, huniv]
  congr 1
  ext a
  simp [and_comm]

section Integers

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {R : Type*} [CommRing R]
  [Algebra R K]

/-- The colength formula `TauCeti.ADLV.length_leadingIndexSubmodule_quotient_eq_encard` over any
ring `R` of integers of `v`: if `v(ϖ) = 1` for some `ϖ` and `F` consists of the vectors of leading
index at least `c`, then the length of `F / (F ∩ M)` is the number of integers `≥ c` that are not
leading indices of `M`. -/
theorem _root_.Valuation.Integers.length_quotient_eq_encard_compl_leadingIndices [NeZero h]
    (hR : (AddValuation.toValuation v).Integers R) {ϖ : K} (hϖ : v ϖ = 1) {c : ℤ}
    {F M : Submodule R (Fin h → K)} (hF : ∀ x, x ∈ F ↔ (c : WithTop ℤ) ≤ leadingIndex v x) :
    Module.length R (F ⧸ M.comap F.subtype) =
      ((leadingIndices v (M : Set (Fin h → K)))ᶜ ∩ Set.Ici c).encard := by
  -- `R` is isomorphic to the valuation ring `O` of `v`, and `F` and `M` are `O`-submodules.
  let O := (AddValuation.toValuation v).integer
  let : Algebra R O := hR.equivInteger.toRingHom.toAlgebra
  have : IsScalarTower R O (Fin h → K) := .of_algebraMap_smul fun r x ↦ by
    ext i
    rw [Pi.smul_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, RingEquiv.coe_toRingHom,
      hR.coe_equivInteger_apply]
  have hsurj : Function.Surjective (algebraMap R O) := hR.equivInteger.surjective
  obtain ⟨M, rfl⟩ : ∃ M' : Submodule O (Fin h → K), M'.restrictScalars R = M :=
    ⟨{ M with
        smul_mem' := fun r x hx ↦ by
          obtain ⟨r, rfl⟩ := hsurj r
          rw [algebraMap_smul]
          exact M.smul_mem r hx }, rfl⟩
  obtain rfl : F = (leadingIndexSubmodule v h c).restrictScalars R :=
    Submodule.ext fun x ↦ (hF x).trans mem_leadingIndexSubmodule.symm
  rw [Submodule.coe_restrictScalars, ← length_leadingIndexSubmodule_quotient_eq_encard hϖ M c]
  exact (Submodule.Quotient.restrictScalarsEquiv R
    (M.comap (leadingIndexSubmodule v h c).subtype)).length_eq.trans
      (Module.length_eq_of_surjective hsurj)

/-- **Viehmann's function counts colengths.** Let `R` be a ring of integers of `v` and `v(ϖ) = 1`,
let `M` be an `R`-submodule of `K^h` with `A(M)` bounded below, and let `F` be the lattice of the
vectors of leading index at least `c`. The colength in `F` of `F ∩ bσ(M) ∩ ϖ ^ n M` is the number of
`a` with `c ≤ a` and `φ_M(a - m) < n`. -/
theorem _root_.Valuation.Integers.length_quotient_eq_encard_superbasicPhi_lt [NeZero h]
    {σ : K →+* K} {M : Submodule R (Fin h → K)} {ϖ : R} {m : ℕ}
    (hR : (AddValuation.toValuation v).Integers R)
    (hϖ : v (algebraMap R K ϖ) = 1) (hσ : ∀ c, v (σ c) = v c)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K)))) {c : ℤ} (n : ℕ)
    {F P : Submodule R (Fin h → K)} (hF : ∀ x, x ∈ F ↔ (c : WithTop ℤ) ≤ leadingIndex v x)
    (hP : (P : Set (Fin h → K)) = superbasicFrobenius m σ (algebraMap R K ϖ) '' M ∩
      (↑(ϖ ^ n • M) : Set (Fin h → K))) :
    Module.length R (F ⧸ P.comap F.subtype) =
      ({a | M.superbasicPhi v σ ϖ m (a - m) < (n : WithBot ℕ)} ∩ Set.Ici c).encard := by
  have hS : (leadingIndices v (P : Set (Fin h → K)))ᶜ =
      {a | M.superbasicPhi v σ ϖ m (a - m) < (n : WithBot ℕ)} := by
    ext a
    have := Submodule.coe_le_superbasicPhi_iff_add_mem_leadingIndices
      (m := m) (n := n) (a := a - m) hϖ hσ hbdd
    rw [sub_add_cancel, ← hP] at this
    exact (not_congr this.symm).trans not_le
  rw [hR.length_quotient_eq_encard_compl_leadingIndices hϖ hF, hS]

end Integers

section Lattice

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {R : Type*} [CommRing R]
  [Algebra R K]

/-- Let `R` be the ring of integers of `v` and `v(ϖ) = 1`. The vectors of leading index at least `c`
form a diagonal lattice over `R`. -/
theorem mem_diagonal_iff_le_leadingIndex [FaithfulSMul R K]
    (hR : (AddValuation.toValuation v).Integers R) {ϖ : R} (hϖ : v (algebraMap R K ϖ) = 1)
    (hξ : IsUnit (algebraMap R K ϖ)) (c : ℤ) {x : Fin h → K} :
    x ∈ ProjectiveLattice.diagonal (fun i : Fin h ↦ -((i - c) / h)) hξ ↔
      (c : WithTop ℤ) ≤ leadingIndex v x := by
  rw [ProjectiveLattice.mem_diagonal_iff_forall_le hR hϖ, le_leadingIndex_iff]
  refine forall_congr' fun i ↦ ?_
  have hh : (0 : ℤ) < h := by exact_mod_cast i.pos
  induction v (x i) using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe, neg_le, Int.le_ediv_iff_mul_le hh]
    constructor <;> intro <;> linarith

end Lattice

end TauCeti.ADLV
