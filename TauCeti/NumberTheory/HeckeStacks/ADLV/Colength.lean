/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Length
public import TauCeti.NumberTheory.HeckeStacks.ADLV.LeadingIndex
import Mathlib.Data.Int.Interval
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Colengths of lattices and leading indices

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}` and valuation ring `O`. The
leading index `TauCeti.ADLV.leadingIndex v` of [Vie06, §2] filters `K^h` by the `O`-submodules
`TauCeti.ADLV.leadingIndexSubmodule v h c` of the vectors of leading index at least `c`, and the
successive quotients of this filtration have length at most one. So the leading indices of two
lattices `M ⊆ N` determine the length of `N / M`: it is the number of leading indices of `N` that
are not leading indices of `M` (`TauCeti.ADLV.length_quotient_comap_subtype_eq_encard`). This turns
statements about lattices into counts of integers.

## Main definitions

* `TauCeti.ADLV.leadingIndexSubmodule v h c`: the vectors of `K^h` of leading index at least `c`.

## Main results

* `TauCeti.ADLV.length_quotient_comap_subtype_eq_encard`: the length of `N / M` is the number of
  elements of `A(N) ∖ A(M)`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2.
-/

public section

namespace TauCeti.ADLV

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {h : ℕ}

/-! ### The filtration by leading index -/

variable (v h) in
/-- The `O`-submodule of the vectors of `K^h` of leading index at least `c`. -/
def leadingIndexSubmodule (c : ℤ) : Submodule (AddValuation.toValuation v).integer (Fin h → K) where
  carrier := {x | (c : WithTop ℤ) ≤ leadingIndex v x}
  add_mem' hx hy := (le_min hx hy).trans (min_le_leadingIndex_add _ _)
  zero_mem' := by simp
  smul_mem' r x hx := by
    rw [Subring.smul_def]
    exact hx.trans (leadingIndex_le_leadingIndex_smul
      ((AddValuation.mem_integer_toValuation_iff v).mp r.property) x)

@[simp]
theorem mem_leadingIndexSubmodule {c : ℤ} {x : Fin h → K} :
    x ∈ leadingIndexSubmodule v h c ↔ (c : WithTop ℤ) ≤ leadingIndex v x :=
  Iff.rfl

/-- The submodules of vectors of leading index at least `c` decrease with `c`. -/
theorem leadingIndexSubmodule_antitone : Antitone (leadingIndexSubmodule v h) :=
  fun _ _ hcd _ hx => (WithTop.coe_le_coe.mpr hcd).trans hx

/-- Intersecting a set with the vectors of leading index at least `c` keeps exactly the leading
indices `≥ c`. -/
@[simp]
theorem leadingIndices_inter_leadingIndexSubmodule (M : Set (Fin h → K)) (c : ℤ) :
    leadingIndices v (M ∩ leadingIndexSubmodule v h c) = leadingIndices v M ∩ Set.Ici c := by
  ext a
  simp only [mem_leadingIndices, Set.mem_inter_iff, SetLike.mem_coe, mem_leadingIndexSubmodule,
    Set.mem_Ici]
  constructor
  · rintro ⟨x, ⟨hx, hc⟩, ha⟩
    exact ⟨⟨x, hx, ha⟩, by simpa [ha] using hc⟩
  · rintro ⟨⟨x, hx, ha⟩, hc⟩
    exact ⟨x, ⟨hx, by simpa [ha] using hc⟩, ha⟩

/-! ### The length of a quotient of lattices -/

section Adjoin

/-! In this section `x ∈ N` has leading index `c`, which is the largest leading index of `N` that
is not a leading index of `M`. -/

variable {M N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} {b c : ℤ}
  {x : Fin h → K}

/-- A multiple `d x` with `v(d) ≠ 0` lies in `M`. -/
private theorem smul_mem_or_map_eq_zero (hMN : M ≤ N)
    (hb : ∀ y ∈ N, (b : WithTop ℤ) ≤ leadingIndex v y → y ∈ M)
    (hc : ∀ c' ∈ leadingIndices v (N : Set (Fin h → K)), c < c' →
      c' ∈ leadingIndices v (M : Set (Fin h → K)))
    (hxN : x ∈ N) (hx : leadingIndex v x = c) (d : (AddValuation.toValuation v).integer) :
    d • x ∈ M ∨ v d = 0 := by
  rw [or_iff_not_imp_right]
  intro hd
  refine mem_of_forall_mem_leadingIndices hMN hb (a := c + 1) (fun c' hc' hcc' => hc c' hc'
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

/-- Adjoining `x` to `M` gives a submodule covering `M`. -/
private theorem covBy_sup_span_singleton (hxM : x ∉ M)
    (hsmul : ∀ d : (AddValuation.toValuation v).integer, d • x ∈ M ∨ v d = 0) :
    M ⋖ M ⊔ Submodule.span _ {x} := by
  refine ⟨lt_of_le_of_ne le_sup_left fun heq => hxM ?_, fun P hMP hPM => ?_⟩
  · rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  · -- An element of `P` outside `M` is `n + d x` with `d` a unit, so `P` contains `x`.
    obtain ⟨hle, y, hyP, hyM⟩ := lt_iff_le_and_exists_mem_notMem.mp hMP
    obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.mp (hPM.le hyP)
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hd := (hsmul d).resolve_left fun hd => hyM (M.add_mem hn hd)
    refine hPM.not_ge (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
    have hd0 : (d : K) ≠ 0 := v.ne_top_iff.mp (hd.trans_ne WithTop.zero_ne_top)
    have := AddValuation.smul_mem_of_nonneg (v := v) (v.map_inv_of_map_eq_zero hd).ge
      ((Submodule.add_mem_iff_right P (hle hn)).mp hyP)
    rwa [Subring.smul_def, inv_smul_smul₀ hd0] at this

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
      rw [Subring.smul_def, leadingIndex_smul (k := 0) hd, hx]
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

/-- **Colength and leading indices.** Let `M ≤ N` be `O`-submodules of `K^h` such that the leading
indices of `N` are bounded below and `M` contains every vector of `N` of leading index at least
`b`, for instance two lattices. Then the length of `N / M` is the number of leading indices of `N`
that are not leading indices of `M`. -/
theorem length_quotient_comap_subtype_eq_encard
    {M N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} (hMN : M ≤ N) {b : ℤ}
    (hb : ∀ y ∈ N, (b : WithTop ℤ) ≤ leadingIndex v y → y ∈ M)
    (hbdd : BddBelow (leadingIndices v (N : Set (Fin h → K)))) :
    Module.length (AddValuation.toValuation v).integer (N ⧸ M.comap N.subtype) =
      (leadingIndices v (N : Set (Fin h → K)) \ leadingIndices v (M : Set (Fin h → K))).encard := by
  obtain ⟨L, hL⟩ := hbdd
  have hfin : (leadingIndices v (N : Set (Fin h → K)) \
      leadingIndices v (M : Set (Fin h → K))).Finite := by
    refine (Set.finite_Ico L b).subset fun a ha => ⟨hL ha.1, not_le.mp fun hba => ha.2 ?_⟩
    obtain ⟨x, hxN, hx⟩ := mem_leadingIndices.mp ha.1
    exact mem_leadingIndices.mpr ⟨x, hb x hxN (by rw [hx]; exact WithTop.coe_le_coe.mpr hba), hx⟩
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
      exact mem_of_forall_mem_leadingIndices hMN hb (a := c)
        (fun c' hc' _ => Set.sdiff_eq_empty.mp hempty hc') hx hc.le
    have : Subsingleton (N ⧸ M.comap N.subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr hNM)
    rw [hempty, Set.encard_empty, Module.length_eq_zero]
  | succ n ih =>
    obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ id hfin
      (Set.nonempty_of_ncard_ne_zero (by omega))
    obtain ⟨x, hxN, hx⟩ := mem_leadingIndices.mp hc.1
    have hsmul := smul_mem_or_map_eq_zero hMN hb (fun c' hc' hcc' => by
      by_contra hcM
      exact (hmax c' ⟨hc', hcM⟩).not_gt hcc') hxN hx
    have hcov := covBy_sup_span_singleton
      (fun hxM => hc.2 (mem_leadingIndices.mpr ⟨x, hxM, hx⟩)) hsmul
    have hA := leadingIndices_sup_span_singleton hc.2 hx hsmul
    set M' := M ⊔ Submodule.span _ {x}
    have hM'N : M' ≤ N := sup_le hMN ((Submodule.span_singleton_le_iff_mem _ _).mpr hxN)
    have hdiff : leadingIndices v (N : Set (Fin h → K)) \
        leadingIndices v (M' : Set (Fin h → K)) = (leadingIndices v (N : Set (Fin h → K)) \
          leadingIndices v (M : Set (Fin h → K))) \ {c} := by
      rw [hA, Set.insert_eq, Set.union_comm, Set.sdiff_sdiff]
    have hsimple := (covBy_iff_quot_is_simple hcov.le).mp hcov
    rw [TauCeti.length_quotient_comap_subtype_eq_add hcov.le hM'N, Module.length_eq_one,
      ih hM'N (fun y hy hby => hcov.le (hb y hy hby)) (by rw [hdiff]; exact hfin.sdiff)
        (by rw [hdiff, Set.ncard_sdiff_singleton_of_mem hc, hn, Nat.add_sub_cancel]),
      hdiff, add_comm, Set.encard_sdiff_singleton_add_one hc]
end TauCeti.ADLV
