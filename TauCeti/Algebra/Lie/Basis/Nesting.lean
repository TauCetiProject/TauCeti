/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.LowerCentralSeries
public import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Bases of Lie algebras with the nesting property

A basis `e` of a Lie algebra `L`, indexed by a linearly ordered type, has the *nesting property*
(`Module.Basis.IsNesting`) when `⁅L, e j⁆ ⊆ span {e l | j < l}` for every `j`, that is, when the
coordinate of `⁅e i, e j⁆` at `e l` vanishes whenever `l ≤ j`. This is condition (A.1) of
Green and Tao's Lemma A.2; Corwin and Greenleaf call such bases strong Malcev bases, with the order
of the basis reversed. Nesting bases are the bases in which coordinates of the second kind
`t ↦ exp(t₁ e₁) ⋯ exp(t_d e_d)` give triangular polynomial group laws on a nilpotent Lie group.

## Main results

* `Module.Basis.isNesting_iff_lie_mem_span`: the nesting property says that bracketing with any
  element sends `e j` into the span of the later basis vectors.
* `Module.Basis.IsNesting.lie_mem_span_image_Ioi`: for a nesting basis, `⁅L, T_j⁆` lies in the
  span of the basis vectors after `e j`, where `T_j = span {e l | j ≤ l}`. In particular every
  tail span `T_j` is a Lie ideal, `Module.Basis.IsNesting.tailIdeal`.
* `Module.Basis.IsNesting.lowerCentralSeries_eq_bot`: a Lie algebra with a nesting basis indexed
  by `Fin d` is nilpotent of class at most `d`.
* `Module.Basis.isNesting_iff_lie_mem_span_image_Ici`: over a reduced ring, a basis of a
  nilpotent Lie algebra has the nesting property if and only if every tail span `T_j` is stable
  under brackets with `L`; equivalently (`Module.Basis.isNesting_iff_exists_lieIdeal`), every
  `T_j` is the underlying submodule of a Lie ideal.

## References

* B. Green and T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*,
  Ann. of Math. 175 (2012), Appendix A, Lemma A.2.
* L. Corwin and F. P. Greenleaf, *Representations of nilpotent Lie groups and their applications,
  Part I*, Cambridge University Press (1990), §1.1.
-/

public section

open LieModule Set Submodule

namespace Module.Basis

variable {ι R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- If bracketing with `x` sends every basis vector `e l`, `l ∈ s`, into `span R (e '' t)`, then it
sends the whole span of these basis vectors there. -/
theorem lie_mem_span_image_of_forall {e : Basis ι R L} {x : L} {s t : Set ι}
    (H : ∀ l ∈ s, ⁅x, e l⁆ ∈ span R (e '' t)) {y : L} (hy : y ∈ span R (e '' s)) :
    ⁅x, y⁆ ∈ span R (e '' t) := by
  induction hy using span_induction with
  | mem _ hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    exact H l hl
  | zero => simp
  | add _ _ _ _ hy hz => rw [lie_add]; exact add_mem hy hz
  | smul c _ _ hy => rw [lie_smul]; exact smul_mem _ c hy

variable [LinearOrder ι]

/-- A basis `e` of a Lie algebra, indexed by a linearly ordered type, has the *nesting property*
when the coordinate of `⁅e i, e j⁆` at every index `l ≤ j` vanishes, that is,
`⁅L, e j⁆ ⊆ span {e l | j < l}` (`Module.Basis.isNesting_iff_lie_mem_span`). -/
def IsNesting (e : Basis ι R L) : Prop :=
  ∀ i j l, l ≤ j → e.repr ⁅e i, e j⁆ l = 0

/-- The nesting property, unfolded: the coordinate of `⁅e i, e j⁆` at every `l ≤ j` vanishes. -/
theorem isNesting_iff {e : Basis ι R L} :
    e.IsNesting ↔ ∀ i j l, l ≤ j → e.repr ⁅e i, e j⁆ l = 0 :=
  Iff.rfl

/-- For a nesting basis, the coordinate of `⁅e i, e j⁆` at every `l ≤ j` vanishes. -/
theorem IsNesting.repr_lie_eq_zero {e : Basis ι R L} (h : e.IsNesting) (i : ι) {j l : ι}
    (hl : l ≤ j) : e.repr ⁅e i, e j⁆ l = 0 :=
  h i j l hl

/-- The nesting property in terms of spans: bracketing any element with `e j` lands in the span
of the basis vectors `e l` with `j < l`. -/
theorem isNesting_iff_lie_mem_span {e : Basis ι R L} :
    e.IsNesting ↔ ∀ (x : L) (j : ι), ⁅x, e j⁆ ∈ span R (e '' Ioi j) := by
  have hbasis : e.IsNesting ↔ ∀ i j, ⁅e i, e j⁆ ∈ span R (e '' Ioi j) := by
    simp only [isNesting_iff, mem_span_image_iff_repr_eq_zero, mem_Ioi, not_lt]
  refine hbasis.trans ⟨fun h x j ↦ ?_, fun h i j ↦ h (e i) j⟩
  -- `⁅x, e j⁆ = -⁅e j, x⁆`, and bracketing with `e j` sends every basis vector into the span.
  rw [← lie_skew, neg_mem_iff]
  refine lie_mem_span_image_of_forall (s := univ) (fun i _ ↦ ?_) (by simp [e.span_eq])
  rw [← lie_skew, neg_mem_iff]
  exact h i j

/-- For a nesting basis, bracketing with any `x` sends the span of the basis vectors `e l`,
`l ∈ s`, into the span of the basis vectors `e m` with `m` above some element of `s`. -/
theorem IsNesting.lie_mem_span_image {e : Basis ι R L} (h : e.IsNesting) (x : L) {s t : Set ι}
    (hst : ∀ l ∈ s, Ioi l ⊆ t) {y : L} (hy : y ∈ span R (e '' s)) :
    ⁅x, y⁆ ∈ span R (e '' t) :=
  lie_mem_span_image_of_forall
    (fun l hl ↦ span_mono (image_mono (hst l hl)) (isNesting_iff_lie_mem_span.mp h x l)) hy

/-- For a nesting basis, `⁅L, span {e l | j ≤ l}⁆ ⊆ span {e l | j < l}`. -/
theorem IsNesting.lie_mem_span_image_Ioi {e : Basis ι R L} (h : e.IsNesting) (x : L) {j : ι}
    {y : L} (hy : y ∈ span R (e '' Ici j)) : ⁅x, y⁆ ∈ span R (e '' Ioi j) :=
  h.lie_mem_span_image x (fun _ hl ↦ Ioi_subset_Ioi hl) hy

/-- For a nesting basis, every tail span `span {e l | j ≤ l}` is stable under brackets with `L`,
so it is the underlying submodule of a Lie ideal. -/
theorem IsNesting.lie_mem_span_image_Ici {e : Basis ι R L} (h : e.IsNesting) (x : L) {j : ι}
    {y : L} (hy : y ∈ span R (e '' Ici j)) : ⁅x, y⁆ ∈ span R (e '' Ici j) :=
  span_mono (image_mono Ioi_subset_Ici_self) (h.lie_mem_span_image_Ioi x hy)

/-- For a nesting basis, the tail span `span {e l | j ≤ l}` as a Lie ideal. -/
noncomputable def IsNesting.tailIdeal {e : Basis ι R L} (h : e.IsNesting) (j : ι) :
    LieIdeal R L where
  toSubmodule := span R (e '' Ici j)
  lie_mem hy := h.lie_mem_span_image_Ici _ hy

/-- The underlying submodule of `Module.Basis.IsNesting.tailIdeal` is the tail span. -/
@[simp]
theorem IsNesting.toSubmodule_tailIdeal {e : Basis ι R L} (h : e.IsNesting) (j : ι) :
    (h.tailIdeal j).toSubmodule = span R (e '' Ici j) :=
  (rfl)

/-- Membership in `Module.Basis.IsNesting.tailIdeal` is membership in the tail span. -/
@[simp]
theorem IsNesting.mem_tailIdeal {e : Basis ι R L} (h : e.IsNesting) {j : ι} {y : L} :
    y ∈ h.tailIdeal j ↔ y ∈ span R (e '' Ici j) := by
  rw [← LieSubmodule.mem_toSubmodule, h.toSubmodule_tailIdeal]

/-- For a nesting basis indexed by `Fin d`, the `k`-th term of the (zero-based) lower central
series lies in the span of the basis vectors `e l` with `k ≤ l`. -/
theorem IsNesting.toSubmodule_lowerCentralSeries_le {d : ℕ} {e : Basis (Fin d) R L}
    (h : e.IsNesting) (k : ℕ) :
    (lowerCentralSeries R L L k).toSubmodule ≤ span R (e '' {l | k ≤ (l : ℕ)}) := by
  induction k with
  | zero => simp [Basis.span_eq]
  | succ k ih =>
    refine TauCeti.toSubmodule_lowerCentralSeries_succ_le fun x y hy ↦ ?_
    refine h.lie_mem_span_image x (fun l hl m hm ↦ ?_) (ih hy)
    simp only [mem_ofPred_eq, mem_Ioi, Fin.lt_def] at hl hm ⊢
    omega

/-- A Lie algebra with a nesting basis indexed by `Fin d` is nilpotent of class at most `d`. -/
theorem IsNesting.lowerCentralSeries_eq_bot {d : ℕ} {e : Basis (Fin d) R L} (h : e.IsNesting) :
    lowerCentralSeries R L L d = ⊥ := by
  have hempty : {l : Fin d | d ≤ (l : ℕ)} = ∅ := by
    ext l
    simp
  have := h.toSubmodule_lowerCentralSeries_le d
  rwa [hempty, image_empty, span_empty, le_bot_iff, LieSubmodule.toSubmodule_eq_bot] at this

/-- A Lie algebra with a nesting basis indexed by `Fin d` is nilpotent. -/
theorem IsNesting.isNilpotent {d : ℕ} {e : Basis (Fin d) R L} (h : e.IsNesting) :
    LieRing.IsNilpotent L :=
  (isNilpotent_iff R L L).mpr ⟨d, h.lowerCentralSeries_eq_bot⟩

/-- Over a reduced ring, a basis of a nilpotent Lie algebra has the nesting property if and only
if every tail span `span {e l | j ≤ l}` is stable under brackets with `L`, that is, is the
underlying submodule of a Lie ideal. -/
theorem isNesting_iff_lie_mem_span_image_Ici [IsReduced R] [LieRing.IsNilpotent L]
    {e : Basis ι R L} :
    e.IsNesting ↔ ∀ (j : ι) (x y : L), y ∈ span R (e '' Ici j) → ⁅x, y⁆ ∈ span R (e '' Ici j) := by
  refine ⟨fun h j x y hy ↦ h.lie_mem_span_image_Ici x hy, fun H ↦ ?_⟩
  rw [isNesting_iff_lie_mem_span]
  intro x j
  -- The strict tail `S = span {e l | j < l}` is stable under brackets with `L`, being spanned by
  -- the tail spans `span {e m | l ≤ m}` for `j < l`.
  have hS (z : L) {y : L} (hy : y ∈ span R (e '' Ioi j)) : ⁅z, y⁆ ∈ span R (e '' Ioi j) :=
    lie_mem_span_image_of_forall (fun l hl ↦ span_mono (image_mono (Ici_subset_Ioi.mpr hl))
      (H l z _ (subset_span (mem_image_of_mem e self_mem_Ici)))) hy
  -- Modulo `S`, bracketing with `x` multiplies `e j` by the scalar `c`.
  set c := e.repr ⁅x, e j⁆ j
  have hc : ⁅x, e j⁆ - c • e j ∈ span R (e '' Ioi j) := by
    have hT := e.mem_span_image_iff_repr_eq_zero.mp
      (H j x (e j) (subset_span (mem_image_of_mem e self_mem_Ici)))
    refine e.mem_span_image_iff_repr_eq_zero.mpr fun l hl ↦ ?_
    rcases (not_lt.mp hl).lt_or_eq with hlj | rfl
    · simp [hT l (not_le.mpr hlj), hlj.ne]
    · simp [c]
  have hpow (n : ℕ) : (toEnd R L L x ^ n) (e j) - c ^ n • e j ∈ span R (e '' Ioi j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (toEnd R L L x ^ (n + 1)) (e j) - c ^ (n + 1) • e j =
          ⁅x, (toEnd R L L x ^ n) (e j) - c ^ n • e j⁆ + c ^ n • (⁅x, e j⁆ - c • e j) := by
        simp only [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, lie_sub, lie_smul]
        module
      rw [heq]
      exact add_mem (hS x ih) (smul_mem _ _ hc)
  -- Since `ad x` is nilpotent, `c` is nilpotent, hence zero.
  obtain ⟨n, hn⟩ := isNilpotent_toEnd_of_isNilpotent R L L x
  have hcn := e.mem_span_image_iff_repr_eq_zero.mp (hpow n) j (lt_irrefl j)
  have hc0 : c = 0 := IsNilpotent.eq_zero ⟨n, by simpa [hn] using hcn⟩
  simpa [hc0] using hc

/-- Over a reduced ring, a basis of a nilpotent Lie algebra has the nesting property if and only
if every tail span `span {e l | j ≤ l}` is the underlying submodule of a Lie ideal. -/
theorem isNesting_iff_exists_lieIdeal [IsReduced R] [LieRing.IsNilpotent L] {e : Basis ι R L} :
    e.IsNesting ↔ ∀ j : ι, ∃ I : LieIdeal R L, I.toSubmodule = span R (e '' Ici j) := by
  refine ⟨fun h j ↦ ⟨h.tailIdeal j, h.toSubmodule_tailIdeal j⟩, fun H ↦ ?_⟩
  refine isNesting_iff_lie_mem_span_image_Ici.mpr fun j x y hy ↦ ?_
  obtain ⟨I, hI⟩ := H j
  rw [← hI] at hy ⊢
  exact I.lie_mem hy

end Module.Basis
