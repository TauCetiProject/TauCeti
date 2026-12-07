/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.LowerCentralSeries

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
  tail span `T_j` is a Lie ideal.
* `Module.Basis.IsNesting.lowerCentralSeries_eq_bot`: a Lie algebra with a nesting basis indexed
  by `Fin d` is nilpotent of class at most `d`.
* `Module.Basis.isNesting_iff_lie_mem_span_image_Ici`: over a reduced ring, a basis of a
  nilpotent Lie algebra has the nesting property if and only if every tail span `T_j` is stable
  under brackets with `L`.

## References

* B. Green and T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*,
  Ann. of Math. 175 (2012), Appendix A, Lemma A.2.
* L. Corwin and F. P. Greenleaf, *Representations of nilpotent Lie groups and their applications,
  Part I*, Cambridge University Press (1990), §1.1.
-/

public section

open LieModule Set Submodule

namespace Module.Basis

variable {ι R L : Type*} [LinearOrder ι] [CommRing R] [LieRing L] [LieAlgebra R L]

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
  simp_rw [e.mem_span_image.trans Finsupp.support_subset_iff, mem_Ioi, not_lt]
  refine ⟨fun h x j l hl ↦ ?_, fun h i j l hl ↦ h (e i) j l hl⟩
  -- the coordinate `x ↦ e.repr ⁅x, e j⁆ l` is linear in `x` and vanishes on the basis
  induction e.mem_span x using span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i j l hl
  | zero => simp
  | add _ _ _ _ hx hy => simp [add_lie, hx, hy]
  | smul c _ _ hx => simp [smul_lie, hx]

/-- For a nesting basis, bracketing with any `x` sends the span of the basis vectors `e l`,
`l ∈ s`, into the span of the basis vectors `e m` with `m` above some element of `s`. -/
theorem IsNesting.lie_mem_span_image {e : Basis ι R L} (h : e.IsNesting) (x : L) {s t : Set ι}
    (hst : ∀ l ∈ s, Ioi l ⊆ t) {y : L} (hy : y ∈ span R (e '' s)) :
    ⁅x, y⁆ ∈ span R (e '' t) := by
  induction hy using span_induction with
  | mem _ hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    exact span_mono (image_mono (hst l hl)) (isNesting_iff_lie_mem_span.mp h x l)
  | zero => simp
  | add _ _ _ _ hy hz => rw [lie_add]; exact add_mem hy hz
  | smul c _ _ hy => rw [lie_smul]; exact smul_mem _ c hy

/-- For a nesting basis, `⁅L, span {e l | j ≤ l}⁆ ⊆ span {e l | j < l}`. -/
theorem IsNesting.lie_mem_span_image_Ioi {e : Basis ι R L} (h : e.IsNesting) (x : L) {j : ι}
    {y : L} (hy : y ∈ span R (e '' Ici j)) : ⁅x, y⁆ ∈ span R (e '' Ioi j) :=
  h.lie_mem_span_image x (fun _ hl ↦ Ioi_subset_Ioi hl) hy

/-- For a nesting basis, every tail span `span {e l | j ≤ l}` is stable under brackets with `L`,
so it is the underlying submodule of a Lie ideal. -/
theorem IsNesting.lie_mem_span_image_Ici {e : Basis ι R L} (h : e.IsNesting) (x : L) {j : ι}
    {y : L} (hy : y ∈ span R (e '' Ici j)) : ⁅x, y⁆ ∈ span R (e '' Ici j) :=
  span_mono (image_mono Ioi_subset_Ici_self) (h.lie_mem_span_image_Ioi x hy)

/-- For a nesting basis indexed by `Fin d`, the `k`-th term of the (zero-based) lower central
series lies in the span of the basis vectors `e l` with `k ≤ l`. -/
theorem IsNesting.toSubmodule_lowerCentralSeries_le {d : ℕ} {e : Basis (Fin d) R L}
    (h : e.IsNesting) (k : ℕ) :
    (lowerCentralSeries R L L k).toSubmodule ≤ span R (e '' {l | k ≤ (l : ℕ)}) := by
  induction k with
  | zero => simp [Basis.span_eq]
  | succ k ih =>
    refine TauCeti.toSubmodule_lowerCentralSeries_succ_le fun x y hy ↦ ?_
    exact h.lie_mem_span_image x
      (fun l (hl : k ≤ (l : ℕ)) m (hm : l < m) ↦ show k + 1 ≤ (m : ℕ) by omega) (ih hy)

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
  have hmem {s : Set ι} {y : L} : y ∈ span R (e '' s) ↔ ∀ l ∉ s, e.repr y l = 0 :=
    e.mem_span_image.trans Finsupp.support_subset_iff
  -- The strict tail `S = span {e l | j < l}` is stable under brackets with `L`, being spanned by
  -- the tail spans `span {e m | l ≤ m}` for `j < l`.
  have hS (z : L) {y : L} (hy : y ∈ span R (e '' Ioi j)) : ⁅z, y⁆ ∈ span R (e '' Ioi j) := by
    induction hy using span_induction with
    | mem _ hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact span_mono (image_mono (Ici_subset_Ioi.mpr hl)) (H l z _ (subset_span ⟨l, le_rfl, rfl⟩))
    | zero => simp
    | add _ _ _ _ hy hz => rw [lie_add]; exact add_mem hy hz
    | smul c _ _ hy => rw [lie_smul]; exact smul_mem _ c hy
  -- Modulo `S`, bracketing with `x` multiplies `e j` by the scalar `c`.
  set c := e.repr ⁅x, e j⁆ j
  have hc : ⁅x, e j⁆ - c • e j ∈ span R (e '' Ioi j) := by
    have hT := hmem.mp (H j x (e j) (subset_span ⟨j, le_rfl, rfl⟩))
    refine hmem.mpr fun l hl ↦ ?_
    rcases (not_lt.mp hl).lt_or_eq with hlj | rfl
    · simp [hT l (not_le.mpr hlj), hlj.ne]
    · simp [c]
  have hpow (n : ℕ) : (toEnd R L L x ^ n) (e j) - c ^ n • e j ∈ span R (e '' Ioi j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (toEnd R L L x ^ (n + 1)) (e j) - c ^ (n + 1) • e j =
          ⁅x, (toEnd R L L x ^ n) (e j) - c ^ n • e j⁆ + c ^ n • (⁅x, e j⁆ - c • e j) := by
        rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, lie_sub, lie_smul, smul_sub,
          smul_smul, pow_succ]
        abel
      rw [heq]
      exact add_mem (hS x ih) (smul_mem _ _ hc)
  -- Since `ad x` is nilpotent, `c` is nilpotent, hence zero.
  obtain ⟨n, hn⟩ := isNilpotent_toEnd_of_isNilpotent R L L x
  have hcn := hmem.mp (hpow n) j (lt_irrefl j)
  rw [hn, LinearMap.zero_apply, zero_sub, map_neg, map_smul, e.repr_self] at hcn
  have hc0 : c = 0 := IsNilpotent.eq_zero ⟨n, by simpa using hcn⟩
  simpa [hc0] using hc

end Module.Basis
