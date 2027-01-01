/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Projection

/-!
# Simultaneous rounding against integer vectors spanning saturated sublattices

Let `A` be a finite set of integer vectors `a : ι → ℤ` such that every subset `B ⊆ A` spans a
saturated sublattice of `ℤ^ι`: the quotient of `ℤ^ι` by the span of `B` is torsion-free. Then
every real (or rational) linear functional can be rounded simultaneously on all of `A`: for every
`w : ι → K`, `K` a linearly ordered field with a floor function, there is an integer vector `y`
with `|y ⬝ᵥ a - w ⬝ᵥ a| < 1` for every `a ∈ A`
(`TauCeti.exists_forall_abs_intCast_dotProduct_sub_lt_one`). Equivalently, `y ⬝ᵥ a` is `⌊w ⬝ᵥ a⌋`
or `⌈w ⬝ᵥ a⌉` for every `a ∈ A`.

In other words, the polyhedron of `x` with `⌊w ⬝ᵥ a⌋ ≤ x ⬝ᵥ a ≤ ⌈w ⬝ᵥ a⌉` for `a ∈ A` contains
an integer point. This is the kind of integrality enjoyed by polyhedra defined by unimodular
systems, but the proof here produces the integer point directly, without passing through vertices
(the polyhedron has none when `A` does not span). It moves `w` along a direction orthogonal to
those `a` at which `w ⬝ᵥ a` is already an integer until one more value becomes an integer. The
direction exists because the span of those `a` has a torsion-free quotient, so an `a` at which
`w ⬝ᵥ a` is not an integer is separated from it by an integer functional. Once all values are
integers, the functional `a ↦ w ⬝ᵥ a` is integral on the span of `A`, which has a projective
quotient, so it extends to an integer functional on `ℤ^ι`, an integer vector.

Without the hypothesis the conclusion fails: for `A = {(1, 1), (1, -1)}`, whose span has index
`2`, and `w = (1/2, 1/2)`, an integer `y` would need `y₁ + y₂ = 1` and `y₁ - y₂ = 0`, although
`y₁ + y₂` and `y₁ - y₂` have the same parity.

## Main results

* `TauCeti.exists_forall_abs_intCast_dotProduct_sub_lt_one`: simultaneous rounding.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapters 19 and 21, for
  the integrality of polyhedra defined by (totally) unimodular systems. A related result in Tau
  Ceti is the theorem of Veinott and Dantzig,
  `Matrix.forall_det_mem_iff_forall_extremePoints_partitionPolyhedron`.
-/

public section

open Finset

namespace TauCeti

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The pairing of `w : ι → K` with integer vectors, as a `ℤ`-linear map. -/
private def pairing (w : ι → K) : (ι → ℤ) →ₗ[ℤ] K :=
  dotProductBilin K ℤ w ∘ₗ (Algebra.linearMap ℤ K).compLeft ι

private theorem pairing_apply (w : ι → K) (a : ι → ℤ) : pairing w a = w ⬝ᵥ (Int.cast ∘ a) :=
  rfl

private theorem pairing_add_smul (w d : ι → K) (t : K) (a : ι → ℤ) :
    pairing (w + t • d) a = pairing w a + t * pairing d a := by
  simp [pairing_apply, add_dotProduct, smul_dotProduct]

/-- The range of `Algebra.linearMap ℤ K` is the set of integers in `K`. -/
private theorem mem_range_algebraLinearMap_iff {x : K} :
    x ∈ LinearMap.range (Algebra.linearMap ℤ K) ↔ x ∈ Set.range ((↑) : ℤ → K) := by
  rw [← SetLike.mem_coe, LinearMap.coe_range, Algebra.coe_linearMap, algebraMap_int_eq,
    Int.coe_castRingHom]

/-- If `w` pairs integrally with every vector of `T`, it pairs integrally with their span. -/
private theorem pairing_mem_range_of_mem_span {w : ι → K} {T : Set (ι → ℤ)}
    (hT : ∀ t ∈ T, pairing w t ∈ Set.range ((↑) : ℤ → K)) {v : ι → ℤ}
    (hv : v ∈ Submodule.span ℤ T) : pairing w v ∈ LinearMap.range (Algebra.linearMap ℤ K) :=
  Submodule.mem_comap.mp <| Submodule.span_le.mpr
    (fun t ht ↦ Submodule.mem_comap.mpr (mem_range_algebraLinearMap_iff.mpr (hT t ht))) hv

variable [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The time `t ≥ 0` at which `q + t c` reaches the ceiling of `q` if `c > 0`, or its floor if
`c < 0`. -/
private def hitTime (q c : K) : K :=
  ((if 0 < c then (⌈q⌉ : K) else ⌊q⌋) - q) / c

private theorem hitTime_pos {q c : K} (hq : q ∉ Set.range ((↑) : ℤ → K)) (hc : c ≠ 0) :
    0 < hitTime q c := by
  have hfl : (⌊q⌋ : K) < q := (Int.floor_le _).lt_of_ne fun h ↦ hq ⟨_, h⟩
  have hce : q < ⌈q⌉ := (Int.le_ceil _).lt_of_ne' fun h ↦ hq ⟨_, h⟩
  rcases hc.lt_or_gt with h | h
  · simpa [hitTime, h.not_gt] using div_pos_of_neg_of_neg (sub_neg.mpr hfl) h
  · simpa [hitTime, h] using div_pos (sub_pos.mpr hce) h

omit [IsStrictOrderedRing K] in
private theorem add_hitTime_mul_mem_range (q : K) {c : K} (hc : c ≠ 0) :
    q + hitTime q c * c ∈ Set.range ((↑) : ℤ → K) := by
  rw [hitTime, div_mul_cancel₀ _ hc]
  split_ifs
  · exact ⟨⌈q⌉, by ring⟩
  · exact ⟨⌊q⌋, by ring⟩

/-- Before the hitting time, `q + t c` stays between the floor and the ceiling of `q`. -/
private theorem floor_le_add_mul_and_le_ceil {q c t : K} (ht : 0 ≤ t) (hts : t ≤ hitTime q c) :
    (⌊q⌋ : K) ≤ q + t * c ∧ q + t * c ≤ ⌈q⌉ := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · have hs : hitTime q c * c = ⌊q⌋ - q := by
      simp [hitTime, h.not_gt, div_mul_cancel₀ _ h.ne]
    exact ⟨by nlinarith [mul_le_mul_of_nonpos_right hts h.le],
      by nlinarith [Int.le_ceil q, mul_nonpos_of_nonneg_of_nonpos ht h.le]⟩
  · simp [Int.floor_le, Int.le_ceil]
  · have hs : hitTime q c * c = ⌈q⌉ - q := by
      simp [hitTime, h, div_mul_cancel₀ _ h.ne']
    exact ⟨by nlinarith [Int.floor_le q, mul_nonneg ht h.le],
      by nlinarith [mul_le_mul_of_nonneg_right hts h.le]⟩

open scoped Classical in
/-- One step of the rounding: if `w` pairs non-integrally with some `a₀ ∈ A`, it can be moved,
keeping each value `w ⬝ᵥ a` between its floor and its ceiling, so that strictly fewer vectors of
`A` pair non-integrally. -/
private theorem exists_lt_card_filter_not_mem_range {A : Finset (ι → ℤ)}
    (hA : ∀ B ⊆ A, Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ Submodule.span ℤ (B : Set (ι → ℤ))))
    (w : ι → K) {a₀ : ι → ℤ} (ha₀ : a₀ ∈ A) (hw : pairing w a₀ ∉ Set.range ((↑) : ℤ → K)) :
    ∃ w' : ι → K,
      (∀ a ∈ A, (⌊pairing w a⌋ : K) ≤ pairing w' a ∧ pairing w' a ≤ ⌈pairing w a⌉) ∧
      #{a ∈ A | pairing w' a ∉ Set.range ((↑) : ℤ → K)} <
        #{a ∈ A | pairing w a ∉ Set.range ((↑) : ℤ → K)} := by
  -- `T` is the set of vectors of `A` pairing integrally with `w`; its span `p` is saturated.
  set T : Finset (ι → ℤ) := {a ∈ A | pairing w a ∈ Set.range ((↑) : ℤ → K)}
  set p := Submodule.span ℤ (T : Set (ι → ℤ))
  have := hA T (filter_subset _ _)
  have ha₀p : a₀ ∉ p := fun h ↦
    hw (mem_range_algebraLinearMap_iff.mp
      (pairing_mem_range_of_mem_span (fun t ht ↦ (mem_filter.mp ht).2) h))
  -- An integer functional `f` vanishes on `T` but not at `a₀`.
  obtain ⟨f, hfa₀, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha₀p inferInstance
  have hfT {a : ι → ℤ} (ha : a ∈ A) (hint : pairing w a ∈ Set.range ((↑) : ℤ → K)) :
      f a = 0 := by
    have : f a ∈ p.map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span (mem_filter.mpr ⟨ha, hint⟩))
    simpa [hfp] using this
  -- `d` is the direction of `f`, and `w` moves along `d` until a first new vector pairs
  -- integrally.
  set d : ι → K := Int.cast ∘ (dotProductEquiv ℤ ι).symm f
  have hd (a : ι → ℤ) : pairing d a = f a := by
    rw [← (dotProductEquiv ℤ ι).apply_symm_apply f, dotProductEquiv_apply_apply, pairing_apply]
    simp [d, dotProduct]
  set s : (ι → ℤ) → K := fun a ↦ hitTime (pairing w a) (f a)
  obtain ⟨a₁, ha₁, hmin⟩ := exists_min_image {a ∈ A | f a ≠ 0} s ⟨a₀, by simp [ha₀, hfa₀]⟩
  obtain ⟨ha₁A, hfa₁⟩ := mem_filter.mp ha₁
  have hfa₁' : (f a₁ : K) ≠ 0 := Int.cast_ne_zero.mpr hfa₁
  have ht : 0 < s a₁ := hitTime_pos (fun h ↦ hfa₁ (hfT ha₁A h)) hfa₁'
  refine ⟨w + s a₁ • d, fun a ha ↦ ?_, card_lt_card ?_⟩
  · rw [pairing_add_smul, hd]
    by_cases hfa : f a = 0
    · simp [hfa, Int.floor_le, Int.le_ceil]
    exact floor_le_add_mul_and_le_ceil ht.le (hmin a (mem_filter.mpr ⟨ha, hfa⟩))
  · -- Vectors pairing integrally with `w` still do, and `a₁` now does too.
    have hkeep {a : ι → ℤ} (ha : a ∈ A) (hint : pairing w a ∈ Set.range ((↑) : ℤ → K)) :
        pairing (w + s a₁ • d) a = pairing w a := by
      simp [pairing_add_smul, hd, hfT ha hint]
    refine (ssubset_iff_of_subset fun a ha ↦ ?_).mpr ⟨a₁, ?_, ?_⟩
    · obtain ⟨haA, hna⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨haA, fun hint ↦ hna (hkeep haA hint ▸ hint)⟩
    · exact mem_filter.mpr ⟨ha₁A, fun hint ↦ hfa₁ (hfT ha₁A hint)⟩
    · rw [mem_filter, pairing_add_smul, hd]
      exact fun h ↦ h.2 (add_hitTime_mul_mem_range _ hfa₁')

/-- Every `w` can be moved to pair integrally with all of `A`, keeping each value `w ⬝ᵥ a` between
its floor and its ceiling. -/
private theorem exists_forall_mem_range {A : Finset (ι → ℤ)}
    (hA : ∀ B ⊆ A, Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ Submodule.span ℤ (B : Set (ι → ℤ))))
    (w : ι → K) :
    ∃ w' : ι → K,
      (∀ a ∈ A, (⌊pairing w a⌋ : K) ≤ pairing w' a ∧ pairing w' a ≤ ⌈pairing w a⌉) ∧
      ∀ a ∈ A, pairing w' a ∈ Set.range ((↑) : ℤ → K) := by
  classical
  induction h : #{a ∈ A | pairing w a ∉ Set.range ((↑) : ℤ → K)} using Nat.strong_induction_on
    generalizing w with
  | _ n ih =>
    by_cases hall : ∀ a ∈ A, pairing w a ∈ Set.range ((↑) : ℤ → K)
    · exact ⟨w, fun a _ ↦ ⟨Int.floor_le _, Int.le_ceil _⟩, hall⟩
    push Not at hall
    obtain ⟨a₀, ha₀, hw⟩ := hall
    obtain ⟨w₁, hb, hlt⟩ := exists_lt_card_filter_not_mem_range hA w ha₀ hw
    obtain ⟨w', hb', hint⟩ := ih _ (h ▸ hlt) w₁ rfl
    -- `⌊w ⬝ᵥ a⌋ ≤ ⌊w₁ ⬝ᵥ a⌋` and `⌈w₁ ⬝ᵥ a⌉ ≤ ⌈w ⬝ᵥ a⌉`, as `w₁ ⬝ᵥ a` lies between them.
    exact ⟨w', fun a ha ↦ ⟨(Int.cast_le.mpr (Int.le_floor.mpr (hb a ha).1)).trans (hb' a ha).1,
      (hb' a ha).2.trans (Int.cast_le.mpr (Int.ceil_le.mpr (hb a ha).2))⟩, hint⟩

/-- **Simultaneous rounding.** Let `A` be a finite set of integer vectors every subset of which
spans a sublattice of `ℤ^ι` with torsion-free quotient. Then every `w : ι → K` is within `1` of
an integer vector `y` on all of `A`: `|y ⬝ᵥ a - w ⬝ᵥ a| < 1` for every `a ∈ A`, that is,
`y ⬝ᵥ a` is `⌊w ⬝ᵥ a⌋` or `⌈w ⬝ᵥ a⌉`. -/
theorem exists_forall_abs_intCast_dotProduct_sub_lt_one {A : Finset (ι → ℤ)}
    (hA : ∀ B ⊆ A, Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ Submodule.span ℤ (B : Set (ι → ℤ))))
    (w : ι → K) :
    ∃ y : ι → ℤ, ∀ a ∈ A, |((y ⬝ᵥ a : ℤ) : K) - w ⬝ᵥ (Int.cast ∘ a)| < 1 := by
  classical
  obtain ⟨w', hb, hint⟩ := exists_forall_mem_range hA w
  -- The functional `pairing w'` is integral on the span `p` of `A`, whose quotient is
  -- projective, so it lifts to an integer functional `F` on `ℤ^ι`.
  set p := Submodule.span ℤ (A : Set (ι → ℤ))
  have := hA A subset_rfl
  obtain ⟨F, hF⟩ := Submodule.exists_forall_apply_eq_of_isComplemented
    p.isComplemented_of_projective_quotient (j := Algebra.linearMap ℤ K)
    (FaithfulSMul.algebraMap_injective ℤ K) (g := pairing w')
    fun v hv ↦ pairing_mem_range_of_mem_span hint hv
  refine ⟨(dotProductEquiv ℤ ι).symm F, fun a ha ↦ ?_⟩
  have hFa : (F a : K) = pairing w' a := by
    rw [← hF a (Submodule.subset_span ha), Algebra.linearMap_apply, eq_intCast]
  rw [← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply, hFa, ← pairing_apply,
    abs_sub_lt_iff]
  obtain ⟨h₁, h₂⟩ := hb a ha
  constructor
  · linarith [Int.ceil_lt_add_one (pairing w a)]
  · linarith [Int.lt_floor_add_one (pairing w a)]

end TauCeti
