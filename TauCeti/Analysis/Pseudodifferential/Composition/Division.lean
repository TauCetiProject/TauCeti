/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix

/-!
# Division by an elliptic classical symbol

Let `a` be a classical symbol of order `m` whose principal symbol `a_m` is invertible at every
nonzero frequency, and let `c` be a classical symbol of order `μ`. This file solves the equation
`a # b = c` for a classical symbol `b` of order `μ - m`, modulo smoothing symbols, so that
`Op(a) Op(b) = Op(c)` up to an operator of order `-∞`. When `a` is the symbol of an elliptic
differential operator `P`, this is how the symbol of a solution `u = Op(b) f` of `P u = Op(c) f`
is found; with `c = 1` it is the right parametrix of `a`.

* **Formal division.** The homogeneous terms `b_{μ-m-k}` of a formal solution are determined by
  the recursion `b_{μ-m} = a_m⁻¹ ∘ c_μ` and
  `b_{μ-m-k-1} = a_m⁻¹ ∘ (c_{μ-k-1} - ∑' sharpTerm (aᵢ) (bⱼ))`, where the sum runs over the terms
  of `(a # b)_{μ-k-1}` in `sharpTerms a.term b` other than `a_m ∘ b_{μ-m-k-1}`
  (`TauCeti.ClassicalSymbol.rightDivisionTerms`). They are the only sequence whose formal
  composition with the terms of `a` is the expansion of `c`
  (`TauCeti.ClassicalSymbol.sharpTerms_rightDivisionTerms`,
  `TauCeti.ClassicalSymbol.eq_rightDivisionTerms_iff`).
* **Locality.** Every term of the formal composition is computed pointwise from derivatives in the
  position, so the terms `b_{μ-m-k}` vanish on every open set of positions on which the terms of
  `c` vanish (`TauCeti.ClassicalSymbol.coefficient_rightDivisionTerms_eq_zero`). In particular they
  vanish at the positions where the full symbol `c` vanishes nearby, since the terms of a
  classical symbol vanish wherever the symbol does
  (`TauCeti.ClassicalSymbol.coefficient_term_eq_zero_of_forall`).
* **Division with compact support.** If `c` vanishes at the positions outside a closed set `K`,
  and `χ` is a compactly supported smooth function equal to `1` on `K`, a Borel sum of the formal
  quotient multiplied by `χ` is a classical symbol `b` of order `μ - m`, vanishing outside the
  support of `χ`, with principal symbol `a_m⁻¹ ∘ c_μ`, such that `a # b - c` is smoothing
  (`TauCeti.ClassicalSymbol.exists_isSmoothing_sharp_sub`). The cutoff `χ` makes `b` a legitimate
  right factor of a composition: the formal quotient itself vanishes outside `K`, but its Borel
  sums need not.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (2.5)–(2.7) and §4.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Finset Filter Set Topology
open scoped ContDiff

namespace TauCeti

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m : ℝ}

namespace ClassicalSymbol

open HomogeneousSymbol

/-! ### The terms of a classical symbol where it vanishes -/

/-- The homogeneous terms of a classical symbol vanish at every position where the full symbol
vanishes at all frequencies. -/
theorem coefficient_term_eq_zero_of_forall (k : ℕ) {m : ℝ} (a : ClassicalSymbol n V W m)
    {x : CoordinateSpace n} (h : ∀ η, a.toSymbol.coefficient (x, η) = 0) (ξ : CoordinateSpace n) :
    (a.term k).coefficient (x, ξ) = 0 := by
  induction k generalizing m with
  | zero =>
    rw [← coefficient_principal]
    exact coefficient_principal_eq_zero_of_forall a h ξ
  | succ k ih =>
    -- The term `a_{m-k-1}` is the term `k` of the tail `a - χ a_m`, which vanishes at `x` too.
    have h0 (η : CoordinateSpace n) : (a.term 0).coefficient (x, η) = 0 := by
      rw [← coefficient_principal]
      exact coefficient_principal_eq_zero_of_forall a h η
    have := ih (a.tail default) fun η ↦ by simp [h, h0]
    rwa [term_tail, coefficient_castDegree] at this

/-! ### Formal division -/

section Division

variable [CompleteSpace V] (a : ClassicalSymbol n V W m) (ha : a.principal.IsElliptic) {μ : ℝ}
  (c : (k : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) U W (μ - k))

/-- The homogeneous terms `b_{μ-m-k}` of the formal quotient of the expansion `c` by an elliptic
classical symbol `a`, the solution of `a # b = c`: `b_{μ-m} = a_m⁻¹ ∘ c_μ` and, for `k ≥ 0`,
`b_{μ-m-k-1} = a_m⁻¹ ∘ (c_{μ-k-1} - ∑' sharpTerm (aᵢ) (bⱼ))`, where the sum runs over the terms of
the formal composition `(a # b)_{μ-k-1}` other than `a_m ∘ b_{μ-m-k-1}`. -/
def rightDivisionTerms : (k : ℕ) →
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) U V (μ - m - k)
  | 0 => ((a.principal.inverse ha).comp (c 0)).castDegree (by push_cast; ring)
  | k + 1 => ((a.principal.inverse ha).comp (c (k + 1) -
      ∑ j ∈ (range (k + 1)).attach, ∑ i ∈ range (k + 2),
        if h : i + (j : ℕ) ≤ k + 1 then
          (HomogeneousSymbol.sharpTerm (k + 1 - (i + j)) (a.term i)
            (rightDivisionTerms j)).castDegree (m' := μ - (k + 1 : ℕ))
            (by rw [Nat.cast_sub h]; push_cast; ring)
        else 0)).castDegree (by push_cast; ring)
  decreasing_by exact Finset.mem_range.1 j.property

@[simp]
theorem coefficient_rightDivisionTerms_zero (z : CoordinateSpace n × CoordinateSpace n) :
    (a.rightDivisionTerms ha c 0).coefficient z =
      (a.principal.coefficient z).inverse ∘L (c 0).coefficient z := by
  rw [rightDivisionTerms]
  simp

/-- The recursion defining the formal quotient. -/
theorem coefficient_rightDivisionTerms_succ (k : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    (a.rightDivisionTerms ha c (k + 1)).coefficient z =
      (a.principal.coefficient z).inverse ∘L ((c (k + 1)).coefficient z -
        ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 2),
          if i + j ≤ k + 1 then (HomogeneousSymbol.sharpTerm (k + 1 - (i + j)) (a.term i)
            (a.rightDivisionTerms ha c j)).coefficient z else 0) := by
  rw [rightDivisionTerms]
  simp only [coefficient_castDegree, coefficient_comp, coefficient_inverse, coefficient_sub,
    Pi.sub_apply, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  congr 2
  rw [← Finset.sum_attach (range (k + 1)) fun j ↦ ∑ i ∈ range (k + 2),
    if i + j ≤ k + 1 then
      (HomogeneousSymbol.sharpTerm (k + 1 - (i + j)) (a.term i)
        (a.rightDivisionTerms ha c j)).coefficient z
    else 0]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- **The formal quotient.** The formal composition of the terms of `a` with the formal quotient
of `c` by `a` is the expansion `c`. -/
@[simp]
theorem sharpTerms_rightDivisionTerms (k : ℕ) :
    sharpTerms a.term (a.rightDivisionTerms ha c) k = (c k).castDegree (by ring) :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    have hinv := HomogeneousSymbol.isElliptic_iff.1 ha x ξ hξ
    rw [coefficient_principal] at hinv
    cases k with
    | zero =>
      simp [coefficient_principal, ← ContinuousLinearMap.comp_assoc, hinv.self_comp_inverse]
    | succ k =>
      rw [coefficient_sharpTerms_succ', coefficient_rightDivisionTerms_succ,
        ← ContinuousLinearMap.comp_assoc, coefficient_principal, hinv.self_comp_inverse,
        ContinuousLinearMap.id_comp, coefficient_castDegree, sub_add_cancel]

/-- **Uniqueness of the formal quotient.** A sequence of homogeneous terms `b` is the formal
quotient of `c` by `a` exactly when the formal composition `sharpTerms a.term b` is `c`. -/
theorem eq_rightDivisionTerms_iff
    {b : (j : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) U V (μ - m - j)} :
    b = a.rightDivisionTerms ha c ↔
      ∀ k, sharpTerms a.term b k = (c k).castDegree (by ring) := by
  refine ⟨?_, fun h ↦ funext fun k ↦ ?_⟩
  · rintro rfl
    exact a.sharpTerms_rightDivisionTerms ha c
  induction k using Nat.strong_induction_on with | _ k ih
  refine ext_of_ne_zero fun x ξ hξ ↦ ?_
  have hinv := HomogeneousSymbol.isElliptic_iff.1 ha x ξ hξ
  rw [coefficient_principal] at hinv
  -- In both cases `a₀ ∘ b k` is determined by `c` and the earlier terms; compose with `a₀⁻¹`.
  rw [← ContinuousLinearMap.id_comp ((b k).coefficient (x, ξ)), ← hinv.inverse_comp_self,
    ContinuousLinearMap.comp_assoc]
  have hk := congrArg (fun d ↦ d.coefficient (x, ξ)) (h k)
  cases k with
  | zero =>
    simp only [coefficient_sharpTerms_zero, coefficient_castDegree] at hk
    simp [hk, coefficient_principal]
  | succ k =>
    simp only [coefficient_sharpTerms_succ', coefficient_castDegree] at hk
    rw [eq_sub_of_add_eq hk, coefficient_rightDivisionTerms_succ, coefficient_principal]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j (by simpa using Finset.mem_range.1 hj)]

/-- **Locality of the formal quotient.** If the terms of `c` vanish at all positions of an open set
`O`, so do the terms of the formal quotient of `c` by `a`. -/
theorem coefficient_rightDivisionTerms_eq_zero {O : Set (CoordinateSpace n)} (hO : IsOpen O)
    (hc : ∀ k, ∀ x ∈ O, ∀ ξ, (c k).coefficient (x, ξ) = 0) (k : ℕ) {x : CoordinateSpace n}
    (hx : x ∈ O) (ξ : CoordinateSpace n) :
    (a.rightDivisionTerms ha c k).coefficient (x, ξ) = 0 := by
  induction k using Nat.strong_induction_on generalizing x ξ with | _ k ih
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  -- Each composition term only involves derivatives in the position of earlier terms at `x`,
  -- which vanish near `x`.
  have hsharp {j : ℕ} (hj : j < k) (i r : ℕ) :
      (HomogeneousSymbol.sharpTerm r (a.term i)
        (a.rightDivisionTerms ha c j)).coefficient (x, ξ) = 0 := by
    have hev : (fun y ↦ (a.rightDivisionTerms ha c j).coefficient (y, ξ)) =ᶠ[𝓝 x] 0 :=
      eventually_of_mem (hO.mem_nhds hx) fun y hy ↦ ih j hj hy ξ
    rw [HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ]
    refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_))
    rw [(hev.coordinateDeriv _).eq_of_nhds, coordinateDeriv_zero, Pi.zero_apply,
      ContinuousLinearMap.comp_zero]
  cases k with
  | zero => simp [hc 0 x hx ξ]
  | succ k =>
    rw [coefficient_rightDivisionTerms_succ, hc (k + 1) x hx ξ, zero_sub,
      Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
        split_ifs
        · exact hsharp (by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hj) _ _
        · rfl]
    simp

end Division

/-! ### Division with compact support -/

variable [CompleteSpace V] [CompleteSpace W] {μ : ℝ}

/-- **Division by an elliptic classical symbol.** Let `a` be a classical symbol of order `m` whose
principal symbol is invertible at every nonzero frequency, and `c` a classical symbol of order `μ`
vanishing at the positions outside a closed set `K`. For a compactly supported smooth function `χ`
of the position with `χ = 1` on `K`, there is a classical symbol `b` of order `μ - m`, vanishing at
the positions outside the support of `χ`, with principal symbol `a_m⁻¹ ∘ c_μ`, such that the
composition symbol `a # b` is `c` up to a smoothing symbol. -/
theorem exists_isSmoothing_sharp_sub (a : ClassicalSymbol n V W m)
    (ha : a.principal.IsElliptic) (c : ClassicalSymbol n U W μ) {K : Set (CoordinateSpace n)}
    (hK : IsClosed K) (hcK : ∀ x ∉ K, ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0)
    {χ : CoordinateSpace n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχK : ∀ x ∈ K, χ x = 1) :
    ∃ (b : ClassicalSymbol n U V (μ - m)) (hb : b.toSymbol.HasCompactSpatialSupport),
      (∀ x ∉ tsupport χ, ∀ ξ, b.toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ x ξ, b.principal.coefficient (x, ξ) =
        (a.principal.coefficient (x, ξ)).inverse ∘L c.principal.coefficient (x, ξ)) ∧
      ((a.sharp b hb).toSymbol -
        Symbol.inclusion (le_of_eq (by ring)) c.toSymbol).IsSmoothing := by
  -- A Borel sum `b₀` of the formal quotient, which vanishes outside `K`, cut off by `χ`.
  obtain ⟨b₀, hb₀⟩ := exists_term_eq (a.rightDivisionTerms ha c.term)
  have hterm (k : ℕ) (x : CoordinateSpace n) (hx : x ∉ K) (ξ : CoordinateSpace n) :
      (a.rightDivisionTerms ha c.term k).coefficient (x, ξ) = 0 :=
    a.coefficient_rightDivisionTerms_eq_zero ha c.term hK.isOpen_compl
      (fun k x hx ξ ↦ c.coefficient_term_eq_zero_of_forall k (hcK x hx) ξ) k hx ξ
  set b := smulLeft hχ b₀
  have hbterm : b.term = a.rightDivisionTerms ha c.term := by
    refine funext fun k ↦ HomogeneousSymbol.ext (funext fun ⟨x, ξ⟩ ↦ ?_)
    rw [coefficient_term_smulLeft, hb₀]
    by_cases hx : x ∈ K
    · rw [hχK x hx, one_smul]
    · rw [hterm k x hx ξ, smul_zero]
  have hbχ : ∀ x ∉ tsupport χ, ∀ ξ, b.toSymbol.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
    simp [b, Symbol.coefficient_smulLeft, image_eq_zero_of_notMem_tsupport hx]
  have hb : b.toSymbol.HasCompactSpatialSupport := hasCompactSpatialSupport_smulLeft hχ b₀ hχc
  refine ⟨b, hb, hbχ, fun x ξ ↦ ?_, ?_⟩
  · simp only [coefficient_principal, hbterm, coefficient_rightDivisionTerms_zero]
  · -- Both symbols are classical of order `m + (μ - m)` with the terms of `c`.
    have := (isSmoothing_toSymbol_sub_iff (a := a.sharp b hb)
      (b := inclusion 0 (by push_cast; ring) c)).2 (funext fun k ↦ ?_)
    · simpa using this
    rw [term_sharp, hbterm, sharpTerms_rightDivisionTerms]
    exact HomogeneousSymbol.ext (funext fun z ↦ by simp)

end ClassicalSymbol

end TauCeti
