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
nonzero frequency, and let `c` be a classical symbol of order `μ` vanishing at the positions
outside a closed set `K`. Given a compactly supported smooth function `χ` equal to `1` on `K`,
this file solves the equation `a # b = c` for a classical symbol `b` of order `μ - m` vanishing
outside the support of `χ`, modulo smoothing symbols, so that `Op(a) Op(b) = Op(c)` up to an
operator of order `-∞`. When `a` is the symbol of an elliptic differential operator `P`, this is
how the symbol of a solution `u = Op(b) f` of `P u = Op(c) f` is found. The support hypothesis
excludes `c = 1`: only the formal quotient `TauCeti.ClassicalSymbol.rightDivisionTerms`, defined
in `TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix`, specializes to the formal inverse
`TauCeti.ClassicalSymbol.rightInverseTerms`, and the right parametrix of `a` is
`TauCeti.ClassicalSymbol.exists_sharpTerms_eq_right`.

* **Formal division**, in `TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix`. The
  homogeneous terms `b_{μ-m-k}` of a formal solution are determined by the recursion
  `b_{μ-m} = a_m⁻¹ ∘ c_μ` and `b_{μ-m-k-1} = a_m⁻¹ ∘ (c_{μ-k-1} - ∑' sharpTerm (aᵢ) (bⱼ))`, where
  the sum runs over the terms of `(a # b)_{μ-k-1}` in `sharpTerms a.term b` other than
  `a_m ∘ b_{μ-m-k-1}` (`TauCeti.ClassicalSymbol.rightDivisionTerms`). They are the only sequence
  whose formal composition with the terms of `a` is the expansion of `c`
  (`TauCeti.ClassicalSymbol.sharpTerms_rightDivisionTerms`,
  `TauCeti.ClassicalSymbol.eq_rightDivisionTerms_iff`).
* **Locality**, also in `TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix`. Every term of
  the formal composition is computed pointwise from derivatives in the position, so the terms
  `b_{μ-m-k}` vanish on every open set of positions on which the terms of `c` vanish
  (`TauCeti.ClassicalSymbol.coefficient_rightDivisionTerms_eq_zero`). In particular they vanish
  at the positions where the full symbol `c` vanishes nearby, since the terms of a classical symbol
  vanish wherever the symbol does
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
