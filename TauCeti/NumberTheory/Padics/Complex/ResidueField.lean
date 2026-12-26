/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import TauCeti.Analysis.Normed.Field.RootsOfUnity
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# The residue field of `ℂ_p` is infinite

The residue field `𝓀[ℂ_p]` of the valuation ring of `ℂ_p`, for the valuation given by the norm
(`NormedField.toValued`), is infinite. This is the valuation that statements about a general
ultrametric normed field refer to; Mathlib's own `Valued` instance on `ℂ_[p]`, which comes from its
construction as a completion, is a different term. Distinct roots of unity of order prime to `p`
lie at distance one from each other, so they have distinct residues, and `ℂ_p`, being
algebraically closed of characteristic zero, has roots of unity of every order prime to `p`.

An infinite residue field is what makes the maximum of `|f|` on a circle equal to the Gauss norm
for convergent Laurent series with values in `ℂ_p`.
-/

public section

open scoped NormedField Valued

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

/-- The residue field of `ℂ_p` is infinite: the primitive `(k p + 1)`-th roots of unity, for
`k ∈ ℕ`, have pairwise distinct residues. -/
instance infinite_residueField :
    Infinite (@Valued.ResidueField ℂ_[p] _ NNReal _ NormedField.toValued) := by
  let : Valued ℂ_[p] NNReal := NormedField.toValued
  have hp := (Fact.out : p.Prime)
  choose ζ hζ using fun k : ℕ ↦ HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (k * p + 1)
  have hfin (k : ℕ) : IsOfFinOrder (ζ k) := (hζ k).isOfFinOrder (Nat.succ_ne_zero _)
  let x (k : ℕ) : 𝒪[ℂ_[p]] := ⟨ζ k, Valued.integer.mem_iff.2 (hfin k).norm_eq_one.le⟩
  refine Infinite.of_injective (fun k ↦ IsLocalRing.residue 𝒪[ℂ_[p]] (x k)) fun k l hkl ↦ ?_
  -- equal residues put `ζ k` and `ζ l` at distance less than one
  have hlt : ¬‖ζ k - ζ l‖ = 1 := by
    have hmem : x k - x l ∈ IsLocalRing.maximalIdeal 𝒪[ℂ_[p]] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact hkl
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valued.integer.isUnit_iff_norm_eq_one] at hmem
    simpa [x] using hmem
  -- so some `p ^ u`-th powers agree, and these are again primitive of the same orders
  rw [IsOfFinOrder.norm_sub_eq_one_iff hp (norm_p_lt_one p) (hfin k) (hfin l)] at hlt
  push Not at hlt
  obtain ⟨u, hu⟩ := hlt
  have hcop (m : ℕ) : (p ^ u).Coprime (m * p + 1) :=
    Nat.Coprime.pow_left u (by simp)
  have h := ((hζ k).pow_of_coprime _ (hcop k)).unique (hu ▸ (hζ l).pow_of_coprime _ (hcop l))
  exact Nat.eq_of_mul_eq_mul_right hp.pos (Nat.succ_injective h)

end PadicComplex
