/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PolynomialPath.CompactPowers
import TauCeti.LinearAlgebra.Matrix.Idempotent.CompactPowers
import TauCeti.LinearAlgebra.Matrix.Idempotent.Projection

/-!
# Determinants on invariant subspaces

Let a polynomial matrix path `R` start at the identity. Suppose that `R t = a t * s t`,
the powers of `a t` lie in a compact set, and `s t` commutes with `R t`.
On a nonzero subspace invariant under `R`, let `s t` act by a positive scalar `r t`.
Then `eventually_weight_ge_one` gives `1 ≤ r t` for all sufficiently large `t`.
-/

public section

open Matrix Filter Set Topology

open TauCeti.Polynomial

namespace TauCeti.Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {T : ℝ} {R a s : ℝ → GeneralLinearGroup ι ℝ}

/-- Every common scalar on a nonzero invariant subspace is at least
one for all sufficiently large times. -/
theorem eventually_weight_ge_one (hp : ∀ i j, IsPolynomialOnTail T (fun t ↦ (R t).val i j))
    (h0 : R T = 1) (hprod : ∀ t ≥ T, R t = a t * s t)
    (hc : ∀ t ≥ T, ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℕ, a t ^ n ∈ K)
    (hr : ∀ t ≥ T, Commute (s t) (R t))
    (W : Submodule ℝ (ι → ℝ)) (hne : W ≠ ⊥) (r : ℝ → ℝ)
    (hinv : ∀ t ≥ T, ∀ v ∈ W, (R t).val *ᵥ v ∈ W)
    (hweight : ∀ t ≥ T, ∀ v ∈ W, (s t).val *ᵥ v = r t • v)
    (hpos : ∀ t ≥ T, 0 < r t) : ∀ᶠ t in atTop, 1 ≤ r t := by
  obtain ⟨P, hid, hne, hw, hfix⟩ :=
    Matrix.exists_isIdempotentElem_mulVec_eq_self W hne
  let B := fun t ↦ (R t).val * P + (1 - P)
  have hB (i j : ι) : IsPolynomialOnTail T (fun t ↦ B t i j) := by
    have hm := IsPolynomialOnTail.matrix_mul (A := fun t ↦ (R t).val) (B := fun _ ↦ P)
      hp (fun _ _ ↦ IsPolynomialOnTail.const _ _) i j
    exact hm.add (IsPolynomialOnTail.const T ((1 - P) i j))
  have he : (B T).det = 1 := by simp [B, h0]
  have hd := (IsPolynomialOnTail.det (A := B) hB).eventually_abs_ge_one he
  filter_upwards [eventually_ge_atTop T, hd] with t ht hdet
  obtain ⟨K, hk, hk'⟩ := hc t ht
  refine Matrix.one_le_scalar_of_compact_powers_of_one_le_abs_det hid hne ?_ (a t)
    (congrArg Units.val (hprod t ht))
    ((hr t ht).map (Units.coeHom _)) ?_ (hpos t ht) hk ?_ hdet
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [← Matrix.mulVec_mulVec]
    exact hfix _ (hinv _ ht _ (hw v))
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    exact hweight _ ht _ (hw v)
  · exact hk'

end TauCeti.Polynomial
