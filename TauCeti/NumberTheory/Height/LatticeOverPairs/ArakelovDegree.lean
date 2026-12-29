/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Covolume
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Gram

/-!
# Covolume of a family with coordinates in a number field and the Arakelov degree

Let the coordinates of a family `y` in a twisted lattice be the images under `f : F → ℂ` of the
linearly independent columns of `Y ∈ M_{C×n}(F)`, for a number field `F`. A covolume bound `c`
bounds by `c` the logarithms of the Gram determinants at all embeddings of `F`
(`TauCeti.TwistedLattice.covolumeLE_iff_forall_log_det_le`). The Arakelov degree of the bundle
`TauCeti.HermitianBundle.spanCol` is `-1/2` times their sum
(`TauCeti.HermitianBundle.degree_spanCol`), so it is at least `-[F:ℚ]c/2`. The converse fails for
`F = ℚ(√2)`, `G = (1)`, `y = 1 + √2`: `𝒪_F·y = 𝒪_F` has degree `0`, but `y` has covolume at most
`c` only when `c ≥ 2 log (1 + √2)`.

## Main results

* `TauCeti.TwistedLattice.CovolumeLE.neg_finrank_mul_div_two_le_degree_spanCol`: a covolume bound
  `c` gives the lower bound `-[F:ℚ]c/2` for the Arakelov degree of `𝒪_F·y`.

## References

The covolume is that of `TauCeti/NumberTheory/Height/LatticeOverPairs/Covolume.lean`, and the
Arakelov degree that of `TauCeti/NumberTheory/NumberField/HermitianBundle/Degree/Det/Basic.lean`.
-/

public section

open Matrix

namespace TauCeti.TwistedLattice

variable {T C V : Type*} [One T] [Fintype C] [AddCommMonoid V] [Module ℂ V]
  {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
  {L : TwistedLattice S C V} {n : Type*} [Fintype n] [DecidableEq n] {y : n → V} {c : ℝ}

/-- **Covolume and Arakelov degree**: if a family with linearly independent coordinate columns
`Y ∈ M_{C×n}(F)` over a number field `F`, as in
`TauCeti.TwistedLattice.covolumeLE_iff_forall_det_le`, has covolume at most `c`, then the Arakelov
degree of the hermitian vector bundle `𝒪_F·y` of `TauCeti.HermitianBundle.spanCol` is at least
`-[F:ℚ]c/2`. -/
theorem CovolumeLE.neg_finrank_mul_div_two_le_degree_spanCol {F : Type*} [Field F] [NumberField F]
    {Y : Matrix C n F} {f : F →+* ℂ} (hY : ∀ i j, L.coord (L.lift 1 (y j)) i = f (Y i j))
    (hli : LinearIndependent F Y.col) (hc : L.CovolumeLE y c) :
    -(Module.finrank ℚ F * c / 2) ≤ (HermitianBundle.spanCol L.posDef_gram Y hli).degree := by
  rw [HermitianBundle.degree_spanCol]
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ c fun η _ ↦
    (covolumeLE_iff_forall_log_det_le hY hli).mp hc η
  rw [Finset.card_univ, NumberField.Embeddings.card F ℂ, nsmul_eq_mul] at hsum
  linarith

end TauCeti.TwistedLattice
