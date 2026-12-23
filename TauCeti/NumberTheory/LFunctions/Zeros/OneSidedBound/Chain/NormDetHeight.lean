/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.DeterminantHeight
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FromMainInequality
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LongForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainAmount.Admissible

/-!
# The height of the Gram determinant ratio of a chain of lifts

For a family of lifts `L.lift ξ` of a twisted lattice, let `Z(ξ) = normDet (L.lift ξ) ^ 2`. If
`Z(ξ_ι) / Z(1)` factors as a power of a scalar times the product over the `m` single lifts of
`Z_j(ξ_ι) / Z_j(1)` (the factorization of the chain), with `m² t` ratios of height at most `x₁` in
the scalar and single-lift ratios `Z_j(1) / Z_j(ξ_ι)` of height at most
`d (f a log⁴ b / m - k · directionAmount)`, then `Z(1) / Z(ξ_ι)` has height at most
`d (b + f a log⁴ b - mainAmount)`. This is the form in which
`TauCeti.OneSidedBound.AdmissibleData.finrank_mul_sub_le_covolume_add_two_mul_index` takes the
height of the chain ratio.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.heightLe_normDet_sq_div_of_single_lifts`.

## Attribution

Adapted from `New.Data.heightLe_chainDeterminant_one_div` and
`New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` in
`src/New/Determinant/Twist/LongForms.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the chain and single-lift determinants
are those of the data; here they are the Gram determinants of the lifts of any twisted lattice,
and the single-lift bound is a hypothesis.
-/

public section

namespace TauCeti.OneSidedBound.AdmissibleData

open Module Finset Real TauCeti.PrimePadicIso
open scoped NNReal

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- **Det 6.2 in main's form.** If the Gram determinants `Z(ξ) = normDet (L.lift ξ) ^ 2` of the
chain factor as `Z(ξ_ι) / Z(1) = (N^e ∏ R)^d ∏_j Z_j(ξ_ι) / Z_j(1)` (Det 6.1), with `m² t` inverse
ratios `R` of height at most `x₁` and single-lift ratios `Z_j(1) / Z_j(ξ_ι)` of height at most
`d (f a log⁴ b / m - k · directionAmount)` (Norms 7.5), then `Z(1) / Z(ξ_ι)` has height at most
`d (b + f a log⁴ b - mainAmount)`. -/
theorem heightLe_normDet_sq_div_of_single_lifts {T C V : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (tw : PrimePadicIso → T)
    {N : PrimePadicIso → ℕ} (hN : ∀ ι : PrimePadicIso, ι.prime.Coprime (N ι)) (e : ℚ)
    {R : (Fin (2 ^ D.e) × Fin (2 ^ D.e)) → Fin (5 * 3 ^ D.e') → PrimePadicIso → ℝ}
    {Z₀' : Fin (2 ^ D.e) → ℝ} {Z' : Fin (2 ^ D.e) → PrimePadicIso → ℝ}
    (hR : ∀ p : Fin (2 ^ D.e) × Fin (2 ^ D.e), p.1 < p.2 → ∀ l,
      HeightLe (fun ι ↦ ((R p l ι)⁻¹ : ℝ)) D.x₁)
    (hsingle : ∀ j, HeightLe (fun ι ↦ ((Z₀' j / Z' j ι : ℝ) : ℂ))
      (finrank ℂ V * (D.errorScale * log D.b ^ 4 / ((2 ^ D.e : ℕ) : ℝ) -
        ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount)))
    (hfactor : ∀ ι, (L.lift (tw ι)).normDet ^ 2 / (L.lift 1).normDet ^ 2 =
      ((N ι : ℝ) ^ (e : ℝ) * (∏ p ∈ univ.filter (fun p : Fin (2 ^ D.e) × Fin (2 ^ D.e) ↦ p.1 < p.2),
        ∏ l, R p l ι)) ^ finrank ℂ V * ∏ j, Z' j ι / Z₀' j) :
    HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (tw ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (D.b + D.errorScale * log D.b ^ 4 - D.mainAmount)) := by
  have h := D.heightLe_div_of_chain_factorization hN e (finrank ℂ V)
    (Z₀ := (L.lift 1).normDet ^ 2) (Z := fun ι ↦ (L.lift (tw ι)).normDet ^ 2)
    (D.errorScale * log D.b ^ 4) (((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount)
    hR hsingle hfactor
  convert h using 3
  rw [D.mainAmount_def]
  push_cast
  ring

end TauCeti.OneSidedBound.AdmissibleData
