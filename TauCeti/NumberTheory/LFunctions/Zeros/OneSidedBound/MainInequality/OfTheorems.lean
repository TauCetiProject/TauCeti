/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.DeterminantHeight
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.LiftBudget
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FromMainInequality
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainInequality
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LongForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainAmount.Admissible

/-!
# The main inequality from Theorems A, B and C

For admissible data `D`, the main inequality `D.MainInequality` (the weighted total remainder is
at most `errorScale (log b)⁵`) follows from three statements about a target space with a twisted
lattice, a source and translates of the source into the target: Theorem A (short integral source
vectors span, and their images have small index), Theorem B (few translates fill most of the
target) and Theorem C (a large independent family of target vectors has a large covolume or a
large index). Theorem C in turn follows from main's bound
`finrank_mul_sub_le_covolume_add_two_mul_index` for one twist per pair `ι`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mainInequality_of_theorems`: the main inequality from
  Theorems A, B and C, through `weightedRemainder_le_of_short_spanning_images`.
* `TauCeti.OneSidedBound.AdmissibleData.theoremC_of_inputs`: Theorem C from auxiliary vectors,
  twists and the height of the chain ratio.
* `TauCeti.OneSidedBound.AdmissibleData.mainInequality_of_chain_inputs`: the main inequality from
  Theorems A and B, the inputs of Theorem C and the factorization of the chain ratio with bounds
  on its factors.
* `TauCeti.OneSidedBound.AdmissibleData.mainInequality_of_lift_bounds`: the same with the
  single-lift bounds in the form of the lift budget (`Chain/LiftBudget.lean`).

## Provenance

Adapted from `New.star_inequality` in `src/New/Reduction/MainInequality.lean` and
`New.Data.integral_forms_long` in `src/New/Determinant/Twist/LongForms.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean. There Theorems A, B and C are proved for
the concrete target forms; here they are hypotheses about any twisted lattice, translates and
integral source vectors, in the normalization of main's `MainInequality.lean` and
`LongForms.lean`. The chain-input forms follow the use of
`New.Data.heightLe_chainDeterminant_one_div` in `src/New/Determinant/Twist/LongForms.lean` of the
same repository and commit.
-/

public section

namespace TauCeti.OneSidedBound

open Module PrimePadicIso Real
open scoped NNReal

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- **The main inequality from Theorems A, B and C**, for a target `V` with a twisted lattice `L`,
a source `U`, translates `f s` of the source into the target and a set `integral` of integral
source vectors:
* `hB` (Theorem B): `V` is nonzero, and the images of some `t` translates, with
  `#t dim U ≤ 5 log (1 + 2b²) dim V`, span a subspace of dimension at least `(1 - 4/b²) dim V`;
* `hAa` (Theorem A (a)): the integral source vectors all of whose translates are short at every
  automorphism of `ℂ`, with the bound `exp (H - m R + errorScale (log b)⁴)`, span the source;
* `hAb` (Theorem A (b)): every family of images of integral vectors under one translate has
  index at most `dim U · 2 errorScale (log b)³`;
* `hC` (Theorem C): every independent family of at least `(1 - 4/b²) dim V` target vectors of
  covolume at most `c` and index at most `δ` has `dim V (H - 3 errorScale (log b)⁴) ≤ c + 2δ`.
Here `H` is the main amount and `m R` the weighted total remainder. -/
theorem mainInequality_of_theorems {T C U V ι : Type*} [One T] [Fintype C] [AddCommGroup U]
    [Module ℂ U] [AddCommGroup V] [Module ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (f : ι → U →ₗ[ℂ] V) (integral : Set U)
    (hB : 0 < finrank ℂ V ∧ ∃ t : Finset ι,
      (t.card : ℝ) * finrank ℂ U ≤ 5 * log (1 + 2 * (D.b : ℝ) ^ 2) * finrank ℂ V ∧
      (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤
        (finrank ℂ ↥(⨆ s ∈ t, LinearMap.range (f s)) : ℝ))
    (hAa : Submodule.span ℂ {u ∈ integral | ∀ (s : ι) (σ : ℂ ≃+* ℂ),
      L.normSqAt σ (f s u) ≤
        exp (D.mainAmount - D.weightedTotalRemainder + D.errorScale * log D.b ^ 4)} = ⊤)
    (hAb : ∀ s, ∀ {J : Type} [Fintype J] [DecidableEq J] (y : J → V),
      (∀ j, y j ∈ f s '' integral) →
      IndexLe L.integralVectors y (finrank ℂ U * (2 * D.errorScale * log D.b ^ 3)))
    (hC : ∀ {n : ℕ} {y : Fin n → V} {c δ : ℝ}, LinearIndependent ℂ y →
      (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (n : ℝ) →
      L.CovolumeLE y c → IndexLe L.integralVectors y δ →
      finrank ℂ V * (D.mainAmount - 3 * D.errorScale * log D.b ^ 4) ≤ c + 2 * δ) :
    D.MainInequality := by
  obtain ⟨hd, t, hcount, hspan⟩ := hB
  have hb : 64 ≤ log (D.b : ℝ) := (le_max_left _ _).trans D.max_le_log_b
  have hA : 0 ≤ D.errorScale := by rw [D.errorScale_def]; positivity
  have hH : 0 ≤ D.mainAmount + D.errorScale * log D.b ^ 4 :=
    add_nonneg D.mainAmount_nonneg (mul_nonneg hA (pow_nonneg (by linarith) _))
  rw [D.mainInequality_iff]
  refine weightedRemainder_le_of_short_spanning_images L f t {u ∈ integral | ∀ (s : ι) σ,
      L.normSqAt σ (f s u) ≤
        exp (D.mainAmount - D.weightedTotalRemainder + D.errorScale * log D.b ^ 4)}
    (b := D.b) (A := D.errorScale)
    (H := D.mainAmount) (r := D.weightedTotalRemainder) hb hd hA hH hcount ?_
    (fun s _ u hu σ ↦ hu.2 s σ)
    (fun s _ _ _ _ y hy ↦ hAb s y fun j ↦ Set.image_mono (Set.sep_subset _ _) (hy j))
    (fun hy hn hc hδ ↦ hC hy hn hc hδ)
  rw [hAa]
  rwa [iSup_congr fun s ↦ iSup_congr fun (_ : s ∈ t) ↦ Submodule.map_top (f s)]

/-- **Theorem C from its inputs**, the form `hC` of `mainInequality_of_theorems` of
`finrank_mul_sub_le_covolume_add_two_mul_index`, with the error scale `errorScale`. The inputs are
fixed before the family `y`:
* auxiliary vectors `Aux` spanning the target, whose twisted lifts scaled by `γ ι` are integral
  at `ι` and its conjugate (`hint`) and whose untwisted lifts are short (`hshort`);
* one allowed twist `tw ι` for each pair `ι`, with injective lifts, and the height of the
  denominators `|γ ι|⁻²` at most `b` (`hdenom`);
* the height of `Z(1) / Z(tw ι)`, the ratio of the squared Gram determinants of the untwisted and
  twisted lifts, at most `dim V (b + errorScale (log b)⁴ - H)` (`hchain`). -/
theorem theoremC_of_inputs {T C V : Type*} [One T] [Fintype C] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) {Aux : Set V} (hAux : Submodule.span ℂ Aux = ⊤)
    (tw : PrimePadicIso → T) (htw : ∀ ι, L.allowed (tw ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (tw ι)))
    (hint : ∀ ι z, z ∈ Aux →
      L.lift (tw ι) ((γ ι : ℂ) • z) ∈ L.integral (tw ι) ι (htw ι) ∧
      L.lift (tw ι) ((γ ι : ℂ) • z) ∈ L.integral (tw ι) ι.conj (by simpa using htw ι))
    (hshort : ∀ (σ : ℂ ≃+* ℂ) z, z ∈ Aux →
      L.normSqAt σ z ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b)
    (hchain : HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (tw ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (D.b + D.errorScale * log D.b ^ 4 - D.mainAmount)))
    {n : ℕ} {y : Fin n → V} {c δ : ℝ} (hy : LinearIndependent ℂ y)
    (hn : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (n : ℝ)) (hc : L.CovolumeLE y c)
    (hδ : IndexLe L.integralVectors y δ) :
    finrank ℂ V * (D.mainAmount - 3 * D.errorScale * log D.b ^ 4) ≤ c + 2 * δ := by
  have h := D.finrank_mul_sub_le_covolume_add_two_mul_index (H := D.mainAmount) hc hδ hy
    (by simpa using hn) (eq_top_mono (Submodule.span_mono Set.subset_union_right) hAux) tw htw γ
    href hinj hint hshort hdenom (by rwa [D.errorScale_def] at hchain)
  simpa only [D.errorScale_def, mul_assoc] using h

/-- **The main inequality from the chain inputs.** Theorems A and B (`hB`, `hAa`, `hAb`) are as
in `mainInequality_of_theorems`. Theorem C is replaced by its inputs for one twist `tw ι` per pair
`ι`: auxiliary vectors `Aux` spanning `V` with scalars `γ ι` as in `theoremC_of_inputs`
(`hint`, `hshort`, `hdenom`); a factorization `hfactor` of the ratio of Gram determinants
`normDet (L.lift (tw ι)) ^ 2 / normDet (L.lift 1) ^ 2` as `(N^e ∏ R)^d ∏_j Z'_j / Z₀'_j` over the
`2^e` lifts of the chain, with inverse ratios `R` of height at most `x₁` (`hR`); and single-lift
ratios `Z₀'_j / Z'_j` of height at most `d (errorScale (log b)⁴ / 2^e - k · directionAmount)`
(`hsingle`), `d = dim V`. `heightLe_div_of_chain_factorization` gives the height of the chain
ratio, `theoremC_of_inputs` gives Theorem C, and `mainInequality_of_theorems` concludes. -/
theorem mainInequality_of_chain_inputs {T C V ι : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {U : Type*}
    [AddCommGroup U] [Module ℂ U] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (f : ι → U →ₗ[ℂ] V) (integral : Set U)
    (hB : 0 < finrank ℂ V ∧ ∃ t : Finset ι,
      (t.card : ℝ) * finrank ℂ U ≤ 5 * log (1 + 2 * (D.b : ℝ) ^ 2) * finrank ℂ V ∧
      (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤
        (finrank ℂ ↥(⨆ s ∈ t, LinearMap.range (f s)) : ℝ))
    (hAa : Submodule.span ℂ {u ∈ integral | ∀ (s : ι) (σ : ℂ ≃+* ℂ),
      L.normSqAt σ (f s u) ≤
        exp (D.mainAmount - D.weightedTotalRemainder + D.errorScale * log D.b ^ 4)} = ⊤)
    (hAb : ∀ s, ∀ {J : Type} [Fintype J] [DecidableEq J] (y : J → V),
      (∀ j, y j ∈ f s '' integral) →
      IndexLe L.integralVectors y (finrank ℂ U * (2 * D.errorScale * log D.b ^ 3)))
    {Aux : Set V} (hAux : Submodule.span ℂ Aux = ⊤)
    (tw : PrimePadicIso → T) (htw : ∀ ι, L.allowed (tw ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (tw ι)))
    (hint : ∀ ι z, z ∈ Aux →
      L.lift (tw ι) ((γ ι : ℂ) • z) ∈ L.integral (tw ι) ι (htw ι) ∧
      L.lift (tw ι) ((γ ι : ℂ) • z) ∈ L.integral (tw ι) ι.conj (by simpa using htw ι))
    (hshort : ∀ (σ : ℂ ≃+* ℂ) z, z ∈ Aux →
      L.normSqAt σ z ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b)
    {N : PrimePadicIso → ℕ} (hN : ∀ ι : PrimePadicIso, ι.prime.Coprime (N ι)) (e : ℚ)
    {R : (Fin (2 ^ D.e) × Fin (2 ^ D.e)) → Fin (5 * 3 ^ D.e') → PrimePadicIso → ℝ}
    {Z₀' : Fin (2 ^ D.e) → ℝ} {Z' : Fin (2 ^ D.e) → PrimePadicIso → ℝ}
    (hR : ∀ p : Fin (2 ^ D.e) × Fin (2 ^ D.e), p.1 < p.2 → ∀ l,
      HeightLe (fun ι ↦ ((R p l ι)⁻¹ : ℝ)) D.x₁)
    (hsingle : ∀ j, HeightLe (fun ι ↦ ((Z₀' j / Z' j ι : ℝ) : ℂ))
      (finrank ℂ V * (D.errorScale * log D.b ^ 4 / ((2 ^ D.e : ℕ) : ℝ) -
        ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount)))
    (hfactor : ∀ ι, (L.lift (tw ι)).normDet ^ 2 / (L.lift 1).normDet ^ 2 =
      ((N ι : ℝ) ^ (e : ℝ) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin (2 ^ D.e) × Fin (2 ^ D.e) ↦ p.1 < p.2),
          ∏ l, R p l ι)) ^ finrank ℂ V * ∏ j, Z' j ι / Z₀' j) :
    D.MainInequality := by
  -- Det 6.2: the chain factorization and the single-lift heights give the chain height.
  have hchain := D.heightLe_div_of_chain_factorization hN e (finrank ℂ V)
    (Z₀ := (L.lift 1).normDet ^ 2) (Z := fun ι ↦ (L.lift (tw ι)).normDet ^ 2)
    (D.errorScale * log D.b ^ 4) (((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount)
    hR hsingle hfactor
  refine D.mainInequality_of_theorems L f integral hB hAa hAb fun hy hn hc hδ ↦
    D.theoremC_of_inputs L hAux tw htw γ href hinj hint hshort hdenom ?_ hy hn hc hδ
  convert hchain using 3
  rw [D.mainAmount_def]
  push_cast
  ring

/-- **The main inequality from single-lift bounds.** As `mainInequality_of_chain_inputs`, with the
height of each single-lift ratio `Z₀'_j / Z'_j` bounded by `Bj j + d B'j j` (`hsingle`, the form of
`TauCeti.PrimePadicIso.HeightLe.normDet_sq_div_of_smul_adjoint_comp_eq`), where
`Bj j ≤ d (3 archimedeanHeightUnit + 3^{e'} denominatorBudget)` and
`B'j j ≤ 10 · 2^e x₁ + k mainPairHeightBound`. These fit the single-lift budget by
`add_mul_le_singleLiftBudget`. -/
theorem mainInequality_of_lift_bounds {T C V ι : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {U : Type*}
    [AddCommGroup U] [Module ℂ U] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (f : ι → U →ₗ[ℂ] V) (integral : Set U)
    (hB : 0 < finrank ℂ V ∧ ∃ t : Finset ι,
      (t.card : ℝ) * finrank ℂ U ≤ 5 * log (1 + 2 * (D.b : ℝ) ^ 2) * finrank ℂ V ∧
      (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤
        (finrank ℂ ↥(⨆ s ∈ t, LinearMap.range (f s)) : ℝ))
    (hAa : Submodule.span ℂ {u ∈ integral | ∀ (s : ι) (σ : ℂ ≃+* ℂ),
      L.normSqAt σ (f s u) ≤
        exp (D.mainAmount - D.weightedTotalRemainder + D.errorScale * log D.b ^ 4)} = ⊤)
    (hAb : ∀ s, ∀ {J : Type} [Fintype J] [DecidableEq J] (y : J → V),
      (∀ j, y j ∈ f s '' integral) →
      IndexLe L.integralVectors y (finrank ℂ U * (2 * D.errorScale * log D.b ^ 3)))
    {Aux : Set V} (hAux : Submodule.span ℂ Aux = ⊤)
    (tw : PrimePadicIso → T) (htw : ∀ ι, L.allowed (tw ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (tw ι)))
    (hint : ∀ ι z, z ∈ Aux →
      L.lift (tw ι) ((γ ι : ℂ) • z) ∈ L.integral (tw ι) ι (htw ι) ∧
      L.lift (tw ι) ((γ ι : ℂ) • z) ∈ L.integral (tw ι) ι.conj (by simpa using htw ι))
    (hshort : ∀ (σ : ℂ ≃+* ℂ) z, z ∈ Aux →
      L.normSqAt σ z ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b)
    {N : PrimePadicIso → ℕ} (hN : ∀ ι : PrimePadicIso, ι.prime.Coprime (N ι)) (e : ℚ)
    {R : (Fin (2 ^ D.e) × Fin (2 ^ D.e)) → Fin (5 * 3 ^ D.e') → PrimePadicIso → ℝ}
    {Z₀' : Fin (2 ^ D.e) → ℝ} {Z' : Fin (2 ^ D.e) → PrimePadicIso → ℝ}
    (hR : ∀ p : Fin (2 ^ D.e) × Fin (2 ^ D.e), p.1 < p.2 → ∀ l,
      HeightLe (fun ι ↦ ((R p l ι)⁻¹ : ℝ)) D.x₁)
    {Bj B'j : Fin (2 ^ D.e) → ℝ}
    (hsingle : ∀ j, HeightLe (fun ι ↦ ((Z₀' j / Z' j ι : ℝ) : ℂ)) (Bj j + finrank ℂ V * B'j j))
    (hBj : ∀ j, Bj j ≤
      finrank ℂ V * (3 * D.archimedeanHeightUnit + (3 ^ D.e' : ℕ) * D.denominatorBudget))
    (hB'j : ∀ j, B'j j ≤
      10 * (2 ^ D.e : ℕ) * D.x₁ + (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.mainPairHeightBound)
    (hfactor : ∀ ι, (L.lift (tw ι)).normDet ^ 2 / (L.lift 1).normDet ^ 2 =
      ((N ι : ℝ) ^ (e : ℝ) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin (2 ^ D.e) × Fin (2 ^ D.e) ↦ p.1 < p.2),
          ∏ l, R p l ι)) ^ finrank ℂ V * ∏ j, Z' j ι / Z₀' j) :
    D.MainInequality :=
  D.mainInequality_of_chain_inputs L f integral hB hAa hAb hAux tw htw γ href hinj hint hshort
    hdenom hN e hR (fun j ↦ (hsingle j).mono
      (D.add_mul_le_singleLiftBudget (hBj j) (hB'j j)) fun _ ↦ le_rfl) hfactor

end AdmissibleData

end TauCeti.OneSidedBound
