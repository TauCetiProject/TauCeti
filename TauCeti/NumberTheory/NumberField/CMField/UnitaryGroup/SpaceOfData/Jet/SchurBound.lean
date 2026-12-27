/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.ConjugateBound
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.ConjugateGrowth

/-!
# Archimedean bounds for the conjugates of Schur jet matrices

Let `W` be Weil data for a CM type `Φ` of a CM field `E`, `n`, `n'` ranks, `s : Fin n' × Fin n → ℤˣ`
a signature, `θ` a continuous linear form on the space of data `𝒮(V)`, and `μ` a family of Young
diagrams at the infinite places of `E`. For a datum `F`, the Schur jet matrix
`prodSchurJetMatrix μ (W.jetSeries θ (c * a) F)` is the matrix whose entries are the jets of `F` at
scale `c * a` along the entries of the generic multi-place Schur matrix `S_μ(X)`.

Applying the scalar jet estimate (`TauCeti.WeilData.norm_map_jetPairing_jetSeries_le` and
`TauCeti.WeilData.norm_map_jetPairing_jetSeries_le_of_isVacuumCombination`) to the Schur
coefficient polynomials `prodSchurCoeffPoly μ A ξ` with their conjugate growth bound
(`TauCeti.DualWeylModule.hasConjugateGrowth_prodSchurCoeffPoly`), and recovering the Weyl Gram
norm from dual-unit covectors `A`
(`TauCeti.DualWeylModule.WeylCoord.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le`), yields
operator norm bounds on the `σ`-conjugates of Schur jet matrices for every automorphism `σ` of `ℂ`.

## Main results

* `TauCeti.WeilData.norm_ofCoords_comp_prodSchurJetMatrix_jetSeries_le`: operator norm bound for
  the `σ`-conjugate of the Schur jet matrix of a datum `F` whose conjugated jet series is a renamed
  jet series with bounded theta values.
* `TauCeti.WeilData.norm_ofCoords_comp_prodSchurJetMatrix_jetSeries_le_of_isVacuumCombination`: the
  same bound, multiplied by `B`, for `ω F` with `F` a vacuum combination of size `B` and `ω` a
  linear operator.

## Provenance

Adapted from `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`. There the conjugation of jets comes from the
semilinear map of the fixed parameters, the operator is `pairWeil`, and the weight is a lift weight;
here both conjugation and the value bound are hypotheses, the signature, operator, and diagrams are
arbitrary, and the norm is that of `TauCeti.DualWeylModule.WeylCoord`.
-/

public section
noncomputable section

open Matrix NumberField IsDedekindDomain.FiniteAdeleRing TauCeti.DualWeylModule
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)]

/-- **Operator norm bound for a conjugate of a Schur jet matrix.** Let `σ` be an automorphism of
`ℂ`, and let the jet series of `F` at scale `a`, with coefficients conjugated by `σ`, be the jet
series of `F'` at scale `t` with the variables renamed by `e`. If the theta values
`θ (ϱ (realVec y) F')` are bounded by `M`, `‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ exp u`, and `0 < L`, then the
Schur jet matrix of `F` at scale `c * a` multiplies the Weyl Gram norm of `σ`-conjugates by at most
`M * exp (schurGrowthExponent n μ L u) * (2 L + 2) ^ (#Φ · n' · n)`. -/
theorem norm_ofCoords_comp_prodSchurJetMatrix_jetSeries_le {n n' : ℕ}
    {s : Fin n' × Fin n → ℤˣ} (μ : InfinitePlace E → YoungDiagram)
    (θ : W.spaceOfData s →L[ℂ] ℂ) {F F' : W.spaceOfData s} (σ : ℂ ≃+* ℂ)
    (e : InfinitePlace E × Fin n' × Fin n ≃ InfinitePlace E × Fin n' × Fin n) {a t : ℂ}
    (hconj : MvPowerSeries.map (σ : ℂ →+* ℂ) (W.jetSeries θ a F) =
      MvPowerSeries.rename e (W.jetSeries θ t F'))
    {M : ℝ} (hM : ∀ y, ‖θ (W.dataHeisenbergRep s (W.realVec y) F')‖ ≤ M)
    {u : ℝ} {c : ℂ} (hT : ‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ Real.exp u)
    {L : ℕ} (hL : 0 < L) (ξ : (∀ w, BoundedSSYT n (μ w)) → ℂ) :
    ‖WeylCoord.ofCoords (N := fun _ ↦ n')
        (σ ∘ (prodSchurJetMatrix μ (W.jetSeries θ (c * a) F) *ᵥ ξ))‖ ≤
      M * Real.exp (schurGrowthExponent n μ L u) *
        (2 * L + 2) ^ Fintype.card (InfinitePlace E × Fin n' × Fin n) *
        ‖WeylCoord.ofCoords (N := fun _ ↦ n) (σ ∘ ξ)‖ := by
  refine WeylCoord.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le σ _ fun A hA ↦ ?_
  rw [← jetPairing_prodSchurCoeffPoly]
  exact (W.norm_map_jetPairing_jetSeries_le θ σ e hconj hM hT
    (hasConjugateGrowth_prodSchurCoeffPoly μ (σ : ℂ →+* ℂ) hA ξ hL u)).trans_eq (by ac_rfl)

/-- **Operator norm bound for conjugates of Schur jet matrices of moved vacuum combinations.** Let
`ω` be a linear operator on the space of data and `F` a vacuum combination of size `B` for the scale
`c₀`. Suppose that for each translate `ϱ_f(x) vac°` the jet series of `ω (ϱ_f(x) vac°)` at scale
`a`, conjugated by `σ`, is the jet series at scale `t` of a vector `Λ x` with the variables renamed
by `e`, and that the theta values of every `Λ x` are bounded by `M`. If
`‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ exp u` and `0 < L`, then the Schur jet matrix of `ω F` at scale `c * a`
multiplies the Weyl Gram norm of `σ`-conjugates by at most
`B * (M * exp (schurGrowthExponent n μ L u) * (2 L + 2) ^ (#Φ · n' · n))`. -/
theorem norm_ofCoords_comp_prodSchurJetMatrix_jetSeries_le_of_isVacuumCombination {n n' : ℕ}
    {s : Fin n' × Fin n → ℤˣ} (μ : InfinitePlace E → YoungDiagram)
    (θ : W.spaceOfData s →L[ℂ] ℂ) (σ : ℂ ≃+* ℂ)
    (e : InfinitePlace E × Fin n' × Fin n ≃ InfinitePlace E × Fin n' × Fin n) {c₀ a t : ℂ}
    (ω : W.spaceOfData s →ₗ[ℂ] W.spaceOfData s)
    (Λ : (Fin n' × Fin n → 𝔸ᶠ[E]) → W.spaceOfData s)
    (hconj : ∀ x, MvPowerSeries.map (σ : ℂ →+* ℂ)
      (W.jetSeries θ a (ω (W.finHeisenbergOp s x (W.integralVacuum c₀ s)))) =
        MvPowerSeries.rename e (W.jetSeries θ t (Λ x)))
    {M : ℝ} (hM : ∀ x y, ‖θ (W.dataHeisenbergRep s (W.realVec y) (Λ x))‖ ≤ M)
    {u : ℝ} {c : ℂ} (hT : ‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ Real.exp u)
    {L : ℕ} (hL : 0 < L) {B : ℝ} {F : W.spaceOfData s}
    (hF : W.IsVacuumCombination c₀ s B F) (ξ : (∀ w, BoundedSSYT n (μ w)) → ℂ) :
    ‖WeylCoord.ofCoords (N := fun _ ↦ n')
        (σ ∘ (prodSchurJetMatrix μ (W.jetSeries θ (c * a) (ω F)) *ᵥ ξ))‖ ≤
      B * (M * Real.exp (schurGrowthExponent n μ L u) *
        (2 * L + 2) ^ Fintype.card (InfinitePlace E × Fin n' × Fin n)) *
        ‖WeylCoord.ofCoords (N := fun _ ↦ n) (σ ∘ ξ)‖ := by
  refine WeylCoord.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le σ _ fun A hA ↦ ?_
  rw [← jetPairing_prodSchurCoeffPoly]
  exact (W.norm_map_jetPairing_jetSeries_le_of_isVacuumCombination θ σ e ω Λ hconj hM hT
    (hasConjugateGrowth_prodSchurCoeffPoly μ (σ : ℂ →+* ℂ) hA ξ hL u) hF).trans_eq (by ac_rfl)

end TauCeti.WeilData
