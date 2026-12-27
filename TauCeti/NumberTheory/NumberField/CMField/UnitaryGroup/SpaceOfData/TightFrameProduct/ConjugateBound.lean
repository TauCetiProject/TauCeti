/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.TightFrameProduct
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Translate

/-!
# Conjugates of a resolution product of translated theta functions are bounded

Let `E` be a CM field with CM type `Φ` and Weil data `W`, let `L` be a period pair, and let
`t a₁ : ℂ`. Suppose `F ∈ W.finitePart 1` is a resolution product of the degree-one theta sections
`L.monomialSection t a₁ 1 0 0`, which equal `L.translatedTheta t`, along a frame `w` whose frame
matrix carries every rational real image into a torsion point of `L.lattice`. If `M` bounds the
conjugates of the values at `0` of the twisted translates of `L.translatedTheta t` by every torsion
point of `L.lattice`, then `M ^ Fintype.card (I × n)` bounds the absolute value of every
field-automorphism conjugate of the finite adelic theta values of `F`.

The finite values of `F` are products of the values at `0` of twisted translates of
`L.translatedTheta t` by torsion points of `L.lattice`
(`TauCeti.WeilData.IsResolutionProduct.theta_translate`, using that the frame matrix sends rational
real images into `L.lattice.torsionPoints`). The factor hypothesis `hM` bounds the conjugate of
each such factor by `M`, and the product over the frame then has the explicit bound
`M ^ Fintype.card (I × n)`, independent of the automorphism and the finite point, via the general
product estimate `TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le`.

The hypothesis `hM` concerns only the given `L` and `t`. When `(L, t, a₁)` is a CM lattice for
`ω = (1 + √-d) / 2` with `d` squarefree and `d ≡ 7 mod 8`, it is supplied (after writing a torsion
point as a rational multiple of a lattice period) by
`PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le`, with an `M`
depending only on `d`; keeping `M` explicit then lets a consumer track how the bound grows with the
frame size across levels. This is the archimedean half of the input to the vacuum scale criterion
`TauCeti.WeilData.exists_isVacuumScale_of_forall_norm_le`, whose ultrametric half is
`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`.

## Provenance

Adapted from `New.Parameters.exists_norm_gal_torsion_value_le` and the value bound `h_value`
inside `New.Parameters.exists_mul_vacElem_integral_bounded` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
lattice, the scale and the frame are those of the fixed parameters and the conjugates are taken
over `K`; here they are hypotheses and the automorphism is arbitrary.
-/

public section
noncomputable section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing ComplexConjugate Pointwise Real

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I]

/-- **Conjugates of a resolution product of degree-one sections are bounded.** Let `F` be a
resolution product of the degree-one theta sections `L.monomialSection t a₁ 1 0 0` along a frame `w`
whose frame matrix carries every rational real image into a torsion point of `L.lattice`. If `M`
bounds the conjugates of the values at `0` of the twisted translates of `L.translatedTheta t` by
every torsion point of `L.lattice` (the hypothesis `hM`), then `M ^ Fintype.card (I × n)` bounds
`‖σ (θ (ϱ(finVec y) F))‖` over every automorphism `σ` of `ℂ` and every finite adelic vector `y`.

For a CM lattice `(L, t, a₁)` with `d` squarefree and `d ≡ 7 mod 8`, the hypothesis `hM` is supplied
(writing a torsion point as a rational multiple of a lattice period) by
`PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le`, whose `M`
depends only on `d`, so the explicit base `M` exposes how the bound grows with the frame size,
uniformly across levels. Taking `B := M ^ Fintype.card (I × n)` supplies the conjugate-bound
hypothesis consumed by `TauCeti.WeilData.exists_isVacuumScale_of_forall_norm_le`. The product step
reuses the general estimate `IsResolutionProduct.norm_map_apply_finVec_le`. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le_of_monomialSection
    {L : PeriodPair} {t a₁ b : ℂ} {M : ℝ} {w : I → E}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {F : W.spaceOfData (1 : n → ℤˣ)}
    (hM : ∀ p ∈ L.lattice.torsionPoints, ∀ (σ : ℂ ≃+* ℂ),
      ‖σ ((ZLattice.sigmaSignData L.lattice).twistedTranslate p (L.translatedTheta t) 0)‖ ≤ M)
    (hF : W.IsResolutionProduct L b w (fun _ ↦ 1) θ (fun _ ↦ L.monomialSection t a₁ 1 0 0) F)
    (htors : ∀ (γ : n → E) (i : I × n),
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice.torsionPoints) :
    ∀ (σ : ℂ ≃+* ℂ) (y : n → 𝔸ᶠ[E]),
      ‖σ (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ M ^ Fintype.card (I × n) := by
  -- The degree-one monomial section is the translated theta function.
  have hmono : L.monomialSection t a₁ 1 0 0 = L.translatedTheta t := by
    funext z; simp
  intro σ y
  -- The general product estimate reduces the bound to the conjugate of each translated factor.
  refine hF.norm_map_apply_finVec_le (σ : ℂ →+* ℂ) (fun γ i ↦ ?_) y
  -- Each factor is a translate of `L.translatedTheta t` by a torsion point, bounded by `M`.
  rw [one_nsmul, hmono, RingHom.coe_coe]
  exact hM _ (L.lattice.torsionPoints.neg_mem (htors γ i)) σ

end TauCeti.WeilData
