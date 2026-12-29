/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Translate
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.ThetaPullback
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Series
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaDictionary
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FourierInversion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Lines

/-!
# Resolution products of CM theta sections along a tight frame

Let `E` be a CM field with CM type `Φ` and Weil data `W`, and let `w : I → E` be a tight frame
with multiplicities `m : I → ℕ` for `Φ`. We package the resolution-product relation
(`TauCeti.WeilData.IsResolutionProduct`) for a vector `F ∈ W.finitePart 1` whose rational
translates have entire theta functions equal to products of twisted translates of entire functions
along `W.frameMatrix`, and prove that its rational theta values are products of the translated
values at `0` (`TauCeti.WeilData.IsResolutionProduct.theta_translate`), that its value at `0` is
the product of the factor values at `0` (`TauCeti.WeilData.IsResolutionProduct.theta_eq`, equal to
`1` for pure theta-power monomial sections with `t ∉ L.lattice`,
`TauCeti.WeilData.IsResolutionProduct.theta_eq_one_of_monomialSection`), that a uniform factor-norm
bound `B` at rational translates gives the bound `B ^ #(I × n)` at all finite adelic vectors
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le`, with the integrality case `B = 1`
`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one`), that for monomial
sections of weighted degree `m i.1` of a normalised pointed lattice `(L, t, a₁)` along a frame
whose rows map every rational real image into torsion points of `L.lattice`, all finite adelic
values of `F` are integral at every ultrametric place where `‖ι a₁ ^ 4 - 64‖ = 1`
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`).
The archimedean companion for the degree-one sections `L.monomialSection t a₁ 1 0 0`, which equal
`L.translatedTheta t`, bounds the `σ`-conjugate of these values by `M ^ #(I × n)` for a field
automorphism `σ : ℂ ≃+* ℂ`, where `M` bounds the `σ`-conjugates of the values at `0` of the
translates of `L.translatedTheta t` by torsion points
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_of_monomialSection`), and for a CM
lattice `(L, t, a₁)` (`Squarefree d`, `d % 8 = 7`) this specializes to the uniform bound
`exp(⌈M⌉₊) ^ #(I × n)`
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_of_isCMLattice`).

The jet series of the rational translates of a resolution product are the products of the Taylor
series of the translated factors along the rows of the frame matrix
(`TauCeti.WeilData.IsResolutionProduct.jetSeries_translate`, and at the zero translate
`TauCeti.WeilData.IsResolutionProduct.jetSeries_eq`). Resolution products of factors in
the degree-`m i.1` theta spaces of a CM point `(L, t)` exist
(`TauCeti.WeilData.exists_isResolutionProduct_of_mem_thetaSpace`, and
`TauCeti.WeilData.exists_isResolutionProduct_monomialSection` for monomial sections), and their
theta functions are fixed by the signed translations along `star δ • 𝔞₀ⁿ`, under these hypotheses:
`d ≡ 7 mod 8`; the trace-one element of `W` is `(1 + √-d) / 2` at every embedding of the CM type;
the frame is tight and its scale `b` fits the covolume of `L`; `δ ≠ 0`; the rows of the frame
matrix carry the real images of `star δ • 𝔞₀ⁿ` into `L.lattice`; and `θ` is a lattice-invariant
form with `Θ_vac ≠ 0`. The invariance holds because the normalized translations for
multiplication by `conj ω` distribute over the rows of the frame
(`TauCeti.IsRiemannTuple.normalizedTranslate_prod`) and fix each factor. For monomial sections,
`TauCeti.WeilData.exists_jetSeries_eq_prod_monomialSection` collects the jet series, the
integrality of the finite-point values, the entire theta function and its periodicity.

## Provenance

Adapted from `New.Parameters.IsResolutionProduct`,
`New.Parameters.IsResolutionProduct.theta_translate`, and
`New.Parameters.IsResolutionProduct.norm_iota_apply_le_one` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `New.Parameters` and `ℂ_[p]` to arbitrary
`WeilData`, `PeriodPair`, and seminormed / ultrametric rings.
`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le` generalizes the product-norm step of
the conjugate bound in `New.Parameters.exists_mul_vacElem_integral_bounded`, which is `h_value` in
its proof in `grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` of lsernau/grh-lean at the same
commit and the private lemma `New.Parameters.norm_gal_thetaProduct_le` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6`. There the
factors are torsion values of one theta function and the norm is that of their conjugates in `ℂ`.
`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_of_monomialSection` is adapted from
`New.Parameters.exists_norm_gal_torsion_value_le` and the same `h_value` step in the latter file
and revision. There the lattice, the scale and the frame are those of the fixed parameters and the
conjugates are taken over `K`; here they are hypotheses and the automorphism is arbitrary.
`TauCeti.WeilData.IsResolutionProduct.jetSeries_translate` and
`TauCeti.WeilData.exists_isResolutionProduct_of_mem_thetaSpace` are adapted from
`New.Parameters.IsResolutionProduct.jetSeries_translate` and
`New.Parameters.exists_isResolutionProduct_of_isTightFrame` in
`src/New/Derivatives/Vacuum/TightFrames.lean`, and the step that matches the signed translation by
a real image with the semicharacter from `New.normalizedShift_realImage` in
`src/Lib/Weil/Construction/ThetaDictionary.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from lsernau/grh-lean). There the CM lattice, the scale and the frame are those of the
fixed parameters, and the integrality of the values is part of the existence statement; here they
are hypotheses, and integrality is
`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`.
`TauCeti.WeilData.exists_jetSeries_eq_prod_monomialSection` is adapted from
`New.Data.exists_integral_isThetaFunction_twelveTaylor_eq` in
`src/New/Derivatives/Sharpness/BoundAttained.lean` of the same repository and revision. There the
space is that of the `12 × 1` matrices and the product is regrouped into twelve copies of the
series `∏ y(μ_i z) ^ e θ(μ_i z) ^ c`; here it stays indexed by the rows of the frame matrix.

## References

* J. H. Conway, N. J. A. Sloane, *Low-dimensional lattices V*, Proc. Roy. Soc. London Ser. A 426
  (1989), 211–232.
* T. Finis, *Divisibility of anticyclotomic L-functions and theta functions with complex
  multiplication*, Ann. of Math. 163 (2006), 767–807.
-/

public section
noncomputable section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing ComplexConjugate Pointwise Real

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Resolution products and ultrametric integrality -/

section ResolutionProduct

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I]

/-- A vector `F ∈ W.finitePart 1` is a **resolution product** of the entire functions `f i` along
the frame `w : I → E` with multiplicities `m : I → ℕ` at scale `b` for the lattice `L` (read
through the continuous linear functional `θ`) if for every rational vector `γ : n → E`, the entire
theta function of the finite translate `ϱ(finVec (α⁻¹ γ)) F` is the product of the degree-`m i.1`
twisted translates of `f i` by `-(W.frameMatrix n b w *ᵥ W.realImage γ) i`, evaluated along the
rows of `W.frameMatrix n b w`. -/
structure IsResolutionProduct (L : PeriodPair) (b : ℂ) (w : I → E) (m : I → ℕ)
    (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ) (f : I × n → ℂ → ℂ)
    (F : W.spaceOfData (1 : n → ℤˣ)) : Prop where
  /-- `F` lies in the finite part of the space of data. -/
  mem_finitePart : F ∈ W.finitePart 1
  /-- Each factor `f i` is an entire function. -/
  differentiable (i : I × n) : Differentiable ℂ (f i)
  /-- The entire theta function of every rational finite translate factors along `frameMatrix`. -/
  entireTheta_translate (γ : n → E) (z : InfinitePlace E × n → ℂ) :
    W.entireTheta θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F) z =
      ∏ i : I × n,
        (m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
          (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) ((W.frameMatrix n b w *ᵥ z) i)

/-- The theta value of a rational finite translate of a resolution product `F` is the product of
the translated factor values at `0`. -/
theorem IsResolutionProduct.theta_translate {W : WeilData Φ} {L : PeriodPair} {b : ℂ}
    {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F) (γ : n → E) :
    θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F) =
      ∏ i : I × n,
        (m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
          (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) 0 := by
  have h0 := hF.entireTheta_translate γ 0
  rw [W.entireTheta_apply, W.realVec_zero, (W.dataHeisenbergRep 1).zero_apply] at h0
  simpa only [Pi.zero_apply, norm_zero, ofReal_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
    zero_div, Complex.exp_zero, mul_one, mulVec_zero] using h0

/-- The theta value of a resolution product `F` is the product of the factor values at `0`. -/
theorem IsResolutionProduct.theta_eq {W : WeilData Φ} {L : PeriodPair} {b : ℂ}
    {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F) :
    θ F = ∏ i : I × n, f i 0 := by
  simpa using hF.theta_translate 0

/-- A resolution product of pure theta-power monomial sections `L.monomialSection t a₁ (r i) 0 0`
with `t ∉ L.lattice` satisfies the normalization `θ F = 1`. -/
theorem IsResolutionProduct.theta_eq_one_of_monomialSection {W : WeilData Φ} {L : PeriodPair}
    {t a₁ b : ℂ} {w : I → E} {m : I → ℕ} {r : I × n → ℕ}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {F : W.spaceOfData (1 : n → ℤˣ)}
    (ht : t ∉ L.lattice)
    (hF : W.IsResolutionProduct L b w m θ (fun i ↦ L.monomialSection t a₁ (r i) 0 0) F) :
    θ F = 1 := by
  simp [hF.theta_eq, PeriodPair.monomialSection_apply, L.translatedTheta_zero ht]

/-- **Norm bound for finite values of a resolution product.** If every twisted-translated factor
at a rational vector has image of norm at most `B` under `ι : ℂ →+* K`, then
`‖ι (θ (ϱ(finVec y) F))‖ ≤ B ^ #(I × n)` for every finite adelic vector `y ∈ 𝔸_f^n`: the theta
value is a product of `#(I × n)` such factors. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le {W : WeilData Φ} {L : PeriodPair} {b : ℂ}
    {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F)
    {K : Type*} [SeminormedCommRing K] [NormOneClass K] (ι : ℂ →+* K) {B : ℝ}
    (hbound : ∀ (γ : n → E) (i : I × n),
      ‖ι ((m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
        (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) 0)‖ ≤ B)
    (y : n → 𝔸ᶠ[E]) :
    ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ B ^ Fintype.card (I × n) := by
  obtain ⟨γ, -, hγ⟩ := W.exists_finImage_approx hF.mem_finitePart y
  rw [← hγ, hF.theta_translate γ, map_prod]
  exact Finset.univ.val.norm_prod_map_le_pow_card _ fun i _ ↦ hbound γ i

/-- **Unit-ball bound for finite values of a resolution product.** If every twisted-translated
factor at a rational vector has image of norm at most `1` under `ι : ℂ →+* K`, then
`‖ι (θ (ϱ(finVec y) F))‖ ≤ 1` for every finite adelic vector `y ∈ 𝔸_f^n`.
This is the case `B = 1` of `IsResolutionProduct.norm_map_apply_finVec_le`. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le_one {W : WeilData Φ} {L : PeriodPair} {b : ℂ}
    {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F)
    {K : Type*} [SeminormedCommRing K] [NormOneClass K] (ι : ℂ →+* K)
    (hbound : ∀ (γ : n → E) (i : I × n),
      ‖ι ((m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
        (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) 0)‖ ≤ 1)
    (y : n → 𝔸ᶠ[E]) :
    ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ 1 := by
  simpa using hF.norm_map_apply_finVec_le ι hbound y

/-- **Ultrametric integrality of finite values of a monomial resolution product.** If `F` is a
resolution product of monomial sections of weighted degree `m i.1` of a normalised pointed lattice
`(L, t, a₁)` along a frame `w` whose rows carry every rational real image into torsion points of
`L.lattice`, then for every ultrametric normed field `K` and ring homomorphism `ι : ℂ →+* K` with
`‖ι a₁ ^ 4 - 64‖ = 1`, the value `θ (ϱ(finVec y) F)` is integral (`‖ι (θ (ϱ(finVec y) F))‖ ≤ 1`)
for every `y ∈ 𝔸_f^n`. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection {W : WeilData Φ}
    {L : PeriodPair} {t a₁ b : ℂ} {w : I → E} {m : I → ℕ}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {F : W.spaceOfData (1 : n → ℤˣ)}
    {x : I × n → ℕ × ℕ × ℕ}
    (h : L.IsNormalizedPointed t a₁) (hx : ∀ i, (x i).1 + 2 * (x i).2.1 + 3 * (x i).2.2 = m i.1)
    (hF : W.IsResolutionProduct L b w m θ
      (fun i ↦ L.monomialSection t a₁ (x i).1 (x i).2.1 (x i).2.2) F)
    (htors : ∀ (γ : n → E) (i : I × n),
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice.torsionPoints)
    {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1)
    (y : n → 𝔸ᶠ[E]) :
    ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ 1 :=
  hF.norm_map_apply_finVec_le_one ι (fun γ i ↦ by
    obtain ⟨k, hk, hmem⟩ := Submodule.mem_torsionPoints_iff.mp (htors γ i)
    have hneg : (k : ℂ) * (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) ∈ L.lattice := by
      rw [mul_neg, ← nsmul_eq_mul]
      exact L.lattice.neg_mem hmem
    rw [← hx i]
    exact h.norm_twistedTranslate_monomialSection_zero_le_one ι hdisc hk hneg
      (x i).1 (x i).2.1 (x i).2.2) y

/-- **Conjugates of a resolution product of degree-one sections are bounded.** Let `F` be a
resolution product of the degree-one theta sections `L.monomialSection t a₁ 1 0 0` along a frame `w`
whose frame matrix carries every rational real image into a torsion point of `L.lattice`. For a
field automorphism `σ` of `ℂ`, if `M` bounds the `σ`-conjugates of the values at `0` of the twisted
translates of `L.translatedTheta t` by every torsion point of `L.lattice` (the hypothesis `hM`),
then `M ^ Fintype.card (I × n)` bounds `‖σ (θ (ϱ(finVec y) F))‖` for every finite adelic vector
`y`.

For a CM lattice `(L, t, a₁)` with `d` squarefree and `d ≡ 7 mod 8`, the hypothesis `hM` is supplied
uniformly in `σ` (writing a torsion point as a rational multiple of a lattice period) by
`PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le`, whose `M`
depends only on `d`, so the explicit base `M` exposes how the bound grows with the frame size,
uniformly across levels. Taking `B := M ^ Fintype.card (I × n)` supplies the conjugate-bound
hypothesis consumed by `TauCeti.WeilData.exists_isVacuumScale_of_forall_norm_le`. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le_of_monomialSection {W : WeilData Φ}
    {L : PeriodPair} {t a₁ b : ℂ} {M : ℝ} {w : I → E}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {F : W.spaceOfData (1 : n → ℤˣ)}
    (hF : W.IsResolutionProduct L b w (fun _ ↦ 1) θ (fun _ ↦ L.monomialSection t a₁ 1 0 0) F)
    (htors : ∀ (γ : n → E) (i : I × n),
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice.torsionPoints)
    (σ : ℂ ≃+* ℂ)
    (hM : ∀ p ∈ L.lattice.torsionPoints,
      ‖σ ((ZLattice.sigmaSignData L.lattice).twistedTranslate p (L.translatedTheta t) 0)‖ ≤ M)
    (y : n → 𝔸ᶠ[E]) :
    ‖σ (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ M ^ Fintype.card (I × n) := by
  -- The degree-one monomial section is the translated theta function.
  have hmono : L.monomialSection t a₁ 1 0 0 = L.translatedTheta t := by
    funext z; simp
  refine hF.norm_map_apply_finVec_le (σ : ℂ →+* ℂ) (fun γ i ↦ ?_) y
  -- Each factor is a translate of `L.translatedTheta t` by a torsion point, bounded by `M`.
  rw [one_nsmul, hmono, RingHom.coe_coe]
  exact hM _ (L.lattice.torsionPoints.neg_mem (htors γ i))

/-- **Conjugate bound for finite values of a degree-one CM monomial resolution product.** If `F`
is a resolution product of the degree-one monomial section `L.monomialSection t a₁ 1 0 0` of a CM
lattice `(L, t, a₁)` (`Squarefree d`, `d % 8 = 7`) along a frame `w` whose rows carry every
rational real image into torsion points of `L.lattice`, then for every automorphism `σ : ℂ ≃+* ℂ`
and every finite adelic vector `x ∈ 𝔸_f^n`,
`‖σ (θ (ϱ(finVec x) F))‖ ≤ exp(⌈M⌉₊) ^ #(I × n)`, where `M` is the uniform conjugate bound
`PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le`. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le_of_isCMLattice {W : WeilData Φ}
    {L : PeriodPair} {d : ℕ} {t a₁ b : ℂ} (hs : Squarefree d) (hd : d % 8 = 7)
    (hC : L.IsCMLattice d t a₁) {w : I → E}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {F : W.spaceOfData (1 : n → ℤˣ)}
    (hF : W.IsResolutionProduct L b w (fun _ ↦ 1) θ (fun _ ↦ L.monomialSection t a₁ 1 0 0) F)
    (htors : ∀ (γ : n → E) (i : I × n),
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice.torsionPoints)
    (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]) :
    ‖σ (θ (W.dataHeisenbergRep 1 (W.finVec x) F))‖ ≤
      Real.exp (⌈(PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
        hs hd).choose⌉₊ : ℝ) ^ Fintype.card (I × n) := by
  set M : ℝ := (PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
    hs hd).choose
  have hM := (PeriodPair.IsCMLattice.exists_norm_map_twistedTranslate_translatedTheta_zero_le
    hs hd).choose_spec
  refine hF.norm_map_apply_finVec_le_of_monomialSection htors σ (fun p hp ↦ ?_) x
  obtain ⟨k, hk, hmem⟩ := Submodule.mem_torsionPoints_iff.mp hp
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hu : cmEmbedding d (algebraMap ℚ _ (k : ℚ)⁻¹) * (k • p) = p := by
    rw [cmEmbedding_apply, AlgHom.commutes, map_inv₀, map_natCast, nsmul_eq_mul,
      inv_mul_cancel_left₀ hk0]
  rw [← hu]
  exact (hM L t a₁ hC _ hmem σ (algebraMap ℚ _ (k : ℚ)⁻¹)).trans
    ((by linarith [Real.add_one_le_exp M] : M ≤ Real.exp M).trans
      (Real.exp_le_exp.mpr (Nat.le_ceil M)))

/-- **Existence of resolution products.** Let `(L, t)` be a CM point with `d ≡ 7 mod 8`, let every
embedding of the CM type send the trace-one element of `W` to `ω = (1 + √-d) / 2`, and let `w` be a
tight frame with multiplicities `m` whose scale `b` fits the covolume of `L`. Let `δ ≠ 0`, and
suppose that the rows of the frame matrix carry the real images of `star δ • 𝔞₀ⁿ` into the periods
of `L`. Then, for a lattice-invariant form `θ` with `Θ_vac ≠ 0` and
factors `f i` in the degree-`m i.1` theta spaces of `(L, t)`, there is a resolution product `F` of
the `f i`, and `Θ_F` is fixed by the signed translations along `star δ • 𝔞₀ⁿ`. -/
theorem exists_isResolutionProduct_of_mem_thetaSpace [DecidableEq (InfinitePlace E)]
    {L : PeriodPair} {d : ℕ} {t : ℂ} (hcm : L.IsCMPoint d t) (hd : d % 8 = 7)
    (hω : ∀ τ, Φ.embedding τ W.traceOne = cmOmega d)
    {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j))
    {f : I × n → ℂ → ℂ}
    (hf : ∀ i, f i ∈ (m i.1 • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hne : W.entireTheta θ (W.dataVacuum 1) ≠ 0)
    {δ : E} (hδ : δ ≠ 0)
    (hL : ∀ γ ∈ star δ • W.idealLattice n, ∀ i,
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice) :
    ∃ F, W.IsResolutionProduct L b w m θ f F ∧
      ∀ γ ∈ star δ • W.idealLattice n, (W.semichar (W.finImage γ) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ F) =
          W.entireTheta θ F := by
  classical
  let Eθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  -- The rows of the frame matrix, and the product `S` of the factors along them.
  let A (i : I × n) : (InfinitePlace E × n → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (Matrix.mulVecCLM (W.frameMatrix n b w))
  let S : (InfinitePlace E × n → ℂ) → ℂ := fun z ↦ ∏ i, f i (A i z)
  -- The rows of the frame matrix are a Riemann tuple to the form of the theta datum, from the
  -- forms of the factors' data, with or without the twist by the character of `t`.
  have htuple₀ : IsRiemannTuple (fun i : I × n ↦ (m i.1 • ZLattice.sigmaSignData L.lattice).form)
      (W.thetaDatum n).form A 0 := by
    rw [form_thetaDatum]
    exact W.isRiemannTuple_frameMatrix hw harea
  have htuple : IsRiemannTuple (fun i : I × n ↦ (m i.1 • Eθ).form) (W.thetaDatum n).form A 0 := by
    simpa only [Eθ, AppellHumbertData.form_nsmul, AppellHumbertData.form_add_ofAddChar]
      using htuple₀
  have hS : Differentiable ℂ S := by
    have := fun i ↦ AppellHumbertData.differentiable_of_mem_thetaSpace (hf i)
    fun_prop
  -- `S` is fixed by the signed translations along `star δ • 𝔞₀ⁿ`: the normalized translation for
  -- multiplication by `conj ω` distributes over the rows, and fixes each factor, since the rows
  -- carry `u_γ` to periods and the factors have the canonical semicharacters.
  have hinv : ∀ γ ∈ star δ • W.idealLattice n, (W.semichar (W.finImage γ) : ℂ) •
      (W.thetaDatum n).twistedTranslate (W.realImage γ) S = S := by
    intro γ hγ
    let c : ℂ →L[ℂ] ℂ := conj (cmOmega d) • ContinuousLinearMap.id ℂ ℂ
    have hfac (i : I × n) :
        (m i.1 • Eθ).normalizedTranslate c (A i (W.realImage γ)) (f i) = f i := by
      have hl : A i (W.realImage γ) ∈ L.lattice := by simpa [A] using hL γ hγ i
      have h := AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace (hf i)
        (⟨_, hl⟩ : L.lattice)
      rw [AppellHumbertData.normalizedTranslate_apply, h, smul_smul,
        AppellHumbertData.semichar_nsmul, Pi.pow_apply,
        hcm.semichar_translatedTheta_eq_circleExp hd ⟨_, hl⟩, ← Circle.exp_nsmul]
      simp [c, Eθ, smul_eq_mul, nsmul_eq_mul, mul_left_comm]
    have h := htuple.normalizedTranslate_prod (conj (cmOmega d) • ContinuousLinearMap.id ℂ _)
      (fun _ ↦ c) (W.realImage γ) f (fun i ↦ by simp [c])
    simp only [hfac, Pi.zero_apply, add_zero] at h
    have hc : (conj (cmOmega d) • ContinuousLinearMap.id ℂ _) (W.realImage γ) =
        conj (cmOmega d) • W.realImage γ := by simp
    simp only [AppellHumbertData.normalizedTranslate_apply,
      AppellHumbertData.riemannForm_eq_form_riemannForm, form_thetaDatum, hc] at h
    rwa [← W.inv_semichar_finImage_eq_circleExp hω, Circle.coe_inv, inv_inv] at h
  obtain ⟨F, hF, hFS⟩ := W.exists_mem_finitePart_entireTheta_eq hθ hne hδ hS hinv
  refine ⟨F, ⟨hF, fun i ↦ AppellHumbertData.differentiable_of_mem_thetaSpace (hf i),
    fun γ z ↦ ?_⟩, by rwa [hFS]⟩
  have h := congrFun (htuple₀.twistedTranslate_prod (-W.realImage γ) f) z
  rw [W.entireTheta_dataHeisenbergRep_finVec_finImage hθ, hFS]
  simpa [S, A, Matrix.mulVec_neg] using h

/-- **Existence of resolution products of monomial sections.** The case of
`TauCeti.WeilData.exists_isResolutionProduct_of_mem_thetaSpace` in which the factors are the
monomial sections of `(L, t)` of weighted degrees `m i.1`. -/
theorem exists_isResolutionProduct_monomialSection [DecidableEq (InfinitePlace E)]
    {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} (hcm : L.IsCMPoint d t) (hd : d % 8 = 7)
    (hω : ∀ τ, Φ.embedding τ W.traceOne = cmOmega d)
    {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j))
    (x : I × n → ℕ × ℕ × ℕ) (hx : ∀ i, (x i).1 + 2 * (x i).2.1 + 3 * (x i).2.2 = m i.1)
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hne : W.entireTheta θ (W.dataVacuum 1) ≠ 0)
    {δ : E} (hδ : δ ≠ 0)
    (hL : ∀ γ ∈ star δ • W.idealLattice n, ∀ i,
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice) :
    ∃ F, W.IsResolutionProduct L b w m θ
        (fun i ↦ L.monomialSection t a₁ (x i).1 (x i).2.1 (x i).2.2) F ∧
      ∀ γ ∈ star δ • W.idealLattice n, (W.semichar (W.finImage γ) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ F) =
          W.entireTheta θ F :=
  W.exists_isResolutionProduct_of_mem_thetaSpace hcm hd hω hw harea
    (fun i ↦ by
      rw [← hx i]
      exact L.monomialSection_mem_thetaSpace hcm.two_mul_mem a₁ (x i).1 (x i).2.1 (x i).2.2)
    hθ hne hδ hL

/-- **Jet series of the rational translates of a resolution product.** For a resolution product
`F`, the jet series at scale `c` of the translate of `F` by the finite image of a rational vector
`γ` is the product of the Taylor series at `0` of the translated factors, each evaluated at the
linear form given by the corresponding row of `c • W.frameMatrix n b w`. -/
theorem IsResolutionProduct.jetSeries_translate [DecidableEq (InfinitePlace E)]
    {L : PeriodPair} {b : ℂ} {w : I → E}
    {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F) (γ : n → E)
    (c : ℂ) :
    W.jetSeries θ c (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F) =
      ∏ i : I × n, (taylorSeries ((m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
          (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i)) 0).subst
        (∑ p, (c * W.frameMatrix n b w i p) • MvPowerSeries.X p) := by
  have hmem := W.dataHeisenbergRep_finVec_mem_finitePart 1 (W.finImage γ) hF.mem_finitePart
  refine W.jetSeries_eq_prod_of_entireTheta_smul θ
    (W.projReal_eq_self_of_mem_finitePart 1 hmem)
    (fun i ↦ (AppellHumbertData.differentiable_twistedTranslate _
      (hF.differentiable i)).analyticAt 0) fun z ↦ ?_
  rw [hF.entireTheta_translate]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
  exact (dotProduct_smul c (W.frameMatrix n b w i) z).trans (smul_dotProduct c _ _).symm

/-- **Jet series of a resolution product.** The jet series at scale `c` of a resolution product
`F` is the product of the Taylor series at `0` of the factors, each evaluated at the linear form
given by the corresponding row of `c • W.frameMatrix n b w`. -/
theorem IsResolutionProduct.jetSeries_eq [DecidableEq (InfinitePlace E)]
    {W : WeilData Φ} {L : PeriodPair} {b : ℂ} {w : I → E}
    {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F) (c : ℂ) :
    W.jetSeries θ c F =
      ∏ i : I × n, (taylorSeries (f i) 0).subst
        (∑ p, (c * W.frameMatrix n b w i p) • MvPowerSeries.X p) := by
  simpa using IsResolutionProduct.jetSeries_translate W hF 0 c

/-- **Lifting monomial sections along a tight frame.** In the setting of
`TauCeti.WeilData.exists_isResolutionProduct_monomialSection`, let `(L, t, a₁)` be normalized
pointed, let the rows of the frame matrix carry every rational real image into torsion points of
`L.lattice`, and let `ι : ℂ →+* K` be ultrametric with `‖ι a₁ ^ 4 - 64‖ = 1`. Then there is a
vector `F` whose jet series at every scale `c` is the product of the Taylor series at `0` of the
monomial sections along the rows of `c • W.frameMatrix n b w`, whose finite-point theta values are
integral at `ι`, and whose theta function is entire and fixed by the signed translations along
`star δ • 𝔞₀ⁿ`. -/
theorem exists_jetSeries_eq_prod_monomialSection [DecidableEq (InfinitePlace E)]
    {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} (hcm : L.IsCMPoint d t) (hd : d % 8 = 7)
    (hpt : L.IsNormalizedPointed t a₁)
    (hω : ∀ τ, Φ.embedding τ W.traceOne = cmOmega d)
    {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j))
    (x : I × n → ℕ × ℕ × ℕ) (hx : ∀ i, (x i).1 + 2 * (x i).2.1 + 3 * (x i).2.2 = m i.1)
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hne : W.entireTheta θ (W.dataVacuum 1) ≠ 0)
    {δ : E} (hδ : δ ≠ 0)
    (hL : ∀ γ ∈ star δ • W.idealLattice n, ∀ i,
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice)
    (htors : ∀ (γ : n → E) (i : I × n),
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice.torsionPoints)
    {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) :
    ∃ F : W.spaceOfData (1 : n → ℤˣ),
      (∀ c : ℂ, W.jetSeries θ c F = ∏ i : I × n,
        (taylorSeries (L.monomialSection t a₁ (x i).1 (x i).2.1 (x i).2.2) 0).subst
          (∑ p, (c * W.frameMatrix n b w i p) • MvPowerSeries.X p)) ∧
      (∀ y : n → 𝔸ᶠ[E], ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ 1) ∧
      Differentiable ℂ (W.entireTheta θ F) ∧
      ∀ γ ∈ star δ • W.idealLattice n, (W.semichar (W.finImage γ) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ F) =
          W.entireTheta θ F := by
  obtain ⟨F, hF, hinv⟩ := W.exists_isResolutionProduct_monomialSection hcm hd hω hw harea x hx hθ
    hne hδ hL
  exact ⟨F, hF.jetSeries_eq,
    IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection hpt hx hF htors ι hdisc,
    W.differentiable_entireTheta θ (W.projReal_eq_self_of_mem_finitePart 1 hF.mem_finitePart),
    hinv⟩

end ResolutionProduct

end TauCeti.WeilData
