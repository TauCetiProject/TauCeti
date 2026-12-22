/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.FrameMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.ThetaPullback
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Series
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaDictionary
import TauCeti.Analysis.Complex.AppellHumbert.Restrict
import TauCeti.Analysis.Normed.Ring.Basic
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
values at `0` (`TauCeti.WeilData.IsResolutionProduct.theta_translate`), that uniform factor-norm
bounds at rational translates imply norm bounds at all finite adelic vectors
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one`), and that for monomial
sections of weighted degree `m i.1` of a normalised pointed lattice `(L, t, a₁)` along a frame
whose rows map every rational real image into torsion points of `L.lattice`, all finite adelic
values of `F` are integral at every ultrametric place where `‖ι a₁ ^ 4 - 64‖ = 1`
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`).

The jet series of the rational translates of a resolution product are the products of the Taylor
series of the translated factors along the rows of the frame matrix
(`TauCeti.WeilData.IsResolutionProduct.jetSeries_translate`). Resolution products of factors in
the degree-`m i.1` theta spaces of a CM point `(L, t)` exist
(`TauCeti.WeilData.exists_isResolutionProduct_of_mem_thetaSpace`, and
`TauCeti.WeilData.exists_isResolutionProduct_monomialSection` for monomial sections), and their
theta functions are fixed by the signed translations along `star δ • 𝔞₀ⁿ`, under these hypotheses:
`d ≡ 7 mod 8`; the trace-one element of `W` is `(1 + √-d) / 2` at every embedding of the CM type;
the frame is tight and its scale `b` fits the covolume of `L`; `δ ≠ 0` with
`star δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`; the rows of the frame matrix carry the real images of `star δ • 𝔞₀ⁿ` into
`L.lattice`; and `θ` is a lattice-invariant form with `Θ_vac ≠ 0`.

## Provenance

Adapted from `New.Parameters.IsResolutionProduct`,
`New.Parameters.IsResolutionProduct.theta_translate`, and
`New.Parameters.IsResolutionProduct.norm_iota_apply_le_one` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `New.Parameters` and `ℂ_[p]` to arbitrary
`WeilData`, `PeriodPair`, and seminormed / ultrametric rings.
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

/-- **Norm bound for finite values of a resolution product.** If every twisted-translated factor
at a rational vector has image of norm at most `1` under `ι : ℂ →+* K`, then `‖ι (θ (ϱ(finVec y)
F))‖ ≤ 1` for every finite adelic vector `y ∈ 𝔸_f^n`. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le_one {W : WeilData Φ} {L : PeriodPair} {b : ℂ}
    {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F)
    {K : Type*} [SeminormedCommRing K] [NormOneClass K] (ι : ℂ →+* K)
    (hbound : ∀ (γ : n → E) (i : I × n),
      ‖ι ((m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
        (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) 0)‖ ≤ 1)
    (y : n → 𝔸ᶠ[E]) :
    ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ 1 := by
  obtain ⟨γ, -, hγ⟩ := W.exists_finImage_approx hF.mem_finitePart y
  rw [← hγ, hF.theta_translate γ, map_prod]
  exact TauCeti.norm_prod_le_one fun i _ ↦ hbound γ i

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

/-- **Existence of resolution products.** Let `(L, t)` be a CM point with `d ≡ 7 mod 8`, let every
embedding of the CM type send the trace-one element of `W` to `ω = (1 + √-d) / 2`, and let `w` be a
tight frame with multiplicities `m` whose scale `b` fits the covolume of `L`. Let `δ ≠ 0` with
`star δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`, and suppose that the rows of the frame matrix carry the real images of
`star δ • 𝔞₀ⁿ` into the periods of `L`. Then, for a lattice-invariant form `θ` with `Θ_vac ≠ 0` and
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
    {δ : E} (hδ : δ ≠ 0) (hle : star δ • W.idealLattice n ≤ W.idealLattice n)
    (hL : ∀ γ ∈ star δ • W.idealLattice n, ∀ i,
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice) :
    ∃ F, W.IsResolutionProduct L b w m θ f F ∧
      ∀ γ ∈ star δ • W.idealLattice n, (W.semichar (W.finImage γ) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ F) =
          W.entireTheta θ F := by
  classical
  let S : (InfinitePlace E × n → ℂ) → ℂ := fun z ↦ ∏ i, f i ((W.frameMatrix n b w *ᵥ z) i)
  let Λ : Submodule ℤ (InfinitePlace E × n → ℂ) :=
    ((star δ • W.idealLattice n).restrictScalars ℤ).map W.realImage.toIntLinearMap
  have hmem (γ : n → E) (hγ : γ ∈ star δ • W.idealLattice n) : W.realImage γ ∈ Λ :=
    Submodule.mem_map_of_mem (f := W.realImage.toIntLinearMap) hγ
  have hΛ : Λ ≤ W.realLattice n := fun _ hl ↦ by
    obtain ⟨γ, hγ, rfl⟩ := Submodule.mem_map.1 hl
    exact W.mem_realLattice.2 ⟨γ, hle hγ, by simp⟩
  let D := (W.thetaDatum n).restrict hΛ
  -- The semicharacter of `D` at the real image of `γ` is the inverse of `semi(α⁻¹ γ)`.
  have hsemi (γ : n → E) (hγ : γ ∈ star δ • W.idealLattice n) :
      D.semichar ⟨W.realImage γ, hmem γ hγ⟩ = (W.semichar (W.finImage γ))⁻¹ := by
    have h : Submodule.inclusion hΛ ⟨W.realImage γ, hmem γ hγ⟩ =
        W.realLatticeEquiv n ⟨γ, hle hγ⟩ := Subtype.ext (by simp)
    rw [AppellHumbertData.semichar_restrict_apply, h, semichar_thetaDatum_realLatticeEquiv]
  have hχ : ∀ l : Λ,
      D.semichar l = Circle.exp (π * D.riemannForm l (conj (cmOmega d) • (l : _ → ℂ))) := by
    rintro ⟨_, hl⟩
    obtain ⟨γ, hγ, rfl⟩ := Submodule.mem_map.1 hl
    refine (hsemi γ hγ).trans ?_
    rw [W.inv_semichar_finImage_eq_circleExp hω,
      AppellHumbertData.riemannForm_eq_form_riemannForm, AppellHumbertData.form_restrict,
      form_thetaDatum, Submodule.coe_mk, AddMonoidHom.coe_toIntLinearMap]
  have hS : S ∈ D.thetaSpace :=
    W.prod_frameMatrix_mem_thetaSpace hcm hd hw harea hf D
      (by simp [D]) (fun i _ hl ↦ by
        obtain ⟨γ, hγ, rfl⟩ := Submodule.mem_map.1 hl
        exact hL γ hγ i) hχ
  -- `S` is fixed by the signed translations along `star δ • 𝔞₀ⁿ`.
  have hinv : ∀ γ ∈ star δ • W.idealLattice n, (W.semichar (W.finImage γ) : ℂ) •
      (W.thetaDatum n).twistedTranslate (W.realImage γ) S = S := by
    intro γ hγ
    have h := AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace hS
      ⟨W.realImage γ, hmem γ hγ⟩
    rw [AppellHumbertData.twistedTranslate_restrict, hsemi γ hγ] at h
    rw [h, smul_smul, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]
  obtain ⟨F, hF, hFS⟩ := W.exists_mem_finitePart_entireTheta_eq hθ hne hδ
    (AppellHumbertData.differentiable_of_mem_thetaSpace hS) hinv
  refine ⟨F, ⟨hF, fun i ↦ AppellHumbertData.differentiable_of_mem_thetaSpace (hf i),
    fun γ z ↦ ?_⟩, by rwa [hFS]⟩
  -- The rows of the frame matrix are a Riemann tuple to the form of the theta datum.
  have htuple : IsRiemannTuple (fun i : I × n ↦ (m i.1 • ZLattice.sigmaSignData L.lattice).form)
      (W.thetaDatum n).form
      (fun i ↦ (ContinuousLinearMap.proj i).comp (Matrix.mulVecCLM (W.frameMatrix n b w))) 0 := by
    rw [form_thetaDatum]
    exact W.isRiemannTuple_frameMatrix hw harea
  have h := congrFun (htuple.twistedTranslate_prod (-W.realImage γ) f) z
  rw [W.entireTheta_dataHeisenbergRep_finVec_finImage hθ, hFS]
  simpa [S, Matrix.mulVec_neg] using h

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
    {δ : E} (hδ : δ ≠ 0) (hle : star δ • W.idealLattice n ≤ W.idealLattice n)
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
    hθ hne hδ hle hL

/-- **Jet series of the rational translates of a resolution product.** For a resolution product
`F`, the jet series at scale `c` of the translate of `F` by the finite image of a rational vector
`γ` is the product of the Taylor series at `0` of the translated factors, each substituted into the
corresponding row of `c • W.frameMatrix n b w`. -/
theorem IsResolutionProduct.jetSeries_translate [DecidableEq (InfinitePlace E)]
    {L : PeriodPair} {b : ℂ} {w : I → E}
    {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F) (γ : n → E)
    (c : ℂ) :
    W.jetSeries θ c (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F) =
      ∏ i : I × n, (taylorSeries ((m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
          (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i)) 0).subst
        (∑ p, (c * W.frameMatrix n b w i p) • MvPowerSeries.X p) := by
  have hmem : W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F ∈ W.finitePart 1 := by
    have h := W.finHeisenbergOp_mem_finitePart 1 (W.finImage γ) hF.mem_finitePart
    rw [finHeisenbergOp_apply] at h
    simpa [Circle.coe_ne_zero] using (W.finitePart 1).smul_mem
      ((W.semichar (W.finImage γ) : ℂ)⁻¹) h
  refine W.jetSeries_eq_prod_of_entireTheta_smul θ
    (W.projReal_eq_self_of_mem_finitePart 1 hmem)
    (fun i ↦ (AppellHumbertData.differentiable_twistedTranslate _
      (hF.differentiable i)).analyticAt 0) fun z ↦ ?_
  rw [hF.entireTheta_translate]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
  simp [Matrix.mulVec, dotProduct, mul_assoc, mul_left_comm]

end ResolutionProduct

end TauCeti.WeilData
