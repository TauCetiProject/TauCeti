/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Analysis.Complex.AppellHumbert.FrameProduct
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.IsogenyPullback
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.FrameMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox

/-!
# Products of CM theta sections along a tight frame

Let `E` be a CM field with CM type `Φ` and Weil data `W`, and let `w : I → E` be a tight frame of
real frame bound `M` with multiplicities `m : I → ℕ` for `Φ`. Using the real-coordinate frame
matrix `TauCeti.WeilData.frameMatrix` at scale `b` satisfying
`covolume L.lattice = ‖b‖² * M / (2 * τ W.j)` at every infinite place `τ`, pulling back degree-`m
i.1` theta sections (in particular monomial sections of weighted degree `m i.1`) of a CM point
`(L, t)` with discriminant `d ≡ 7 mod 8` along the rows of `W.frameMatrix n b w` produces a theta
function for any Appell–Humbert datum `D` on a subgroup `Λ ⊂ ℂ^{Φ × n}` whose rows carry `Λ` into
`L.lattice` and which has the standard Fock form and canonical semicharacter for `conj (cmOmega d)`
(`TauCeti.WeilData.prod_frameMatrix_mem_thetaSpace`,
`TauCeti.WeilData.prod_monomialSection_frameMatrix_mem_thetaSpace`).

We also package the resolution-product relation (`TauCeti.WeilData.IsResolutionProduct`) for a
vector `F ∈ W.finitePart 1` whose rational translates have entire theta functions equal to
products of twisted translates of entire functions along `W.frameMatrix`, and prove that its
rational theta values are products of the translated values at `0`
(`TauCeti.WeilData.IsResolutionProduct.theta_translate`), that uniform factor-norm bounds at
rational translates imply norm bounds at all finite adelic vectors
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one`), and that for monomial
sections of weighted degree `m i.1` of a normalised pointed lattice `(L, t, a₁)` along a frame
whose rows map every rational real image into torsion points of `L.lattice`, all finite adelic
values of `F` are integral at every ultrametric place where `‖ι a₁ ^ 4 - 64‖ = 1`
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`).

## Provenance

Adapted from `New.Parameters.IsResolutionProduct`,
`New.Parameters.IsResolutionProduct.theta_translate`,
`New.Parameters.IsResolutionProduct.norm_iota_apply_le_one`, and the pullback step of
`New.Parameters.exists_isResolutionProduct_of_isTightFrame` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `New.Parameters` and `ℂ_[p]` to arbitrary
`WeilData`, `PeriodPair`, and seminormed / ultrametric rings via
`TauCeti.AppellHumbertData.prod_mulVec_mem_thetaSpace_of_tightFrame`.

## References

* J. H. Conway, N. J. A. Sloane, *Low-dimensional lattices V*, Proc. Roy. Soc. London Ser. A 426
  (1989), 211–232.
* T. Finis, *Divisibility of anticyclotomic L-functions and theta functions with complex
  multiplication*, Ann. of Math. 163 (2006), 767–807.
-/

public section
noncomputable section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped Real ComplexConjugate NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Pullback of CM theta sections along a tight frame -/

section Pullback

variable {n : Type*} [DecidableEq n] {I : Type*}

/-- **Pullback of CM theta sections along a tight frame.** Let `(L, t)` be a CM point with
`d ≡ 7 mod 8` and let `w : I → E` be a tight frame of real frame bound `M` with multiplicities `m`
such that `covolume L.lattice = ‖b‖² * M / (2 * τ W.j)` at every infinite place `τ`. If every row
of `W.frameMatrix n b w` maps `Λ` into `L.lattice`, then pulling back degree-`m i.1` sections of
`(L, t)` along the rows of `W.frameMatrix n b w` produces a theta function for any Appell–Humbert
datum `D` on `Λ` with the standard Fock form `u* z` and canonical semicharacter for
`conj (cmOmega d)`. -/
theorem prod_frameMatrix_mem_thetaSpace [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I]
    {L : PeriodPair} {d : ℕ} {t : ℂ} (hcm : L.IsCMPoint d t) (hd : d % 8 = 7)
    {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j))
    {f : I × n → ℂ → ℂ}
    (hf : ∀ i, f i ∈ (m i.1 • (ZLattice.sigmaSignData L.lattice +
      AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    {Λ : Submodule ℤ (InfinitePlace E × n → ℂ)} (D : AppellHumbertData Λ)
    (hD : D.form = Fock.starDotProductForm (InfinitePlace E × n))
    (hL : ∀ i, ∀ l ∈ Λ, (W.frameMatrix n b w *ᵥ l) i ∈ L.lattice)
    (hχ : ∀ l : Λ,
      D.semichar l = Circle.exp (π * D.riemannForm l (conj (cmOmega d) • (l : _ → ℂ)))) :
    (fun z ↦ ∏ i : I × n, f i ((W.frameMatrix n b w *ᵥ z) i)) ∈ D.thetaSpace := by
  classical
  let Eθ := ZLattice.sigmaSignData L.lattice +
    AppellHumbertData.ofAddChar ((ZLattice.sigmaSignData L.lattice).riemannChar t)
  refine AppellHumbertData.prod_mulVec_mem_thetaSpace_of_tightFrame D Eθ (W.frameMatrix n b w)
    (fun i : I × n ↦ m i.1) ((π / ZLattice.covolume L.lattice : ℝ) : ℂ) (conj (cmOmega d))
    hf hL
    (W.smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one
      (ZLattice.covolume_pos L.lattice) hw harea)
    hD (fun u v ↦ by
      simp [Eθ, ZLattice.form_sigmaSignData_apply, div_eq_mul_inv, mul_assoc])
    hχ (fun l ↦ hcm.semichar_translatedTheta_eq_circleExp hd l)

/-- **Pullback of monomial sections along a tight frame.** Specialization of
`TauCeti.WeilData.prod_frameMatrix_mem_thetaSpace` to monomial sections of weighted degree `m i.1`
of a CM point `(L, t)` with `d ≡ 7 mod 8` (no normalization assumption on `a₁` is required). -/
theorem prod_monomialSection_frameMatrix_mem_thetaSpace [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I]
    {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} (hcm : L.IsCMPoint d t)
    (hd : d % 8 = 7) {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℝ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * M / (2 * τ W.j))
    (x : I × n → ℕ × ℕ × ℕ) (hx : ∀ i, (x i).1 + 2 * (x i).2.1 + 3 * (x i).2.2 = m i.1)
    {Λ : Submodule ℤ (InfinitePlace E × n → ℂ)} (D : AppellHumbertData Λ)
    (hD : D.form = Fock.starDotProductForm (InfinitePlace E × n))
    (hL : ∀ i, ∀ l ∈ Λ, (W.frameMatrix n b w *ᵥ l) i ∈ L.lattice)
    (hχ : ∀ l : Λ,
      D.semichar l = Circle.exp (π * D.riemannForm l (conj (cmOmega d) • (l : _ → ℂ)))) :
    (fun z ↦ ∏ i : I × n,
        L.monomialSection t a₁ (x i).1 (x i).2.1 (x i).2.2 ((W.frameMatrix n b w *ᵥ z) i)) ∈
      D.thetaSpace :=
  W.prod_frameMatrix_mem_thetaSpace hcm hd hw harea
    (fun i ↦ hx i ▸ L.monomialSection_mem_thetaSpace hcm.two_mul_mem a₁ (x i).1 (x i).2.1 (x i).2.2)
    D hD hL hχ

end Pullback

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

end ResolutionProduct

end TauCeti.WeilData
