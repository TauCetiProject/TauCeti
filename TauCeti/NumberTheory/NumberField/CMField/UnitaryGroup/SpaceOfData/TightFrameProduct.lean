/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Analysis.Complex.AppellHumbert.FrameProduct
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.IsogenyPullback
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox

/-!
# Products of CM theta sections along a tight frame

Let `E` be a CM field with CM type `Φ` and Weil data `W`, and let `w : I → E` be a tight frame of
length `M` with multiplicities `m : I → ℕ` for the CM type embeddings `Φ`. In the real coordinates
`ℂ^{Φ × n}` of `W`, the frame at complex scale `b` defines the Kronecker-product matrix
`TauCeti.WeilData.frameMatrix` whose `(j, k)`-row is the linear functional
`z ↦ b * ∑ τ, κ_τ * conj (Φ_τ (w j)) * z (τ, k)`, where `κ_τ = W.realScale τ`.

On the real image `W.realImage γ` of a rational vector `γ : n → E`, the real scales cancel and
each row evaluates to the Hermitian trace pairing `b * ∑ τ, Φ_τ (γ k) * conj (Φ_τ (w j))`
(`TauCeti.WeilData.frameMatrix_mulVec_realImage`). When `w` is a tight frame of length `M` and the
area `A > 0` satisfies `A = ‖b‖² * M / (2 * τ W.j)` at every infinite place `τ`, the matrix `A_w`
satisfies `(π / A) • (A_wᴴ * diagonal m * A_w) = 1`
(`TauCeti.WeilData.smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one`). Consequently, pulling
back sections (in particular monomial sections) of a CM lattice `(L, t, a₁)` of area `A` along the
rows of `W.frameMatrix` produces a theta function for any Appell–Humbert datum with the standard
Fock form and canonical semicharacter for `conj (cmOmega d)`
(`TauCeti.WeilData.prod_frameMatrix_mem_thetaSpace`,
`TauCeti.WeilData.prod_monomialSection_frameMatrix_mem_thetaSpace`).

We also package the resolution-product relation (`TauCeti.WeilData.IsResolutionProduct`) for a
vector `F ∈ W.finitePart 1` whose rational translates have entire theta functions equal to
products of twisted translates of entire functions along `W.frameMatrix`, and prove that its
rational theta values are products of the translated values at `0`
(`TauCeti.WeilData.IsResolutionProduct.theta_translate`), that uniform factor-norm bounds at
rational translates imply norm bounds at all finite adelic vectors
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one`), and that for monomial
sections of a normalised pointed lattice, all finite adelic values of `F` are integral at every
ultrametric place where `‖ι a₁ ^ 4 - 64‖ = 1`
(`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`).

## Provenance

Adapted from `New.Parameters.resolutionLinearForm`, `New.Parameters.resolutionLinearForm_realImage`,
`New.Parameters.IsResolutionProduct`, `New.Parameters.IsResolutionProduct.theta_translate`,
`New.Parameters.IsResolutionProduct.norm_iota_apply_le_one`,
`New.Parameters.sum_pullForm_resolutionLinearForm_apply`, and the pullback step of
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
open scoped Real ComplexConjugate NumberField.AdeleRing Kronecker

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### The frame matrix in real coordinates -/

section FrameMatrix

variable (n : Type*) [DecidableEq n] {I : Type*}

/-- The matrix of linear forms in real coordinates `ℂ^{Φ × n}` attached to a frame `w : I → E` at
complex scale `b`, formed as the Kronecker product of the single-coordinate frame matrix
`(j, τ) ↦ b * W.realScale τ * conj (Φ.embedding τ (w j))` with the identity matrix on `n`. -/
def frameMatrix (b : ℂ) (w : I → E) : Matrix (I × n) (InfinitePlace E × n) ℂ :=
  (Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))) ⊗ₖ (1 : Matrix n n ℂ)

variable {n}

/-- Entrywise formula for `TauCeti.WeilData.frameMatrix`. -/
@[simp]
theorem frameMatrix_apply (b : ℂ) (w : I → E) (i : I × n) (p : InfinitePlace E × n) :
    W.frameMatrix n b w i p =
      if i.2 = p.2 then b * (W.realScale p.1 : ℂ) * conj (Φ.embedding p.1 (w i.1)) else 0 := by
  simp [frameMatrix, Matrix.one_apply]

/-- Action of `TauCeti.WeilData.frameMatrix` on a vector `z ∈ ℂ^{Φ × n}`. -/
theorem frameMatrix_mulVec_apply [Fintype n] (b : ℂ) (w : I → E)
    (z : InfinitePlace E × n → ℂ) (j : I) (k : n) :
    (W.frameMatrix n b w *ᵥ z) (j, k) =
      b * ∑ τ : InfinitePlace E,
        (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j)) * z (τ, k) := by
  simp only [mulVec, dotProduct, frameMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]

/-- On the real image `W.realImage γ` of a rational vector `γ : n → E`, the real scales cancel and
row `(j, k)` evaluates to `b * ∑ τ, Φ_τ (γ k) * conj (Φ_τ (w j))`. -/
theorem frameMatrix_mulVec_realImage [Fintype n] (b : ℂ) (w : I → E) (γ : n → E) (j : I) (k : n) :
    (W.frameMatrix n b w *ᵥ W.realImage γ) (j, k) =
      b * ∑ τ : InfinitePlace E, Φ.embedding τ (γ k) * conj (Φ.embedding τ (w j)) := by
  rw [frameMatrix_mulVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [W.realImage_apply]
  have hκ : (W.realScale τ : ℂ) ≠ 0 := W.ofReal_realScale_ne_zero τ
  field_simp [hκ]

/-- **Tight-frame isometry in real coordinates.** If `w : I → E` is a tight frame of length `M`
with multiplicities `m` for the CM type `Φ` and `A > 0` satisfies `A = ‖b‖² * M / (2 * τ W.j)`
at every infinite place `τ`, then `(π / A) • (A_wᴴ * diagonal m * A_w) = 1`. -/
theorem smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I] [DecidableEq I]
    {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℕ} {A : ℝ} (hA : 0 < A)
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E, A = ‖b‖ ^ 2 * (M : ℝ) / (2 * τ W.j)) :
    ((π / A : ℝ) : ℂ) •
        ((W.frameMatrix n b w)ᴴ * Matrix.diagonal (fun i : I × n ↦ (m i.1 : ℂ)) *
          W.frameMatrix n b w) = 1 := by
  let B : Matrix I (InfinitePlace E) ℂ :=
    Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))
  have hdiag : Matrix.diagonal (fun i : I × n ↦ (m i.1 : ℂ)) =
      Matrix.diagonal (fun j : I ↦ (m j : ℂ)) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1; ext ⟨j, k⟩; simp
  have hB : ((π / A : ℝ) : ℂ) • (Bᴴ * Matrix.diagonal (fun j : I ↦ (m j : ℂ)) * B) = 1 := by
    ext τ₁ τ₂
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, B, Matrix.of_apply]
    have hsum :
        ∑ j : I, (star (b * (W.realScale τ₁ : ℂ) * conj (Φ.embedding τ₁ (w j))) * (m j : ℂ)) *
            (b * (W.realScale τ₂ : ℂ) * conj (Φ.embedding τ₂ (w j))) =
          ((‖b‖ ^ 2 : ℝ) : ℂ) * (W.realScale τ₁ : ℂ) * (W.realScale τ₂ : ℂ) *
            ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.star_def, map_mul, conj_ofReal, conj_conj]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [hsum, hw]
    by_cases hτ : τ₁ = τ₂
    · subst hτ
      simp only [↓reduceIte]
      have hscale : (W.realScale τ₁ : ℂ) * (W.realScale τ₁ : ℂ) =
          ((2 * π * τ₁ W.j : ℝ) : ℂ)⁻¹ := by
        rw [← sq, ← Complex.ofReal_pow, W.realScale_sq, Complex.ofReal_inv]
      have hpos : (0 : ℝ) < τ₁ W.j := W.apply_j_pos τ₁
      rw [mul_assoc ((‖b‖ ^ 2 : ℝ) : ℂ) (W.realScale τ₁ : ℂ), hscale, harea τ₁]
      have hden : (‖b‖ ^ 2 * (M : ℝ) : ℝ) ≠ 0 := by
        intro h0; have := harea τ₁; rw [h0, zero_div] at this; linarith
      have hdenC : ((‖b‖ : ℂ) ^ 2 * (M : ℂ)) ≠ 0 := by exact_mod_cast hden
      have hb : (‖b‖ : ℂ) ≠ 0 := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul hdenC)
      have hM : (M : ℂ) ≠ 0 := right_ne_zero_of_mul hdenC
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hj : (τ₁ W.j : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hb, hM, hπ, hj]
    · simp [hτ]
  rw [frameMatrix, hdiag, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
    ← Matrix.smul_kronecker, hB, Matrix.one_kronecker_one]

/-- **Pullback of CM theta sections along a tight frame.** Pulling back degree-`m i.1` sections of
a CM lattice `(L, t)` with `d ≡ 7 mod 8` along the rows of `W.frameMatrix n b w` produces a theta
function for any Appell–Humbert datum `D` on a subgroup `Λ ⊂ ℂ^{Φ × n}` with the standard Fock
form `u* z` and canonical semicharacter for `conj (cmOmega d)`. -/
theorem prod_frameMatrix_mem_thetaSpace [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I]
    {L : PeriodPair} {d : ℕ} {t : ℂ} (hcm : L.IsCMPoint d t) (hd : d % 8 = 7)
    {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℕ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * (M : ℝ) / (2 * τ W.j))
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
`TauCeti.WeilData.prod_frameMatrix_mem_thetaSpace` to monomial sections of a normalised pointed CM
lattice `(L, t, a₁)`. -/
theorem prod_monomialSection_frameMatrix_mem_thetaSpace [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I]
    {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} (h : L.IsNormalizedPointed t a₁) (hcm : L.IsCMPoint d t)
    (hd : d % 8 = 7) {b : ℂ} {w : I → E} {m : I → ℕ} {M : ℕ}
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E,
      ZLattice.covolume L.lattice = ‖b‖ ^ 2 * (M : ℝ) / (2 * τ W.j))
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
    (fun i ↦ hx i ▸ h.monomialSection_mem_thetaSpace (x i).1 (x i).2.1 (x i).2.2) D hD hL hχ

end FrameMatrix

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
resolution product of monomial sections of a normalised pointed lattice `(L, t, a₁)` along a frame
`w` whose rows carry every rational real image into torsion points of `L.lattice`, then for every
ultrametric normed field `K` and ring homomorphism `ι : ℂ →+* K` with `‖ι a₁ ^ 4 - 64‖ = 1`, the
value `θ (ϱ(finVec y) F)` is integral (`‖ι (θ (ϱ(finVec y) F))‖ ≤ 1`) for every `y ∈ 𝔸_f^n`. -/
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
