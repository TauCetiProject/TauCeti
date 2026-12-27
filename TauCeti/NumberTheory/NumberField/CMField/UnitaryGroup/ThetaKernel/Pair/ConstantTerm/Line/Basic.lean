/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Line
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Mean

/-!
# The constant term of the theta kernel on the frames of a splitting

Let `A` split a framed hermitian space `S′` over `S` along `p` and `X` split `T′` over `T` along
`q`. The terms `CT_ξ(f)` of the constant term along `A` of the theta kernel of the pair `(S′, T′)`
are indexed by the rational matrices `ξ` with `|p|` columns in `T′`
(`TauCeti.IsotropicSplitting.radicalThetaTerm`). Under the hypotheses of
`TauCeti.IsotropicSplitting.hasSum_radicalThetaTerm`, among them that `μ` and `ν₁` are probability
measures, the constant term is their sum. The identity below is for a single term, and holds
without normalizing `μ` and `ν₁`. When the columns of `ξ` span the isotropic subspace
spanned by the frame `k_X` of `X`, so that `ξ = k_X c` for a rational `q × p` matrix `c` with a
right inverse, `CT_ξ(f)` is the theta value `θ₀(λ₊(c) f)` of the term along the line
(`TauCeti.IsotropicSplitting.lineTerm`). For `p = q = Unit` the matrix `c` is a nonzero scalar, and
these are the terms of the nonzero vectors on the isotropic line of `X`.

## Main results

* `TauCeti.IsotropicSplitting.radicalThetaTerm_k_mul`: `CT_{k_X c}(f) = θ₀(λ₊(c) f)` for a rational
  `q × p` matrix `c` with a right inverse.

## Attribution

Ported from `New.Exchange.constTermAt_smul_k` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There each space has one line and `c` is a nonzero scalar;
here the frames have any rank.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram q) {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  [μ.IsAddRightInvariant] [μ'.IsAddRightInvariant] {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ}
  {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsFiniteMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  [IsProbabilityMeasure μ']
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)

variable (a b : normOneAutomorphicCharacters E)

include hθ hθ₁ hθ₀ in
/-- **The terms of the constant term on the frames of a splitting.** For a rational `q × p` matrix
`c` with a right inverse, the term of `ξ = k_X c` in the constant term along `A` of the theta kernel
is the theta value of the term along the line: `CT_{k_X c}(f) = θ₀(λ₊(c) f)`. Here `θ` is invariant
under the rational vectors of `Hom(S′, T′)`, `θ₁` and `θ₀` are theta functionals of `Hom(S, T′)` and
`Hom(S, T)` for a finite right-invariant measure and a right-invariant probability measure, `μ` is
right-invariant, `μ′` is a right-invariant probability measure and `E` contains primitive fourth and
seventh roots of unity. -/
theorem radicalThetaTerm_k_mul {c : Matrix q p E} {d : Matrix p q E} (hcd : c * d = 1)
    (f : W.spaceOfData (pairSigns t' s')) :
    A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ (X.k * c) f =
      θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀ (c.map (algebraMap E _), c.map (algebraMap E _)) f) := by
  set F := A.homSlice T' W μ θ θ₁ (X.infiniteSplitting.k * c.map (algebraMap E _),
    X.finiteSplitting.k * c.map (algebraMap E _)) f with hF
  -- The theta value of the translate of the slice along the frame `k` of `X`.
  let Ψ (u : (q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) : ℂ :=
    θ₁ (W.dataHeisenbergRep (pairSigns t' s) ((X.homTarget S).kVec u) F)
  have h_iso : (X.k * c)ᴴ * T'.gram * (X.k * c) = 0 := by
    calc (X.k * c)ᴴ * T'.gram * (X.k * c)
      _ = cᴴ * (X.kᴴ * T'.gram * X.k) * c := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [X.gram_kk, Matrix.mul_zero, Matrix.zero_mul]
  have h_term (u : Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E]) :
      A.thetaTerm T' W μ θ θ₁ a b h₄ h₇ f
        (A.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          (((S.frame.1⁻¹ : GL n _) : Matrix n n _) * u.1,
            ((S.frame.2⁻¹ : GL n _) : Matrix n n _) * u.2) 0) (X.k * c) 1 = Ψ (adelicUncurry E q n
          (c.map (algebraMap E _) * u.1ᴴ, c.map (algebraMap E _) * u.2ᴴ)) := by
    have hk₁ : ((T'.frame.1⁻¹ : GL m' _) : Matrix m' m' _) * (X.k * c).map (algebraMap E _) =
        X.infiniteSplitting.k * c.map (algebraMap E _) := by
      rw [infiniteSplitting_k, coe_units_inv, Matrix.map_mul, Matrix.mul_assoc]
    have hk₂ : ((T'.frame.2⁻¹ : GL m' _) : Matrix m' m' _) * (X.k * c).map (algebraMap E _) =
        X.finiteSplitting.k * c.map (algebraMap E _) := by
      rw [finiteSplitting_k, coe_units_inv, Matrix.map_mul, Matrix.mul_assoc]
    rw [A.thetaTerm_adelicUnipotent_zero T' W μ a b h₄ h₇ hθ hθ₁, hk₁, hk₂, ← hF]
    simp only [Ψ, homTarget_kVec, conjTranspose_mul,
      Matrix.mul_assoc, ← S.star_inv_frame_fst_mul_diagonal, ← S.star_inv_frame_snd,
      star_eq_conjTranspose]
  rw [A.radicalThetaTerm_of_isotropic T' W μ θ θ₁ a b h₄ h₇ h_iso,
    lineTerm_eq_zeroTerm_comp_homSlice, ContinuousLinearMap.comp_apply,
    (X.homTarget S).apply_zeroTerm_eq_quotientMean W μ' hθ₁.isLatticeInvariant h₄ h₇ hθ₀]
  simp only [h_term]
  refine quotientMean_adelicUncurry_map_mul_conjTranspose hcd (G := Ψ) (fun u v hv ↦ ?_) ?_
  · exact (W.dataHeisenbergRep _).apply_map_add_of_mem
      ((X.homTarget S).adelicHeisenbergDatum_kVec_kVec _ _)
      ((X.homTarget S).apply_dataHeisenbergRep_kVec_of_mem W hθ₁.isLatticeInvariant) F u hv
  · exact θ₁.continuous.comp ((W.dataHeisenbergRep _).continuous_apply_apply
      (map_continuous (X.homTarget S).kVec) continuous_const)

end IsotropicSplitting

end TauCeti
