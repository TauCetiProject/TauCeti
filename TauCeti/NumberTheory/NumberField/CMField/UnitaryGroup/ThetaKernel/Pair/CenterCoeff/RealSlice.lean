/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.CenterCoeff
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Terms.Parabolic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase

/-!
# Central coefficients and the real slices of a datum

Let `D` be a base-adapted splitting of a framed hermitian space `V` over `V₀` along `p`, and `T` a
second framed hermitian space, of signs `s′`. The Fourier coefficient at `j β` along the centre of
the unipotent radical of `D`, of a theta integral of the pair `(V, T)`, is the sum of the integrals
of the terms at the rational matrices `ξ` with Gram matrix `ξ* J_T ξ = β`. On the parabolic
subgroup of `D`, the term at `ξ` of a datum `v ⊗ f` depends on the Fock vector `v` only through its
value in the real mixed model at the real coordinates of `h⁻¹ x_T⁻¹ ξ m`, a matrix whose Gram matrix
for the signs `s′` is congruent to `β` at every infinite place.

So the coefficient vanishes if no real matrix with a Gram matrix congruent to `β` supports `v`. We
state this for vectors `v` supported on matrices whose Gram matrices are `C* diag(t) C` at every
infinite place, for given signs `t`, and for `β` which are not of this form at some place.

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.homSlice_realIntegrated_eq_zero`: a matrix slice of
  `v ⊗ f` vanishes if the value of `v` at its real coordinates does.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.centerCoeff_integral_eq_zero_of_slice`: the central
  coefficient at `j β` vanishes on the parabolic subgroup if `β` is not represented by the signs
  `t` and `v` is supported on matrices with Gram matrices represented by `t`.

## Attribution

Ported from `New.Exchange.centreCoeff_thetaIntegral_localDatum_eq_zero`, with
`New.Exchange.SlicesVanishOutside`, in
`src/New/Determinant/Exchange/LargeTriple.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the finite part of the datum is standard
in the adapted frame; here it is arbitrary, and the terms are assumed to be integrable.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
  {T : FramedHermitianSpace E s'} {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}

/-- **A matrix slice vanishes with the real slice.** Let `D` be base-adapted with nonzero slice at
`0`. If the value of the Fock vector `v` in the real mixed model of the induced splitting vanishes
at the real coordinates of the adelic matrix `X`, then `(v ⊗ f)[X] = 0` for every datum `f`. -/
theorem IsBaseAdapted.homSlice_realIntegrated_eq_zero (hD : IsBaseAdapted V V₀ D)
    (hT : (D.homSource T).IsMixedLaw W ((D.homSource T).slice W μ θ θ₀))
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
    {X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : ((isAdapted_homSource D T hD).mixedModel W h₄ h₇ hT hT0).slice
      (W.realCoord.symm (adelicUncurry E n' p X).1) v = 0)
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.realIntegrated (pairSigns s' s) v f) = 0 := by
  have h := (isAdapted_homSource D T hD).apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0
    (adelicUncurry E n' p X) v f
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    ← homSlice_eq_slice_adelicMulVec] at h
  rw [h, hv, map_zero, _root_.zero_apply]

omit [DecidableEq (InfinitePlace E)] in
/-- Read in `ℂ` at the infinite place `w`, the Gram matrix `ξ* J_T ξ` of a rational matrix `ξ` is
congruent to that of `κ_w x_w`, for the real coordinates `x` of `h⁻¹ x_T⁻¹ ξ m` and the scale `κ_w`:
`h` is unitary and `x_T` is a frame. -/
private theorem conjTranspose_map_mul_gram_mul_map (ξ : Matrix n' p E)
    (h : adelicUnitaryGroup E s') (m : GL p (InfiniteAdeleRing E)) (w : InfinitePlace E)
    {x : InfinitePlace E × (n' × p) → ℂ}
    (hx : W.realCoord x = vec
      ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
          (m : Matrix p p _))ᵀ) :
    ((m : Matrix p p (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w))ᴴ *
        (ξᴴ * T.gram * ξ).map (Φ.embedding w) *
          (m : Matrix p p (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w) =
      ((W.realScale w : ℂ) • of fun i c ↦ x (w, (i, c)))ᴴ *
        diagonal (fun i ↦ ((s' i : ℤ) : ℂ)) *
          ((W.realScale w : ℂ) • of fun i c ↦ x (w, (i, c))) := by
  set r := Φ.infiniteAdeleToComplex w
  have hr (u) : r (star u) = star (r u) := Φ.infiniteAdeleToComplex_star w u
  set Y := (↑T.frame.1⁻¹ : Matrix n' n' (InfiniteAdeleRing E)) * ξ.map (algebraMap E _)
  set k := (↑(h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ :
    Matrix n' n' (InfiniteAdeleRing E))
  set ε : Matrix n' n' (InfiniteAdeleRing E) := diagonal fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)
    with hε
  -- Read in `ℂ` at `w`, the matrix `h⁻¹ Y m` is `κ_w` times the matrix of `x`.
  have hZ : (k * Y * (m : Matrix p p (InfiniteAdeleRing E))).map r =
      (W.realScale w : ℂ) • of fun i c ↦ x (w, (i, c)) := by
    ext i c
    have hic : (k * Y * (m : Matrix p p (InfiniteAdeleRing E))) i c = W.realCoord x (i, c) :=
      (congrFun hx (i, c)).symm
    simp only [Matrix.map_apply, hic, Matrix.smul_apply, of_apply, smul_eq_mul, r,
      CMType.infiniteAdeleToComplex_apply, completionEmbedding_realCoord_apply]
  -- The Gram matrix of `Y` is the image of `ξ* J_T ξ`, and `h` is unitary.
  have hG : Yᴴ * ε * Y = (ξᴴ * T.gram * ξ).map (algebraMap E _) := by
    have hG := congrArg (Matrix.prodEquiv _ _ _ _) (T.pairing_rationalFrameCoords ξ ξ)
    rw [Equiv.apply_symm_apply, prodEquiv_map_algebraMap] at hG
    simpa only [rationalFrameCoords_fst, ← coe_units_inv] using congrArg Prod.fst hG
  have hk : kᴴ * ε * k = ε := by
    have hk := mem_unitaryGroupOf_iff.1 (inv_mem (adelicUnitaryGroup.infinitePart E s' h).property)
    rwa [adelicUnitaryGroup.coe_infinitePart, star_eq_conjTranspose] at hk
  have hβ : (ξᴴ * T.gram * ξ).map (Φ.embedding w) =
      ((ξᴴ * T.gram * ξ).map (algebraMap E (InfiniteAdeleRing E))).map r := by
    ext i j
    simp only [Matrix.map_apply, r, Φ.infiniteAdeleToComplex_algebraMap]
  have hε' : (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) = ε.map r := by
    rw [hε, diagonal_map (map_zero r)]
    simp only [map_intCast]
  trans ((k * Y * (m : Matrix p p (InfiniteAdeleRing E))).map r)ᴴ * ε.map r *
    (k * Y * (m : Matrix p p (InfiniteAdeleRing E))).map r
  · rw [hβ, conjTranspose_map_mul_mul hr, conjTranspose_map_mul_mul hr, ← hG]
    congr 1
    nth_rw 1 [← hk]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  · rw [hZ, hε']

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure ν₀]
  [ν₀.IsAddRightInvariant] (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]

include hθ hθ₀ in
/-- **Central coefficients at matrices that the real slices do not represent.** Let `D` be
base-adapted with nonzero slice at `0`, and let `t` be signs on a finite set `q`. Suppose that every
real matrix `x` at which the value `v[x]` of the Fock vector `v` in the real mixed model does not
vanish has, at every infinite place, a Gram matrix of the form `C* diag(t) C` for the signs `s′`,
and that `β ∈ M_p(E)` is not of this form at some infinite place. If `v ⊗ f` has integrable terms at
`n(c, z) m(m, g₀)` against `y`, then the Fourier coefficient at `j β` along the centre of the
theta lift `k ↦ ∫ θ(ω_{a,b}(k, h) (v ⊗ f)) y(h) dν(h)` vanishes at `n(c, z) m(m, g₀)`. Here `θ` is
invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for
a right-invariant probability measure on its core quotient, and `μ` is a right-invariant probability
measure. -/
theorem IsBaseAdapted.centerCoeff_integral_eq_zero_of_slice (hD : IsBaseAdapted V V₀ D)
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
    {ν : Measure (adelicUnitaryGroup E s')} {f : W.spaceOfData (pairSigns s' s)}
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    {c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    {z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    {m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} {g₀ : adelicUnitaryGroup E s₀}
    {y : adelicUnitaryGroup E s' → ℂ}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν (W.realIntegrated (pairSigns s' s) v f)
      (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c z * D.adelicLevi (m, g₀)) y)
    (hy : AEStronglyMeasurable y ν) {q : Type*} [Fintype q] [DecidableEq q] {t : q → ℤˣ}
    (hv : ∀ x : InfinitePlace E × (n' × p) → ℂ,
      ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
        ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice x v ≠ 0 →
      ∀ w, ∃ C : Matrix q p ℂ, (of fun i c ↦ x (w, (i, c)))ᴴ *
          diagonal (fun i ↦ ((s' i : ℤ) : ℂ)) * (of fun i c ↦ x (w, (i, c))) =
        Cᴴ * diagonal (fun i ↦ ((t i : ℤ) : ℂ)) * C)
    {β : Matrix p p E} {w : InfinitePlace E}
    (hβ : ∀ C : Matrix q p ℂ,
      β.map (Φ.embedding w) ≠ Cᴴ * diagonal (fun i ↦ ((t i : ℤ) : ℂ)) * C) :
    D.centerCoeff (W.j • β) (fun k ↦ ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (k, h)
        (W.realIntegrated (pairSigns s' s) v f)) * y h ∂ν)
      (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c z * D.adelicLevi (m, g₀)) =
        0 := by
  -- The coefficient is a sum over the `ξ` with Gram matrix `β`, and each term vanishes.
  rw [D.centerCoeff_integral_eq_tsum T W μ a b h₄ h₇ hθ hθ₀ hf hy β, ← tsum_zero]
  refine tsum_congr fun ⟨ξ, hξ⟩ ↦ ?_
  rw [← integral_zero]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  -- The term at `ξ` is a multiple of a value of the matrix slice at `h⁻¹ x_T⁻¹ ξ m`.
  have h_term := D.thetaTerm_adelicUnipotent_mul_adelicLevi T W μ
    (a / normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ hθ hθ₀ c z m g₀
    (W.realIntegrated (pairSigns s' s) v f) ξ h
  rw [div_mul_cancel, hD.homSlice_realIntegrated_eq_zero W μ h₄ h₇
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0 (by_contra fun hx ↦ ?_)] at h_term
  · simp only [h_term, map_zero, mul_zero, zero_mul]
  · -- If `v` did not vanish at the real coordinates of `h⁻¹ x_T⁻¹ ξ m`, then `β` would be
    -- represented by `t`, being congruent to their Gram matrix.
    obtain ⟨C, hC⟩ := hv _ hx w
    simp only [adelicUncurry_apply] at hC
    have h_gram := conjTranspose_map_mul_gram_mul_map (T := T) W ξ h m.1 w
      (W.realCoord.apply_symm_apply _)
    -- Hence `M* β M = (κ_w C)* diag(t) (κ_w C)` for the invertible matrix `M` of `m` at `w`.
    simp only [show ξᴴ * T.gram * ξ = β from hξ, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, hC] at h_gram
    exact hβ _ (conjTranspose_mul_inv_mul_mul_mul_inv (M := (W.realScale w : ℂ) • C)
      ((Matrix.isUnit_iff_isUnit_det _).1
        (m.1.isUnit.map (Φ.infiniteAdeleToComplex w).mapMatrix)) (h_gram.trans (by
          simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]))).symm

end IsotropicSplitting

end TauCeti
