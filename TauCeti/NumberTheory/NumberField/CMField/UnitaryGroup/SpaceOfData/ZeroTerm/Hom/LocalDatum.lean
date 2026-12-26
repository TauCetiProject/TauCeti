/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom

/-!
# Matrix slices of real-integrated and local data

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `V` over `V₀` along `p`,
and `T` a second framed hermitian space. This file computes the matrix slices
`TauCeti.IsotropicSplitting.homSlice` of the data `v ⊗ f` of `Hom(V, T)`, for a Fock vector `v`, in
terms of the values `v[x]` of `v` in the real mixed model of the induced splitting. The slice at an
adelic matrix `X` depends on `v` only through `v[x]` for the real coordinates `x` of `X`. If `f` is
`(Ψ ∘ π)·vac` with `Ψ` standard in the adapted frame of `D`, the slice is a multiple of the local
datum of `v[x]` and of a slice of `Ψ`, or zero if the finite part of `X` is not integral.

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.homSlice_realIntegrated`: the matrix slice at `X` of
  `v ⊗ f` is `v[x] ⊗ f[(0, y)]`, for the real coordinates `x` and the finite part `y` of `X`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.homSlice_realIntegrated_eq_zero`: a matrix slice of
  `v ⊗ f` vanishes if the value of `v` at its real coordinates does.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.homSlice_localDatum`: the matrix slices of a local
  datum standard in the adapted frame.

## Attribution

These are the steps on matrix slices in the proofs of
`New.Exchange.thetaTerm_localDatum_of_eq_stdDatum` and
`New.Exchange.centreCoeff_thetaIntegral_localDatum_eq_zero` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ n' p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {T : FramedHermitianSpace E s'} {Φ : CMType E}
  (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Matrix slices of a real insertion.** Let `D` be base-adapted with nonzero slice at `0`. Then
the matrix slice at an adelic matrix `X` of `v ⊗ f` is `v[x] ⊗ f[(0, y)]`, where `v[x]` is the value
of the Fock vector `v` at the real coordinates `x` of `X` in the real mixed model of the induced
splitting, and `f[(0, y)]` is the matrix slice at the finite part `y` of `X` of the real projection
of `f`. -/
theorem IsBaseAdapted.homSlice_realIntegrated (hD : IsBaseAdapted V V₀ D)
    (hT : (D.homSource T).IsMixedLaw W ((D.homSource T).slice W μ θ θ₀))
    (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.realIntegrated (pairSigns s' s) v f) =
      W.realIntegrated _ (((isAdapted_homSource D T hD).mixedModel W h₄ h₇ hT hT0).slice
          (W.realCoord.symm (adelicUncurry E n' p X).1) v)
        (D.homSlice T W μ θ θ₀ (0, X.2) (W.projReal _ f)) := by
  have h := (isAdapted_homSource D T hD).apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0
    (adelicUncurry E n' p X) v f
  have hX : adelicUncurry E n' p (0, X.2) = (0, (adelicUncurry E n' p X).2) := by
    rw [adelicUncurry_apply, adelicUncurry_apply, transpose_zero, vec_zero]
  simp only [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h
  rwa [← hX, ← homSlice_eq_slice_adelicMulVec, ← homSlice_eq_slice_adelicMulVec] at h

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
  rw [hD.homSlice_realIntegrated W μ h₄ h₇ hT hT0, hv, map_zero, _root_.zero_apply]

variable {F : Type*} [Ring F] [TopologicalSpace F]
  {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} (hD : IsBaseAdapted V V₀ D)
  (hT : (D.homSource T).IsMixedLaw W ((D.homSource T).slice W μ θ θ₀))
  (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (hπ : ReadsAt O A π)
  {κ : ℂ} (hκ : (D.homSource T).slice W μ θ θ₀ 0 (W.dataVacuum (pairSigns s' s)) =
    κ • W.dataVacuum _)
  (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
  (Ψ₀ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ)
  (G : Matrix n' (p ⊕ n₀) F → ℂ)

include hκ in
open scoped Classical in
/-- **The matrix slices of a local datum standard in the adapted frame.** Let `D` be base-adapted
and let the slice of the induced splitting at `0` be nonzero and map the vacuum to `κ` times the
vacuum. Let `π` read the components at `A`, disjoint from its conjugate, let `x` be the real and `y`
the finite coordinates of the adelic matrix `X`, and suppose that `Ψ` agrees with the standard datum
of `G` for the adapted frame on the matrices `M` with `M K = π(y)`, and that `Ψ₀(w) = G(π(y) | w)`
for integral `w` and `Ψ₀(w) = 0` for other `w`. Then `(v ⊗ (Ψ ∘ π)·vac)[X]` is
`κ v[x] ⊗ (Ψ₀ ∘ π)·vac` if `y` is integral, and `0` otherwise, where `v[x]` is the value of `v` at
`x` in the real mixed model of the induced splitting. -/
theorem IsBaseAdapted.homSlice_localDatum
    {X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    {x : InfinitePlace E × (n' × p) → ℂ} {y : n' × p → 𝔸ᶠ[E]}
    (hX : adelicUncurry E n' p X = W.coordEquiv (x, y))
    (h_std : ∀ M : Matrix n' n F, M * (adaptedFrame hD hπ).K = of (fun i c ↦ π (y (i, c))) →
      Ψ.val (fun q ↦ M q.1 q.2) = (adaptedFrame hD hπ).stdDatum G M)
    (hΨ₀ : ∀ w, Ψ₀.val w = if ∀ q, w q ∈ O then
      G (fromCols (of fun i c ↦ π (y (i, c))) (of fun i d ↦ w (i, d))) else 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    D.homSlice T W μ θ θ₀ X (W.localDatum _ hc hπ Ψ v) =
      (if ∀ q, y q ∈ integralAdeles (𝓞 E) E then κ else 0) •
        W.localDatum _ hc hπ Ψ₀ (((isAdapted_homSource D T hD).mixedModel W h₄ h₇
          hT hT0).slice x v) := by
  rw [homSlice_eq_slice_adelicMulVec, hX]
  exact hD.apply_localDatum_homSource W h₄ h₇ hT hT0 hc hπ hκ Ψ Ψ₀ G x y h_std hΨ₀ v

end IsotropicSplitting

end TauCeti
