/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum

/-!
# Slices of local data with standard column data

Let `D` be a base-adapted isotropic splitting of `V` over `V₀` along `p`, let `π : 𝔸_f → F` read a
set `A` of finite places disjoint from its conjugate (`TauCeti.ReadsAt O A π`), let `U` be a
framed hermitian space on `n′`, and let `I` be the block of the core embedding in the adapted frame
of `D` read through `π` (`TauCeti.IsotropicSplitting.adaptedFrame`). Let `χ` be a multiplicative
character of `O` and `r` an integral `n′ × n₀` matrix. The function `M ↦ χ⁻¹(det (r Iᵀ Mᵀ))` on
integral `n′ × n` matrices `M`, extended by zero, is the standard column datum of `r Iᵀ` read on
transposes (`Subring.standardColDatum`). It depends on `M` only through the block `M I`, so the
slices of a family with the mixed law of the induced splitting of `Hom(V, U)` carry its local
datum to the local datum of the standard column datum of `r`, read in the same way.

When the datum is read through `π ∘ conj`, the matrix `r Iᵀ` is `r I^∨` for the dual rows `I^∨` of
the adapted frame read through `π`
(`TauCeti.IsotropicSplitting.adaptedFrame_dualI_eq_transpose`).

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.apply_localDatum_homSource_standardColDatum`: the slice
  of the local datum of the standard column datum of `r Iᵀ`.

## References

Adapted from `New.Exchange.homSlice_localDatum_stdColDatum` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source
states it for the slices of the theta functional along a splitting off one hyperbolic plane, at the
ramified places of a split tame character; here `T` is any family with the mixed law of the induced
splitting along any `p`, and `π` reads any set of places disjoint from its conjugate.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
  {F : Type*} [CommRing F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

variable {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {U : FramedHermitianSpace E s'}
  {T : ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s₀)}

include h₄ h₇ in
open scoped Classical in
/-- **The slice of a local datum with a standard column datum.** Let `D` be base-adapted, `T` have
the mixed law of the induced splitting of `Hom(V, U)` over `Hom(V₀, U)`, `T_0 ≠ 0`, and
`T_0 vac = c vac₀`. Let `π` read `A`, with `A` disjoint from its conjugate, let `χ` be a
multiplicative character of `O`, `r` an integral `n′ × n₀` matrix and `P` the integral matrix `Iᵀ`
for the block `I` of the adapted frame. If `Ψ(M) = χ⁻¹(det (r P Mᵀ))` and `Ψ₀(w) = χ⁻¹(det (r wᵀ))`
on integral matrices, both `0` elsewhere, then `T_{(t⁻¹)* κ(a, z)}(v ⊗ (Ψ ∘ π)·vac)` is `c` times
the local datum `v[a] ⊗ (Ψ₀ ∘ π)·vac₀` if `z` is integral, and `0` otherwise; here
`t = (x_U*)⁻¹ ⊗ 1` and `v[a]` is the value of `v` at `a` in the real mixed model of the induced
splitting. -/
theorem IsBaseAdapted.apply_localDatum_homSource_standardColDatum [DecidableEq (InfinitePlace E)]
    (hD : IsBaseAdapted V V₀ D) (hT : (D.homSource U).IsMixedLaw W T) (hT0 : T 0 ≠ 0)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    {c : ℂ} (hcD : T 0 (W.dataVacuum (pairSigns s' s)) = c • W.dataVacuum _) (χ : MulChar O ℂ)
    (r : Matrix n' n₀ O) {P : Matrix n₀ n O}
    (hP : P.map Subtype.val = (adaptedFrame hD h).Iᵀ)
    (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
    (Ψ₀ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ)
    (hΨ : ∀ M : Matrix n' n F, Ψ.val (fun q ↦ M q.1 q.2) = O.standardColDatum χ (r * P) Mᵀ)
    (hΨ₀ : ∀ w : Matrix n' n₀ F, Ψ₀.val (fun q ↦ w q.1 q.2) = O.standardColDatum χ r wᵀ)
    (a : InfinitePlace E × (n' × p) → ℂ) (z : n' × p → 𝔸ᶠ[E])
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    T ((adelicInvStar (U.homScaling p)).adelicMulVec (W.coordEquiv (a, z)))
        (W.localDatum _ hc h Ψ v) =
      (if ∀ q, z q ∈ integralAdeles (𝓞 E) E then c else 0) •
        W.localDatum _ hc h Ψ₀
          (((isAdapted_homSource D U hD).mixedModel W h₄ h₇ hT hT0).slice a v) := by
  -- The datum reads only the block `M I` of `M` in the adapted frame.
  let G : Matrix n' (p ⊕ n₀) F → ℂ := fun X ↦ O.standardColDatum χ r X.toCols₂ᵀ
  refine hD.apply_localDatum_homSource W h₄ h₇ hT hT0 hc h hcD Ψ Ψ₀ G a z
    (fun M _ ↦ ?_) (fun w ↦ ?_) v
  · rw [hΨ, IntegralFrame.stdDatum_apply]
    split_ifs with hM
    · obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Matrix n n' O, M₀.map Subtype.val = Mᵀ :=
        exists_map_subtype_val_eq fun i j ↦ hM j i
      rw [← hM₀, ← O.standardColDatum_mul_left, Matrix.map_val_mul, hP, hM₀]
      simp only [G, mul_fromCols, toCols₂_fromCols, transpose_mul]
    · rw [O.standardColDatum_eq_dite]
      split_ifs with h'
      · exact absurd (fun i j ↦ h' j i) hM
      · rfl
  · have hw := hΨ₀ (of fun i d ↦ w (i, d))
    simp only [of_apply] at hw
    rw [hw]
    simp only [G, toCols₂_fromCols]
    split_ifs with hw'
    · rfl
    · rw [O.standardColDatum_eq_dite]
      split_ifs with h'
      · exact absurd (fun q : n' × n₀ ↦ h' q.2 q.1) hw'
      · rfl

end IsotropicSplitting

end TauCeti
