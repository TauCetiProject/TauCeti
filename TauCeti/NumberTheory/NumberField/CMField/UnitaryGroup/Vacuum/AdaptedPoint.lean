/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.FrameVector.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection

/-!
# Vacuum projections and the frames at an adapted point

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `g` a point
of the adelic unitary group `G(s)` adapted to `t ∈ GL_p(𝔸)`
(`TauCeti.IsotropicSplitting.IsAdapted`), and
`F_f(a, w, b) = g⁻¹ x⁻¹(l (t⁻¹)* a + k t b + ι x₀ w)` the finite frame vectors
(`TauCeti.IsotropicSplitting.finFrameVector`). For a set `S` of finite places, the image of the
vacuum projection `P^S` (`TauCeti.WeilData.projOn`) is fixed by the finite Heisenberg operators
`ϱ_f(z)` of the vectors `z` integral above `S ∪ conj S`. Since `g` is adapted to `t`, a finite
frame vector is integral above `S ∪ conj S` exactly when its three parts are
(`TauCeti.IsotropicSplitting.IsAdapted.finFrameVector_mem_integralBox_iff`). So the image of `P^S`
is fixed by `ϱ_f(F_f(e a, e w, e b))` for parts `a`, `w`, `b` integral above `S ∪ conj S`, where
`e` keeps the places of `S ∪ conj S` (`projectPlaces`).

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.finHeisenbergOp_finFrameVector_projOn`: for `g` adapted
  to `t`, the image of `P^S` is fixed by the finite frame vectors whose parts are integral above
  `S ∪ conj S`.

## References

Ported from the step `h_fix` of `New.Space.Splitting.IsAdapted.omega_projOn_of_isMixedLaw` in
`src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p}
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {Φ : CMType E} (W : WeilData Φ)

/-- For `g` adapted to `t`, the image of `P^S` is fixed by the finite frame vectors
`F_f(e_U a, e_U w, e_U b)` whose parts are integral above `U = S ∪ conj S`. -/
theorem IsAdapted.finHeisenbergOp_finFrameVector_projOn (hg : D.IsAdapted g t)
    {S : Set (HeightOneSpectrum (𝓞 E))} {a : p → 𝔸ᶠ[E]} {w : n₀ → 𝔸ᶠ[E]} {b : p → 𝔸ᶠ[E]}
    (ha : a ∈ integralBox (S ∪ conjPlace ⁻¹' S)) (hw : w ∈ integralBox (S ∪ conjPlace ⁻¹' S))
    (hb : b ∈ integralBox (S ∪ conjPlace ⁻¹' S)) (f : W.spaceOfData s) :
    W.finHeisenbergOp s (D.finFrameVector g t (projectPlaces (S ∪ conjPlace ⁻¹' S) a)
      (projectPlaces (S ∪ conjPlace ⁻¹' S) w) (projectPlaces (S ∪ conjPlace ⁻¹' S) b))
        (W.projOn s S f) = W.projOn s S f := by
  have hv := (hg.finFrameVector_mem_integralBox_iff a w b _).2 ⟨ha, hw, hb⟩
  rw [mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles] at hv
  have h := W.finHeisenbergOp_projOn (S := S) hv f
  rwa [projectPlaces_projectPlaces, projectPlaces_finFrameVector] at h

end TauCeti.IsotropicSplitting
