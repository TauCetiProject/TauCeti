/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

/-!
# Cuts of adelic unipotent elements

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames
(`TauCeti.FramedHermitianSpace`) and `D` a rational isotropic splitting of `V` over `V₀`. For a set
`S` of finite places stable under conjugation, the cut along `S` of an element `g` of the adelic
unitary group `G(V)` is `ofFinite (cut S (finitePart g))`: the composition of
`TauCeti.adelicUnitaryGroup.finitePart`, `TauCeti.finiteAdelicUnitaryGroup.cut` and
`TauCeti.adelicUnitaryGroup.ofFinite`. It has the components of `g` at the places of `S` and `1`
at all other places, archimedean or finite.

The cut of an adelic unipotent element `n(c, b)` of `D` is the adelic unipotent element with
archimedean parameters `0` and finite parameters multiplied by the indicator `e_S` of `S`. On
matrices this is `TauCeti.IsotropicSplitting.val_unipotent_smul_smul`: scaling the parameters by
a self-adjoint idempotent `e` gives `e n(c, b) + (1 - e) 1`.

## Main results

* `TauCeti.IsotropicSplitting.ofFinite_cut_finitePart_adelicUnipotent`: the cut along `S` of an
  adelic unipotent element is an adelic unipotent element.

## Attribution

Adapted from `New.Exchange.closurePart_radicalElement` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where the cut is `New.Exchange.closurePart`.
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {j : Eˣ} (hj : star (j : E) = -j)

/-- **The cut of an adelic unipotent element** along a conjugation-stable set `S` of finite places
is the adelic unipotent element with archimedean parameters `0` and finite parameters multiplied by
the indicator `e_S` of `S`. -/
@[simp]
theorem ofFinite_cut_finitePart_adelicUnipotent (D : IsotropicSplitting V.gram V₀.gram p)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.cut E n S hS
        (adelicUnitaryGroup.finitePart E s (D.adelicUnipotent hj c b))) =
      D.adelicUnipotent hj (0, FiniteAdeleRing.indicatorOne (K := E) S • c.2)
        (0, FiniteAdeleRing.indicatorOne (K := E) S • b.2) := by
  refine Subtype.ext (Prod.ext ?_ (Units.ext ?_))
  · simp [unipotent_zero_zero]
  · rw [adelicUnitaryGroup.coe_ofFinite, finiteAdelicUnitaryGroup.val_cut,
      adelicUnitaryGroup.coe_finitePart, adelicUnipotent_snd, adelicUnipotent_snd,
      val_unipotent_smul_smul _ _ (FiniteAdeleRing.isIdempotentElem_indicatorOne S)
        (by rw [FiniteAdeleRing.star_indicatorOne, hS])]

end IsotropicSplitting

end TauCeti
