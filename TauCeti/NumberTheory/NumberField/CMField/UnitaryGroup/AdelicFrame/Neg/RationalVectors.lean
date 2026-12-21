/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors

/-!
# Rational vectors of a space of maps out of a negative

Let `V` and `T` be hermitian spaces with adelic frames over a CM field `E`, `c` a finite adele with
`conj c · c = −1`, and `V⁻` the negative of `V` (`TauCeti.FramedHermitianSpace.neg`), whose finite
frame is that of `V` multiplied by `c`. The inverse finite frame of `Hom(V⁻, T)` is then `c` times
that of `Hom(V, T)`, and the infinite frames agree.

## Main results

* `TauCeti.FramedHermitianSpace.rationalVectors_neg_hom`: the rational vectors of `Hom(V⁻, T)` are
  those of `Hom(V, T)` with the finite part multiplied by `c`.

## Attribution

Adapted from the step `h_rat` of `New.exists_theta_negSource` in
`grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean (https://github.com/lsernau/grh-lean at
commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι n' : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype n'] [DecidableEq n'] {s : ι → ℤˣ} {s' : n' → ℤˣ}
  (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') {c : 𝔸ᶠ[E]}
  (hc : star c * c = -1)

/-- **The rational vectors of `Hom(V⁻, T)`**: the inverse finite frame of `Hom(V⁻, T)` is
`x_{T,f}⁻¹ ⊗ (x_f c)ᵀ = c (x_{T,f}⁻¹ ⊗ x_fᵀ)`, and the infinite frames agree, so the rational vector
of `γ` in `Hom(V⁻, T)` is that in `Hom(V, T)` with the finite part multiplied by `c`. -/
@[simp]
theorem rationalVectors_neg_hom (γ : n' × ι → E) :
    ((V.neg hc).hom T).rationalVectors γ =
      (((V.hom T).rationalVectors γ).1, c • ((V.hom T).rationalVectors γ).2) := by
  simp only [rationalVectors_apply, coe_inv_frame_fst_hom, coe_inv_frame_snd_hom, frame_fst_neg,
    val_frame_snd_neg, transpose_smul, kronecker_smul, smul_mulVec]

end TauCeti.FramedHermitianSpace
