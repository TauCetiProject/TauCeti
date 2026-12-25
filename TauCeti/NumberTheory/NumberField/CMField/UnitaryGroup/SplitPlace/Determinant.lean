/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star

/-!
# The determinant of an element supported at a split place

Let `E` be a CM field, `w` a split finite place, that is one with `conj w ≠ w`, and
`ι_w : GL_n(E_w) → G_f` the embedding of `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`. This file
computes the determinant of `ι_w(g)`.

## Main results

* `TauCeti.adelicUnitaryGroup.det_ofFinite_ofSplitPlace`: `det ι_w(g) = x / conj x`, for the idele
  `x` with component `det g` at `w` and `1` elsewhere.

## Attribution

Adapted from `New.detOn_singleton` and `New.detFin_of_mem_supportedOn`, as they are used in
`src/Lib/Weil/Unramified/HeckeTransfer.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {w : HeightOneSpectrum (𝓞 E)}

/-- The determinant of `ι_w(g)` is the norm-one idele `x / conj x`, for the idele `x` with component
`det g` at `w` and `1` elsewhere. -/
theorem adelicUnitaryGroup.det_ofFinite_ofSplitPlace (s : n → ℤˣ) (hw : w.conjPlace ≠ w)
    (g : GL n (w.adicCompletion E)) :
    adelicUnitaryGroup.det E s
        (adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g)) =
      ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w (GeneralLinearGroup.det g)) := by
  refine Subtype.ext ?_
  rw [adelicUnitaryGroup.coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOne,
    coe_ideleDivConj_ofAdicCompletion, finiteAdelicUnitaryGroup.coe_ofSplitPlace, map_mul, map_inv,
    GeneralLinearGroup.det_star, det_ofAdicCompletionGL, div_eq_mul_inv]

end TauCeti
