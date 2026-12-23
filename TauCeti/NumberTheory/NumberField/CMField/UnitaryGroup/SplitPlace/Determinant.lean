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
reads `ι_w(g)` at the place `w` alone, and computes its determinant.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_apply_self`: the entries of `ι_w(g)` at `w`.
* `TauCeti.finiteAdelicUnitaryGroup.cutGL_indicatorOne_ofSplitPlace`: the matrix that is `ι_w(g)` at
  `w` and `1` elsewhere.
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

/-- The cut of `ι_w(g)` along the place `w` has component `g` at `w` and `1` elsewhere. -/
theorem finiteAdelicUnitaryGroup.cutGL_indicatorOne_ofSplitPlace (hw : w.conjPlace ≠ w)
    (g : GL n (w.adicCompletion E)) :
    (isIdempotentElem_indicatorOne (K := E) {w}).cutGL
        (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g : GL n 𝔸ᶠ[E]) =
      ofAdicCompletionGL E w g := by
  refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext E fun v ↦ ?_
  rw [IsIdempotentElem.val_cutGL, apply_eq_map_proj_apply (ofAdicCompletionGL E w g)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, FiniteAdeleRing.add_apply,
    FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]
  rcases eq_or_ne v w with rfl | hv
  · have h := finiteAdelicUnitaryGroup.proj_ofSplitPlace_self hw g
    rw [finiteAdelicUnitaryGroup.proj_eq_map] at h
    rw [apply_eq_map_proj_apply, h, map_proj_ofAdicCompletionGL_self,
      indicatorOne_apply_of_mem (Set.mem_singleton _)]
    simp
  · rw [map_proj_ofAdicCompletionGL_of_ne hv, indicatorOne_apply_of_notMem (by simpa using hv)]
    simp [Matrix.one_apply, apply_ite (fun a : 𝔸ᶠ[E] ↦ a v)]

/-- The entries of `ι_w(g)` at the place `w` are those of `g`. -/
theorem finiteAdelicUnitaryGroup.ofSplitPlace_apply_self (hw : w.conjPlace ≠ w)
    (g : GL n (w.adicCompletion E)) (i j : n) :
    ((finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j w =
      (g : Matrix n n (w.adicCompletion E)) i j := by
  have h := finiteAdelicUnitaryGroup.proj_ofSplitPlace_self hw g
  rw [finiteAdelicUnitaryGroup.proj_eq_map] at h
  rw [apply_eq_map_proj_apply, h]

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
