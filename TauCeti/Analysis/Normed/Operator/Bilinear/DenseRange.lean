/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Adjointness of continuous families of operators by density

Let `T a : X → Y` and `T' a : Y' → Z` be families of bounded operators depending continuously, for
the operator norm, on a parameter `a`, and let `βZ : Z × X → 𝕜` and `βY : Y' × Y → 𝕜` be continuous
bilinear forms. The identity `βZ (T' a y) x = βY y (T a x)` holds for all `a`, `y` and `x` as soon
as it holds for `a`, `y` and `x` in dense sets
(`TauCeti.apply_apply_eq_apply_apply_of_denseRange`). The model is a differential operator with a
coefficient of low regularity and its formal adjoint, whose adjointness for the `L²` pairings of
Sobolev spaces is integration by parts on smooth sections with smooth coefficients.

Similarly, a bounded bilinear map vanishes if it does so on dense sets
(`TauCeti.apply_apply_eq_zero_of_denseRange`).
-/

public section

namespace TauCeti

/-- **Adjointness by density.** Two families of operators depending continuously on a parameter are
adjoint for a pair of continuous bilinear forms if they are so for a dense set of parameters and on
dense sets of vectors. -/
theorem apply_apply_eq_apply_apply_of_denseRange {𝕜 P X Y Y' Z α σ τ : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {T : P → X →L[𝕜] Y} {T' : P → Y' →L[𝕜] Z}
    (hT : Continuous T) (hT' : Continuous T') {βZ : Z →L[𝕜] X →L[𝕜] 𝕜}
    {βY : Y' →L[𝕜] Y →L[𝕜] 𝕜} {i : α → P} {j : τ → Y'} {k : σ → X} (hi : DenseRange i)
    (hj : DenseRange j) (hk : DenseRange k)
    (h : ∀ a y x, βZ (T' (i a) (j y)) (k x) = βY (j y) (T (i a) (k x))) (a : P) (y : Y') (x : X) :
    βZ (T' a y) x = βY y (T a x) :=
  congrFun ((hi.prodMap (hj.prodMap hk)).equalizer
    (g := fun p : P × Y' × X ↦ βZ (T' p.1 p.2.1) p.2.2)
    (h := fun p : P × Y' × X ↦ βY p.2.1 (T p.1 p.2.2)) (by fun_prop) (by fun_prop)
    (funext fun p ↦ h p.1 p.2.1 p.2.2)) (a, y, x)

/-- A bounded bilinear map which vanishes on dense sets of vectors is zero. -/
theorem apply_apply_eq_zero_of_denseRange {𝕜 X Y Z σ τ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {f : X →L[𝕜] Y →L[𝕜] Z} {i : σ → X} {j : τ → Y}
    (hi : DenseRange i) (hj : DenseRange j) (h : ∀ a b, f (i a) (j b) = 0) (x : X) (y : Y) :
    f x y = 0 :=
  congrFun ((hi.prodMap hj).equalizer (g := fun p : X × Y ↦ f p.1 p.2) (h := fun _ ↦ 0)
    (by fun_prop) (by fun_prop) (funext fun p ↦ h p.1 p.2)) (x, y)

end TauCeti
