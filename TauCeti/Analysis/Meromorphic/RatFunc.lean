/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.RingTheory.LaurentSeries.RatFunc

/-!
# Rational functions in the local coordinate

Evaluating a rational function at the local coordinate `z - a` defines a meromorphic
germ, including when its denominator vanishes at the centre. Its Laurent expansion in
that coordinate is the usual formal expansion of the rational function at zero.
At the origin this factors the equivariant embedding of rational functions into Laurent
series through the field of meromorphic germs.
-/

public noncomputable section

open scoped LaurentSeries RatFunc IntermediateField

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The local coordinate germ at any centre is transcendental over the constants. -/
theorem transcendental_coordinate (a : 𝕜) : Transcendental 𝕜 (coordinate a) := by
  intro ha
  have h := ha.algHom (laurentSeries a)
  rw [laurentSeries_coordinate, ← RatFunc.coe_X] at h
  exact RatFunc.transcendental_apply_X (IsScalarTower.toAlgHom 𝕜 (RatFunc 𝕜) 𝕜⸨X⸩)
    (algebraMap (RatFunc 𝕜) 𝕜⸨X⸩).injective h

/-- Evaluation of rational functions in the local coordinate `z - a` as meromorphic germs. -/
def ofRatFunc (a : 𝕜) : RatFunc 𝕜 →ₐ[𝕜] meromorphicGerms 𝕜 a :=
  𝕜⟮coordinate a⟯.val.comp
    (RatFunc.algEquivOfTranscendental _ (transcendental_coordinate a)).toAlgHom

/-- The rational indeterminate represents the chosen local coordinate. -/
@[simp]
theorem ofRatFunc_X (a : 𝕜) : ofRatFunc a RatFunc.X = coordinate a := by
  simp [ofRatFunc, RatFunc.algEquivOfTranscendental_X]

/-- A constant rational function represents the constant germ. -/
@[simp]
theorem ofRatFunc_C (a c : 𝕜) : ofRatFunc a (RatFunc.C c) = algebraMap 𝕜 _ c :=
  (ofRatFunc a).commutes c

/-- Laurent expansion of a rational germ is the formal embedding of the rational function. -/
@[simp]
theorem laurentSeries_ofRatFunc (a : 𝕜) (f : RatFunc 𝕜) :
    laurentSeries a (ofRatFunc a f) = algebraMap (RatFunc 𝕜) 𝕜⸨X⸩ f := by
  have h : (laurentSeries a).comp (ofRatFunc a) = IsScalarTower.toAlgHom 𝕜 (RatFunc 𝕜) 𝕜⸨X⸩ :=
    RatFunc.algHom_ext (by simp [RatFunc.coe_X])
  exact DFunLike.congr_fun h f

/-- The embedding of rational functions into germs at zero commutes with rescaling. -/
@[simp]
theorem rescale_ofRatFunc (q : 𝕜ˣ) (f : RatFunc 𝕜) :
    rescale q (ofRatFunc 0 f) = ofRatFunc 0 (TauCeti.RatFunc.rescale q f) := by
  apply laurentSeries_injective
  simp

end TauCeti.meromorphicGerms
