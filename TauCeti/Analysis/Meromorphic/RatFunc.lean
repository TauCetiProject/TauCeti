/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.RingTheory.LaurentSeries.RatFunc

/-!
# Rational functions and Laurent polynomials in the local coordinate

Evaluating a rational function at the local coordinate `z - a` defines a meromorphic
germ, including when its denominator vanishes at the centre. Its Laurent expansion in
that coordinate is the usual formal expansion of the rational function at zero.
At the origin this factors the equivariant embedding of rational functions into Laurent
series through the field of meromorphic germs.

Restricting along `TauCeti.laurentToRatFunc` yields an embedding
`ofLaurentPolynomial` of Laurent polynomials `𝕜[T;T⁻¹]` into `meromorphicGerms 𝕜 a`, whose
image consists precisely of the germs with finite Laurent support.
At the origin it intertwines `LaurentPolynomial.rescaleEquiv` and rescaling of germs.
-/

public noncomputable section

open scoped LaurentPolynomial LaurentSeries RatFunc IntermediateField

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

/-- Evaluation of Laurent polynomials in the local coordinate `z - a` as meromorphic germs. -/
def ofLaurentPolynomial (a : 𝕜) : 𝕜[T;T⁻¹] →ₐ[𝕜] meromorphicGerms 𝕜 a :=
  (ofRatFunc a).comp (laurentToRatFunc 𝕜)

@[simp] theorem ofRatFunc_laurentToRatFunc (a : 𝕜) (p : 𝕜[T;T⁻¹]) :
    ofRatFunc a (laurentToRatFunc 𝕜 p) = ofLaurentPolynomial a p := by
  simp [ofLaurentPolynomial]

/-- `ofLaurentPolynomial a` sends the Laurent monomial `T n` to `(z - a) ^ n`. -/
@[simp]
theorem ofLaurentPolynomial_T (a : 𝕜) (n : ℤ) :
    ofLaurentPolynomial a (LaurentPolynomial.T n) = coordinate a ^ n := by
  simp [ofLaurentPolynomial]

/-- Laurent expansion of a Laurent-polynomial germ is the formal inclusion into Laurent series. -/
@[simp]
theorem laurentSeries_ofLaurentPolynomial (a : 𝕜) (p : 𝕜[T;T⁻¹]) :
    laurentSeries a (ofLaurentPolynomial a p) = LaurentPolynomial.toLaurentSeries p := by
  rw [← ofRatFunc_laurentToRatFunc, laurentSeries_ofRatFunc,
    laurentEval_unique (Units.mk0 (RatFunc.X : RatFunc 𝕜) RatFunc.X_ne_zero)
      (laurentToRatFunc 𝕜) (by simp),
    LaurentPolynomial.algebraMap_ratFunc_laurentEval]
  ext
  simp

/-- The embedding of Laurent polynomials into meromorphic germs is injective. -/
theorem ofLaurentPolynomial_injective (a : 𝕜) :
    Function.Injective (ofLaurentPolynomial a) :=
  (ofRatFunc a).toRingHom.injective.comp (TauCeti.laurentToRatFunc_injective 𝕜)

/-- A meromorphic germ comes from a Laurent polynomial exactly when its Laurent series has finite
support. -/
theorem mem_range_ofLaurentPolynomial_iff (a : 𝕜) (f : meromorphicGerms 𝕜 a) :
    f ∈ Set.range (ofLaurentPolynomial a) ↔ (laurentSeries a f).support.Finite := by
  rw [← LaurentPolynomial.mem_range_toLaurentSeries_iff]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, (laurentSeries_ofLaurentPolynomial a p).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, laurentSeries_injective (a := a) (by
      rw [laurentSeries_ofLaurentPolynomial, hp])⟩

/-- The embedding of Laurent polynomials into germs at zero commutes with rescaling. -/
@[simp]
theorem rescale_ofLaurentPolynomial (q : 𝕜ˣ) (p : 𝕜[T;T⁻¹]) :
    rescale q (ofLaurentPolynomial 0 p) =
      ofLaurentPolynomial 0 (LaurentPolynomial.rescale 𝕜 q p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | C_mul_T n c =>
    simp [mul_zpow]

/-- As ring homomorphisms, `ofLaurentPolynomial 0` intertwines `LaurentPolynomial.rescale 𝕜 q`
and `meromorphicGerms.rescale q`. -/
theorem ofLaurentPolynomial_comp_rescale (q : 𝕜ˣ) :
    (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom.comp
      ((LaurentPolynomial.rescaleEquiv q).toRingEquiv : 𝕜[T;T⁻¹] →+* _) =
      ((rescale q).toRingEquiv : meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0).comp
        (ofLaurentPolynomial 0).toRingHom :=
  RingHom.ext fun p ↦ by
    exact (congrArg (ofLaurentPolynomial 0) (LaurentPolynomial.rescaleEquiv_apply q p)).trans
      (rescale_ofLaurentPolynomial q p).symm

end TauCeti.meromorphicGerms
