/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.TwistedTrace

/-!
# The spherical structure of the Temperley–Lieb category twisted by the parity

The parity `TauCeti.TLCat.parityAut`, which is `(-1) ^ n` on `of n`, is a monoidal automorphism of
the identity functor of the Temperley–Lieb category `TauCeti.TLCat R δ`. It twists the pivotal
structure given by the identities into the pivotal structure
`TauCeti.TLCat.parityAut R δ • TauCeti.TLCat.instPivotalCategory`, with components `(-1) ^ n`. The
new structure is again spherical, and the quantum dimension of `of n` for it is `(-δ) ^ n`, in place
of `δ ^ n`. The two structures are equal if and only if `2 = 0` in `R`.

The results hold over every commutative ring `R` and for every loop value `δ`.

## Main results

* `TauCeti.TLCat.sphericalCategory_parityAut_smul`: the twisted pivotal structure is spherical.
* `TauCeti.TLCat.trace_parityAut_smul`, `TauCeti.TLCat.quantumDim_parityAut_smul`: its traces and
  quantum dimensions.
* `TauCeti.TLCat.parityAut_smul_eq_self_iff`: the twist changes the pivotal structure unless `2 = 0`
  in `R`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §5.1, for the
  pivotal structure given by the identities.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- The components of the pivotal structure twisted by the parity are `(-1) ^ n`. -/
theorem pivotalIsoApp_parityAut_smul_hom (X : TLCat R δ) :
    (@pivotalIsoApp _ _ _ _ (parityAut R δ • instPivotalCategory) X).hom =
      ((-1) ^ X.as : ℤˣ) • 𝟙 X := by
  rw [PivotalCategory.smul_pivotalIsoApp, Iso.trans_hom, pivotalIsoApp_hom, Iso.app_hom,
    forgetAut_parityAut_asIso_hom, parity_app]
  -- `Xᘁᘁ` and `(𝟭 _).obj X` are `X` by definition. `exact` unfolds this and `rw` does not.
  exact Category.comp_id _

/-- The inverse components of the pivotal structure twisted by the parity are `(-1) ^ n`. -/
theorem pivotalIsoApp_parityAut_smul_inv (X : TLCat R δ) :
    (@pivotalIsoApp _ _ _ _ (parityAut R δ • instPivotalCategory) X).inv =
      ((-1) ^ X.as : ℤˣ) • 𝟙 X := by
  rw [PivotalCategory.smul_pivotalIsoApp, Iso.trans_inv, pivotalIsoApp_inv, Iso.app_inv,
    forgetAut_parityAut_asIso_inv, parity_app]
  -- `Xᘁᘁ` and `(𝟭 _).obj X` are `X` by definition. `exact` unfolds this and `rw` does not.
  exact Category.id_comp _

/-- **The pivotal structure twisted by the parity is spherical.** -/
theorem sphericalCategory_parityAut_smul :
    @SphericalCategory (TLCat R δ) _ _ _ (parityAut R δ • instPivotalCategory) :=
  PivotalCategory.sphericalCategory_smul _ parityAut_mul_self

/-- The trace for the pivotal structure twisted by the parity is `(-1) ^ n` times the Markov
trace. -/
@[simp]
theorem trace_parityAut_smul {X : TLCat R δ} (f : X ⟶ X) :
    @trace _ _ _ _ (parityAut R δ • instPivotalCategory) sphericalCategory_parityAut_smul X f =
      ((-1) ^ X.as * TLAlg.trace R δ X.as (End.of f)) • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [PivotalCategory.trace_smul, forgetAut_parityAut_asIso_hom, parity_app]
  have h : ((-1) ^ X.as : ℤˣ) • 𝟙 X ≫ f = ((-1) ^ X.as : R) • f := by
    rw [Category.id_comp]
    rcases Nat.even_or_odd X.as with h | h <;> simp [h.neg_one_pow]
  rw [Linear.units_smul_comp]
  -- The parity is an endomorphism of `(𝟭 _).obj X`, which is `X` by definition.
  exact (congrArg trace h).trans <| by rw [trace_smul, trace_eq_smul, smul_smul]

/-- **The quantum dimension of `of n` for the pivotal structure twisted by the parity is
`(-δ) ^ n`.** On one strand it is `-δ`. -/
@[simp]
theorem quantumDim_parityAut_smul (X : TLCat R δ) :
    @quantumDim _ _ _ _ (parityAut R δ • instPivotalCategory) sphericalCategory_parityAut_smul X =
      (-δ) ^ X.as • 𝟙 (𝟙_ (TLCat R δ)) := by
  refine (@trace_id _ _ _ _ (parityAut R δ • instPivotalCategory)
    sphericalCategory_parityAut_smul X).symm.trans ?_
  rw [trace_parityAut_smul, End.of_id, neg_pow δ]
  -- `TLAlg.trace_one` applies because `TLAlg R δ X.as` is `End X`, by definition.
  exact congrArg (fun r => ((-1) ^ X.as * r) • 𝟙 (𝟙_ (TLCat R δ))) (TLAlg.trace_one X.as)

/-- **The twist by the parity changes the pivotal structure, unless `2 = 0` in `R`.** -/
theorem parityAut_smul_eq_self_iff :
    parityAut R δ • (instPivotalCategory : PivotalCategory (TLCat R δ)) = instPivotalCategory ↔
      (2 : R) = 0 := by
  rw [PivotalCategory.smul_eq_self_iff, parityAut_eq_one_iff]

end TauCeti.TLCat
