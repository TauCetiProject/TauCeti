/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.TwistedTrace

/-!
# The second spherical structure of the Temperley–Lieb category

The parity `TauCeti.TLCat.parity`, which is `(-1) ^ n` on `of n`, is a monoidal automorphism of the
identity functor of the Temperley–Lieb category `TauCeti.TLCat R δ`. It twists the pivotal structure
given by the identities into the pivotal structure
`TauCeti.TLCat.parityAut R δ • TauCeti.TLCat.instPivotalCategory`, with components `(-1) ^ n`. The
new structure is again spherical, and the quantum dimension of `of n` for it is `(-δ) ^ n`, in place
of `δ ^ n`. The two structures are equal if and only if `2 = 0` in `R`.

The results hold over every commutative ring `R` and for every loop value `δ`.

## Main declarations

* `TauCeti.TLCat.parityAut`: the parity as a monoidal automorphism of the identity functor.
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

variable (R δ) in
/-- **The parity as a monoidal automorphism of the identity functor** of the Temperley–Lieb
category. It is `(-1) ^ n` on `of n`, and it is its own inverse. -/
noncomputable def parityAut : Aut (LaxMonoidalFunctor.of (𝟭 (TLCat R δ))) :=
  LaxMonoidalFunctor.autOfIsMonoidal
    (.of ⟨parity R δ, parity R δ, parity_comp_parity, parity_comp_parity⟩)
    (inferInstanceAs (NatTrans.IsMonoidal (parity R δ)))

@[simp]
theorem forgetAut_parityAut_asIso_hom :
    (LaxMonoidalFunctor.forgetAut (𝟭 (TLCat R δ)) (parityAut R δ)).asIso.hom = parity R δ := by
  rw [parityAut, LaxMonoidalFunctor.forgetAut_autOfIsMonoidal]

@[simp]
theorem forgetAut_parityAut_asIso_inv :
    (LaxMonoidalFunctor.forgetAut (𝟭 (TLCat R δ)) (parityAut R δ)).asIso.inv = parity R δ := by
  rw [parityAut, LaxMonoidalFunctor.forgetAut_autOfIsMonoidal]

/-- The parity is an involution. -/
@[simp]
theorem parityAut_mul_self : parityAut R δ * parityAut R δ = 1 := by
  refine LaxMonoidalFunctor.forgetAut_injective _ (Aut.ext (Iso.ext ?_))
  rw [map_mul, map_one, Aut.mul_asIso, Iso.trans_hom, forgetAut_parityAut_asIso_hom,
    parity_comp_parity]
  rfl

/-- The parity is its own inverse. -/
@[simp]
theorem parityAut_inv : (parityAut R δ)⁻¹ = parityAut R δ :=
  inv_eq_of_mul_eq_one_left parityAut_mul_self

/-- The parity is the identity if and only if `2 = 0` in `R`. -/
@[simp]
theorem parityAut_eq_one_iff : parityAut R δ = 1 ↔ (2 : R) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := congrArg (fun u => (LaxMonoidalFunctor.forgetAut (𝟭 (TLCat R δ)) u).asIso.hom) h
    simp only [map_one, forgetAut_parityAut_asIso_hom] at h₁
    have h₂ : (parity R δ).app (of 1) = 𝟙 (of 1) := congrArg (fun z => z.app (of 1)) h₁
    rw [parity_app_of_odd (by simp), id_eq_diagBasis, neg_eq_iff_add_eq_zero, ← two_smul R] at h₂
    simpa using congrArg (fun f => (diagBasis (R := R) (δ := δ) (of 1) (of 1)).repr f
      (PlanarMatching.nested 1)) h₂
  · refine LaxMonoidalFunctor.forgetAut_injective _ (Aut.ext (Iso.ext ?_))
    rw [map_one, forgetAut_parityAut_asIso_hom]
    refine NatTrans.ext (funext fun X => ?_)
    rcases Nat.even_or_odd X.as with hX | hX
    · exact parity_app_of_even hX
    · have h₁ : -𝟙 X = 𝟙 X := by rw [neg_eq_iff_add_eq_zero, ← two_smul R, h, zero_smul]
      exact (parity_app_of_odd hX).trans h₁

/-- The components of the pivotal structure twisted by the parity are `(-1) ^ n`. -/
theorem pivotalIsoApp_parityAut_smul_hom (X : TLCat R δ) :
    (@pivotalIsoApp _ _ _ _ (parityAut R δ • instPivotalCategory) X).hom =
      ((-1) ^ X.as : ℤˣ) • 𝟙 X := by
  rw [PivotalCategory.smul_pivotalIsoApp, Iso.trans_hom, pivotalIsoApp_hom, Iso.app_hom,
    forgetAut_parityAut_asIso_hom, parity_app]
  exact Category.comp_id _

/-- The inverse components of the pivotal structure twisted by the parity are `(-1) ^ n`. -/
theorem pivotalIsoApp_parityAut_smul_inv (X : TLCat R δ) :
    (@pivotalIsoApp _ _ _ _ (parityAut R δ • instPivotalCategory) X).inv =
      ((-1) ^ X.as : ℤˣ) • 𝟙 X := by
  rw [PivotalCategory.smul_pivotalIsoApp, Iso.trans_inv, pivotalIsoApp_inv, Iso.app_inv,
    forgetAut_parityAut_asIso_inv, parity_app]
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
