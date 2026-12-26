/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Map

/-!
# The Balmer spectrum of a Verdier quotient

Let `C` be a monoidal triangulated category and `J` a class of objects of `C`. A monoidal triangle
functor `L : C ⥤ D` that is a localization functor at the morphisms with cone in `J` induces a
homeomorphism from the Balmer spectrum of `D` onto the subspace of the primes of `C` that contain
`J`. If `C` is a tensor triangulated category and `J` is a thick tensor ideal, this applies to the
quotient functor `CategoryTheory.ObjectProperty.tensorQuotientFunctor` from `C` to `C/J`.

## Main declarations

* `TauCeti.Spc.range_comap_of_isLocalization`: the primes of `C` that come from the quotient are
  those that contain `J`;
* `TauCeti.Spc.homeomorphOfIsLocalization`: the homeomorphism.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Proposition 3.11.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set ZeroObject

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [MonoidalCategory C]
  [MonoidalCategory D] (J : ObjectProperty C) (L : C ⥤ D) [L.IsLocalization J.trW] [L.Monoidal]
  [L.CommShift ℤ] [L.IsTriangulated]

/-- The primes of `C` that are inverse images of primes of a monoidal Verdier localization at `J`
are those that contain `J`. -/
theorem range_comap_of_isLocalization : range (comap L) = {P | J ≤ P.asIdeal} := by
  ext P
  refine ⟨?_, fun hP ↦ ?_⟩
  · rintro ⟨Q, rfl⟩ X hX
    rw [comap_asIdeal]
    exact Q.asIdeal.prop_of_isZero (TrWLocalization.isZero_obj J L hX)
  · have hQ : P.asIdeal.trW.Q.kernel = P.asIdeal := by
      ext X
      exact TrWLocalization.isZero_obj_iff P.asIdeal P.asIdeal.trW.Q X
    -- The kernel of `L` is a triangulated subcategory contained in `P`, so it can replace `J`.
    have hL : L.kernel ≤ P.asIdeal.trW.Q.kernel := fun X hX ↦ by
      rw [← TrWLocalization.inverseImage_kernel_lift J L _ (hP.trans hQ.ge)]
      refine ((TrWLocalization.lift J L _ _).mapIso
        (hX.iso (L.map_isZero (isZero_zero C)))).isZero_iff.2 ?_
      exact ((TrWLocalization.fac J L _ _).app _).isZero_iff.2
        (P.asIdeal.trW.Q.map_isZero (isZero_zero C))
    have := TrWLocalization.isLocalization_trW_kernel J L
    -- The prime of `D` is the kernel of the comparison functor to the Verdier quotient by `P`.
    have h := (TrWLocalization.inverseImage_kernel_lift L.kernel L _ hL).trans hQ
    have := Localization.essSurj L J.trW
    have := (isPrimeThickTensorIdeal_inverseImage_iff _ L).1 (h ▸ P.isPrime)
    exact ⟨⟨_, this⟩, Spc.ext ((comap_asIdeal L _).trans h)⟩

/-- **The Balmer spectrum of a Verdier quotient** (Balmer 2005, Proposition 3.11). The spectrum of
a monoidal Verdier localization of `C` at `J`, such as the quotient by a thick tensor ideal `J`, is
homeomorphic to the subspace of the primes of `C` that contain `J`. -/
noncomputable def homeomorphOfIsLocalization : Spc D ≃ₜ {P : Spc C // J ≤ P.asIdeal} :=
  have := Localization.essSurj L J.trW
  (isEmbedding_comap L).toHomeomorph.trans
    (Homeomorph.setCongr (range_comap_of_isLocalization J L))

@[simp]
lemma coe_homeomorphOfIsLocalization_apply (P : Spc D) :
    (homeomorphOfIsLocalization J L P : Spc C) = comap L P := (rfl)

/-- The prime of the Verdier quotient that corresponds to a prime `P` containing `J` contains the
image of an object `X` exactly when `P` contains `X`. -/
@[simp]
lemma homeomorphOfIsLocalization_symm_apply_asIdeal_obj (P : {P : Spc C // J ≤ P.asIdeal})
    (X : C) :
    ((homeomorphOfIsLocalization J L).symm P).asIdeal (L.obj X) ↔ P.val.asIdeal X := by
  obtain ⟨Q, rfl⟩ := (homeomorphOfIsLocalization J L).surjective P
  simp

end TauCeti.Spc
